"""Opt-in source-elaborated artifact provenance; legacy Lake hits are never bootstrap evidence."""
from __future__ import annotations

import os
import fcntl
import hashlib
from collections import OrderedDict
from contextlib import contextmanager
from pathlib import Path
import re
import resource
import stat
import sys
from typing import Any

from evidence_cas import regular_bytes, secure_open
from .common import WorkflowError, canonical, digest, fresh_directory, read_json, sha, write_json, write_new, hash_transaction, relative, validate_hash
from .lean_text import imports as lean_imports
from .processes import execute

SCHEMA = "tetrastereo.verified-artifacts.v1"
SUFFIXES = (".olean", ".ilean", ".olean.server", ".olean.private", ".ir")


EXTERNAL_KINDS = (".olean", ".ir", ".olean.server", ".olean.private")


def merge_external_mapping(name: str, existing: list[str] | None, incoming: list[str],
                           pins: dict[str, str], hash_file=sha, *, _memo: dict | None = None,
                           _resolve=None) -> list[str]:
    """Merge only byte-equivalent typed bundles, retaining every candidate path pin.

    Copied caches can use different absolute paths and list orders. Equality requires
    exactly the same artifact kinds and SHA-256 for each kind. The lexicographically
    smallest complete resolved-path bundle is the deterministic representative.
    """
    def normalize(values):
        if not isinstance(values, list) or not values:
            raise WorkflowError("Malformed external import artifacts for " + name)
        key = (name, tuple(values))
        if _memo is not None and key in _memo:
            kinds = _memo[key]
            for path, expected in kinds.values():
                if path in pins and pins[path] != expected:
                    raise WorkflowError("Conflicting operation-local external artifact pins")
                pins[path] = expected
            return kinds
        kinds = {}
        for value in values:
            if not isinstance(value, str) or not Path(value).is_absolute():
                raise WorkflowError("Absolute external artifact path required for " + name)
            path = _resolve(Path(value)) if _resolve is not None else Path(value).resolve()
            kind = next((suffix for suffix in EXTERNAL_KINDS if path.name.endswith(suffix)), None)
            if kind is None or kind in kinds:
                raise WorkflowError("Unexpected or duplicate external artifact kind for " + name)
            actual = hash_file(path)
            if str(path) in pins and pins[str(path)] != actual:
                raise WorkflowError("External artifact changed during mapping merge: " + str(path))
            pins[str(path)] = actual
            kinds[kind] = (str(path), actual)
        if ".olean" not in kinds:
            raise WorkflowError("External import lacks its olean artifact: " + name)
        if _memo is not None:
            _memo[key] = kinds
            canonical_key = (name, tuple(kinds[kind][0] for kind in EXTERNAL_KINDS if kind in kinds))
            _memo[canonical_key] = kinds
        return kinds

    right = normalize(incoming)
    if existing is None:
        return [right[kind][0] for kind in EXTERNAL_KINDS if kind in right]
    left = normalize(existing)
    if set(left) != set(right) or any(left[kind][1] != right[kind][1] for kind in left):
        raise WorkflowError("Conflicting external artifact bases for " + name)
    variants = [[bundle[kind][0] for kind in EXTERNAL_KINDS if kind in bundle] for bundle in (left, right)]
    return min(variants)


class _ExternalMappings:
    """Deduplicate exact candidates within one operation, never across validations.

    Every distinct candidate is normalized, compared and pinned. The caller checks
    the union of pins at operation boundaries, including nonselected aliases.
    """
    def __init__(self, mappings: dict, pins: dict, hash_file=sha, resolve_path=None):
        self.mappings, self.pins, self.hash_file = mappings, pins, hash_file
        self.resolve_path = resolve_path
        self.seen: set[tuple] = set()
        self.normalized: dict = {}

    def add(self, name: str, values: list[str]) -> None:
        if not isinstance(values, list) or not values or not all(isinstance(value, str) for value in values):
            raise WorkflowError("Malformed external import artifacts for " + name)
        key = (name, tuple(values))
        if key in self.seen:
            return
        self.mappings[name] = merge_external_mapping(
            name, self.mappings.get(name), values, self.pins, self.hash_file,
            _memo=self.normalized, _resolve=self.resolve_path)
        self.seen.add(key)


class _ArtifactReadPhase:
    """Bound directory descriptors and provisional hashes to one validation phase."""

    def __init__(self, limit: int = 2048):
        if type(limit) is not int or limit <= 0:
            raise WorkflowError("Artifact descriptor limit must be a positive integer")
        limit = min(limit, 2048)
        soft, _ = resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft != resource.RLIM_INFINITY:
            if soft < 32:
                raise WorkflowError("Descriptor limit too small for artifact authentication")
            limit = min(limit, soft // 2)  # Reserve capacity for traversal and transient opens.
        self.limit = limit
        self.opened: OrderedDict[Path, tuple[Any, int]] = OrderedDict()
        self.parents: dict[Path, tuple[int, int]] = {}
        self.pending: dict[str, tuple[tuple, str]] = {}
        self.failed = False

    @staticmethod
    def directory_identity(fd: int) -> tuple[int, int]:
        info = os.fstat(fd)
        if not stat.S_ISDIR(info.st_mode):
            raise WorkflowError("Artifact parent is not an ordinary directory")
        return info.st_dev, info.st_ino

    def parent(self, path: Path) -> int:
        if self.failed:
            raise WorkflowError("Artifact authentication phase already failed")
        if path in self.opened:
            self.opened.move_to_end(path)
            return self.opened[path][1]
        if len(self.opened) == self.limit:
            _, (old_manager, _) = self.opened.popitem(last=False)
            old_manager.__exit__(None, None, None)
        manager = secure_open(path, directory=True)
        fd = manager.__enter__()
        try:
            identity = self.directory_identity(fd)
            if path in self.parents and self.parents[path] != identity:
                raise WorkflowError("Artifact parent changed during authentication")
            self.parents[path] = identity
        except BaseException:
            manager.__exit__(*sys.exc_info())
            raise
        self.opened[path] = manager, fd
        return fd

    def check_parent(self, path: Path) -> None:
        with secure_open(path, directory=True) as fd:
            if self.directory_identity(fd) != self.parents[path]:
                raise WorkflowError("Artifact parent changed before content read")

    @contextmanager
    def regular(self, path: Path):
        parent = self.parent(path.parent)
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
        try:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                raise WorkflowError("Artifact is not an ordinary file")
            yield fd
        finally:
            os.close(fd)

    def validate(self) -> None:
        if self.failed:
            raise WorkflowError("Artifact authentication phase already failed")
        # Include evicted parents; no directory binding outlives this phase.
        for path, expected in self.parents.items():
            with secure_open(path, directory=True) as fd:
                if self.directory_identity(fd) != expected:
                    raise WorkflowError("Artifact parent changed during authentication")

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, traceback):
        try:
            if exc_type is None:
                self.validate()
        finally:
            error = None
            while self.opened:
                _, (manager, _) = self.opened.popitem()
                try:
                    manager.__exit__(None, None, None)
                except BaseException as caught:
                    if error is None:
                        error = caught
            if error is not None:
                raise error


def module_stem(root: Path, module: str) -> Path:
    return root / ".lake/build/lib/lean" / module.replace(".", "/")


def current_artifacts(root: Path, module: str) -> dict[str, str]:
    stem = module_stem(root, module)
    result = {}
    for suffix in SUFFIXES:
        path = stem.with_name(stem.name + suffix)
        if suffix in (".olean", ".ilean") or path.exists():
            result[str(path)] = sha(path)
    return result


def toolchain(root: Path) -> Path:
    name = regular_bytes(root / "lean-toolchain").decode().strip()
    if not re.fullmatch(r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+", name):
        raise WorkflowError("Artifact bootstrap supports pinned released Lean toolchains only")
    elan = Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    directory = (elan / "toolchains" / name.replace("/", "--").replace(":", "---")).resolve()
    for binary in ("lean", "lake"):
        with secure_open(directory / "bin" / binary):
            pass
    return directory


class Verifier:
    """Serial trusted-cache ledger. Every new entry requires actual source elaboration."""
    _phase: _ArtifactReadPhase | None = None

    def __init__(self, root: Path, ledger: Path, evidence: Path, context: str):
        self.root, self.ledger, self.evidence, self.context = root, ledger, evidence, context
        if ledger != root / ".cache/claim-artifacts.json":
            raise WorkflowError("Artifact ledger must use the fixed project cache path")
        self.toolchain = toolchain(root)
        self.memo: dict[str, tuple[tuple, str]] = {}
        self.completed: dict[str, dict] = {}
        self.control = control_identity(root)
        self.data = {"schema": SCHEMA, "entries": {}}
        if ledger.exists():
            existing = read_json(ledger)
            if not isinstance(existing, dict) or existing.get("schema") != SCHEMA or not isinstance(existing.get("entries"), dict):
                raise WorkflowError("Malformed artifact provenance ledger")
            self.data = existing
        fresh_directory(evidence)
        self.toolchain_pins = {}
        with self.authentication_phase():
            for base in (self.toolchain / "bin", self.toolchain / "lib"):
                for path in sorted(base.rglob("*")):
                    if path.is_file() and (base.name == "bin" or path.name.endswith((".olean", ".olean.server", ".olean.private", ".ir", ".so"))):
                        resolved = path.resolve()
                        self.toolchain_pins[str(resolved)] = self.cached_sha(resolved)
        write_json(evidence / "TOOLCHAIN.json", self.toolchain_pins)
        self.initial_ledger = sha(ledger) if ledger.exists() else None

    @contextmanager
    def authentication_phase(self, limit: int = 2048):
        if self._phase is not None:
            # Nested checks share the descriptor budget and provisional writes,
            # but still validate their own return boundary.
            try:
                if type(limit) is not int or limit <= 0:
                    raise WorkflowError("Artifact descriptor limit must be a positive integer")
                yield self._phase
                self._phase.validate()
            except BaseException:
                self._phase.failed = True
                self._phase.pending.clear()
                raise
            return
        try:
            with _ArtifactReadPhase(limit) as phase:
                self._phase = phase
                yield phase
            self.memo.update(phase.pending)
        except BaseException:
            if "phase" in locals():
                phase.pending.clear()
            raise
        finally:
            self._phase = None

    def _memo_entry(self, key: str):
        if self._phase is not None and key in self._phase.pending:
            return self._phase.pending[key]
        return self.memo.get(key)

    def canonical_path(self, path: Path) -> Path:
        # Only exact authenticated canonical keys bypass resolution. Raw aliases
        # are never remembered, including when their targets change mid-phase.
        return path if self._memo_entry(str(path)) is not None else path.resolve()

    @staticmethod
    def _full_identity(info) -> tuple:
        return (info.st_dev, info.st_ino, info.st_size, info.st_mode,
                info.st_mtime_ns, info.st_ctime_ns)

    def cached_sha(self, path: Path) -> str:
        if self._phase is None:
            with self.authentication_phase():
                return self.cached_sha(path)
        try:
            return self._phase_cached_sha(path)
        except BaseException:
            self._phase.failed = True
            self._phase.pending.clear()
            raise

    def _phase_cached_sha(self, path: Path) -> str:
        path = self.canonical_path(path)
        key = str(path)
        with self._phase.regular(path) as fd:
            info = os.fstat(fd)
            identity = (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)
            old = self._memo_entry(key)
            if old and old[0] == identity:
                return old[1]
            self._phase.check_parent(path.parent)
            hasher, size = hashlib.sha256(), 0
            while block := os.read(fd, 1024 * 1024):
                hasher.update(block)
                size += len(block)
            after = os.fstat(fd)
            if self._full_identity(info) != self._full_identity(after) or size != after.st_size:
                raise WorkflowError("Artifact changed during exact-FD read")
            # A replaced leaf can leave the opened inode intact. Bind its current
            # directory entry as well as the exact FD whose bytes were hashed.
            with self._phase.regular(path) as current:
                if self._full_identity(os.fstat(current)) != self._full_identity(after):
                    raise WorkflowError("Artifact leaf name changed during exact-FD read")
            value = hasher.hexdigest()
            self._phase.pending[key] = identity, value
            return value

    def verify(self, pins: dict[str, str]) -> None:
        with self.authentication_phase():
            for path, expected in pins.items():
                if self.cached_sha(Path(path)) != expected:
                    raise WorkflowError("Changed authenticated artifact: " + path)

    def setup(self, module: str, source: Path, dependencies: list[str]) -> tuple[dict, dict[str, str]]:
        with self.authentication_phase():
            return self._setup(module, source, dependencies)

    def _setup(self, module: str, source: Path, dependencies: list[str]) -> tuple[dict, dict[str, str]]:
        original = self.root / ".lake/build/ir" / (module.replace(".", "/") + ".setup.json")
        if original.exists():
            data = read_json(original)
        else:
            data = {"plugins": [], "package": "TetraStereo", "options": {}, "name": module,
                    "isModule": False, "importArts": {}, "dynlibs": []}
        if (not isinstance(data, dict) or set(data) != {"plugins", "package", "options", "name", "isModule", "importArts", "dynlibs"}
                or data["name"] != module or data["package"] != "TetraStereo" or data["isModule"] is not False
                or data["plugins"] != [] or data["dynlibs"] != [] or data["options"] != {}
                or not isinstance(data["importArts"], dict)):
            raise WorkflowError("Unsupported bootstrap setup: plugins, dynlibs, options and module-mode need explicit support")
        # This intentionally rejects non-default local build options until they have a checked adapter.
        lakefile = regular_bytes(self.root / "lakefile.lean").decode()
        if re.search(r"\b(?:leanArgs|weakLeanArgs|leanOptions|precompileModules|dynlibs|plugins)\b", lakefile):
            raise WorkflowError("Non-default Lake compiler configuration needs explicit bootstrap support")
        rewritten, pins = {}, ({str(original): sha(original)} if original.exists() else {})
        external = _ExternalMappings(rewritten, pins, self.cached_sha, self.canonical_path)
        for name, values in data["importArts"].items():
            if name == "TetraStereo" or name.startswith("TetraStereo."):
                continue
            external.add(name, values)
        # Existing setup files must agree with the external bases of local imports too.
        for dependency in dependencies:
            if dependency not in self.completed:
                raise WorkflowError("Local dependency has not been authenticated")
            inherited = read_json(Path(self.completed[dependency]["verification"]["path"]).parent / "SETUP.json")
            for name, values in inherited["importArts"].items():
                if name == "TetraStereo" or name.startswith("TetraStereo."): continue
                external.add(name, values)
        for dependency in dependencies:
            if dependency not in self.completed:
                raise WorkflowError("Local imports must be authenticated before their dependent")
            entry = self.completed[dependency]
            self.verify(entry["artifacts"])
            values = [path for path in entry["artifacts"] if not path.endswith(".ilean")]
            rewritten[dependency] = values
            pins.update(entry["artifacts"])
        for name in lean_imports(regular_bytes(self.root / source).decode()):
            if name not in rewritten and not (self.toolchain / "lib/lean" / (name.replace(".", "/") + ".olean")).is_file():
                raise WorkflowError("Missing exact import artifacts; no implicit external build: " + name)
        self.verify(pins)
        return {**data, "importArts": rewritten}, pins

    def ensure(self, source: Path, module: str, fingerprint: str, dependencies: list[str]) -> None:
        self.verify(self.toolchain_pins)
        setup, imports = self.setup(module, source, dependencies)
        identity = digest({"fingerprint": fingerprint, "controls": self.control, "setup": setup,
                           "imports": imports, "toolchain": self.toolchain_pins})
        old = self.data["entries"].get(module)
        if isinstance(old, dict) and old.get("identity") == identity:
            try:
                self.verify(old["artifacts"])
                with self.authentication_phase():
                    validate_entry(self.root, module, old, self.cached_sha)
                receipt = Path(old["verification"]["path"])
                if sha(receipt) != old["verification"]["sha256"]:
                    raise WorkflowError("Artifact bootstrap receipt changed")
                record = read_json(receipt)
                if record.get("status") != "SOURCE_ELABORATED" or record.get("identity") != identity or record.get("artifacts") != old["artifacts"]:
                    raise WorkflowError("Artifact receipt does not justify this cache entry")
                self.verify(imports)
                self.completed[module] = old
                print("bounded Lean build: artifact-authenticated " + module, flush=True)
                return
            except (OSError, ValueError, KeyError, TypeError, AttributeError):
                pass  # A mismatched cache is re-elaborated; it is never blessed post hoc.
        destination_stem = module_stem(self.root, module)
        if any(destination_stem.with_name(destination_stem.name + suffix).exists()
               for suffix in (".olean.server", ".olean.private", ".ir")):
            raise WorkflowError("Unexpected local module-mode sidecars; cache needs explicit migration")
        attempt = self.evidence / module
        fresh_directory(attempt)
        write_json(attempt / "SETUP.json", setup)
        source_before = sha(self.root / source)
        output = attempt / "fresh"
        fresh_directory(output)
        stem = output / "module"
        command = [str(self.toolchain / "bin/lean"), "-DwarningAsError=true", str(self.root / source), "--setup", str(attempt / "SETUP.json"),
                   "-o", str(stem.with_suffix(".olean")), "-i", str(stem.with_suffix(".ilean")),
                   "-c", str(stem.with_suffix(".c"))]
        write_json(attempt / "COMMAND.json", command)
        env = dict(os.environ)
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS", "LAKE_ENV", "ELAN_TOOLCHAIN"):
            env.pop(key, None)
        env["LEAN_NUM_THREADS"] = "1"
        self.verify(imports)
        if self._phase is not None:
            raise WorkflowError("Artifact authentication phase must end before Lean execution")
        code, timed_out = execute(command, self.root, attempt / "LEAN.log", env, 900)
        log = regular_bytes(attempt / "LEAN.log").decode(errors="replace")
        if code or timed_out or re.search(r"\b(?:warning|error):", log):
            write_json(attempt / "FAILED.json", {"exit_code": code, "timed_out": timed_out})
            raise WorkflowError("Artifact source elaboration failed: " + module)
        self.verify(imports); self.verify(self.toolchain_pins)
        if sha(self.root / source) != source_before:
            raise WorkflowError("Source changed during artifact elaboration")
        for suffix in (".olean", ".ilean", ".c"):
            if not stem.with_suffix(suffix).is_file():
                raise WorkflowError("Fresh elaboration did not produce required artifact")
        preserved = attempt / "prior"; fresh_directory(preserved)
        # Preserve complete existing output/sidecar bytes before installing the proved output.
        destination_stem = module_stem(self.root, module)
        old_paths = list(destination_stem.parent.glob(destination_stem.name + ".*"))
        c_dest = self.root / ".lake/build/ir" / (module.replace(".", "/") + ".c")
        if c_dest.exists(): old_paths.append(c_dest)
        prior = {}
        for path in old_paths:
            if path.is_file():
                relative = str(path.relative_to(self.root)); backup = preserved / relative
                backup.parent.mkdir(parents=True, exist_ok=True)
                write_new(backup, regular_bytes(path)); prior[relative] = sha(backup)
        destination_stem.parent.mkdir(parents=True, exist_ok=True)
        c_dest.parent.mkdir(parents=True, exist_ok=True)
        for suffix in (".olean", ".ilean"):
            source_artifact = stem.with_suffix(suffix)
            destination = destination_stem.with_name(destination_stem.name + suffix)
            temporary = destination.with_name(destination.name + ".claim-new")
            write_new(temporary, regular_bytes(source_artifact)); os.replace(temporary, destination)
        temporary_c = c_dest.with_name(c_dest.name + ".claim-new")
        write_new(temporary_c, regular_bytes(stem.with_suffix(".c"))); os.replace(temporary_c, c_dest)
        artifacts = current_artifacts(self.root, module)
        # Legacy-mode local modules cannot retain unrelated module-mode sidecars.
        if any(path.endswith((".olean.server", ".olean.private", ".ir")) for path in artifacts):
            raise WorkflowError("Unexpected local module-mode sidecars; preserved cache requires explicit migration")
        record = {"schema": "tetrastereo.artifact-elaboration.v1", "status": "SOURCE_ELABORATED", "identity": identity,
                  "module": module, "fingerprint": fingerprint, "controls": self.control, "source_sha256": source_before,
                  "setup_sha256": sha(attempt / "SETUP.json"), "command_sha256": sha(attempt / "COMMAND.json"),
                  "log_sha256": sha(attempt / "LEAN.log"), "imports": imports, "toolchain_pins": self.toolchain_pins,
                  "artifacts": artifacts, "preserved_prior": prior}
        write_json(attempt / "VERIFIED.json", record)
        entry = {"identity": identity, "fingerprint": fingerprint, "artifacts": artifacts,
                 "verification": {"path": str(attempt / "VERIFIED.json"), "sha256": sha(attempt / "VERIFIED.json")}}
        self.completed[module] = entry; self.data["entries"][module] = entry
        temporary_ledger = self.ledger.with_name(self.ledger.name + ".new")
        write_json(temporary_ledger, self.data); os.replace(temporary_ledger, self.ledger)
        print("bounded Lean build: artifact-elaborated " + module, flush=True)

    def finish(self) -> dict[str, Any]:
        self.verify(self.toolchain_pins)
        for entry in self.completed.values(): self.verify(entry["artifacts"])
        result = {"schema": SCHEMA, "context": self.context, "entries": self.completed,
                  "toolchain_pins": self.toolchain_pins, "initial_ledger_sha256": self.initial_ledger,
                  "final_ledger_sha256": sha(self.ledger), "controls": self.control}
        write_json(self.evidence / "VERIFIED_ARTIFACTS.json", result)
        return result


def control_identity(root: Path) -> str:
    paths = sorted((root / "tools/claim_workflow_lib").glob("*.py"))
    paths += [root / "tools/build_lean_project_bounded.py", root / "tools/evidence_cas.py"]
    return digest({str(path.relative_to(root)): sha(path) for path in paths})


def prior_pins(receipt: Path, record: dict) -> dict[str, str]:
    """Preserved outputs must remain inside this elaboration's prior-output tree."""
    prior = record.get("preserved_prior")
    if not isinstance(prior, dict):
        raise WorkflowError("Malformed preserved artifact pins")
    return {str(receipt.parent / "prior" / relative(name)): validate_hash(pin)
            for name, pin in prior.items()}


def validate_entry(root: Path, module: str, entry: dict, hash_file=sha) -> dict:
    """A cache hit must retain the complete successful, fixed source-elaboration evidence."""
    binding = entry["verification"]
    receipt = Path(binding["path"])
    if hash_file(receipt) != binding["sha256"]:
        raise WorkflowError("Artifact elaboration receipt changed")
    record = read_json(receipt)
    if (not isinstance(record, dict) or record.get("schema") != "tetrastereo.artifact-elaboration.v1"
            or record.get("status") != "SOURCE_ELABORATED" or record.get("module") != module
            or record.get("identity") != entry.get("identity")
            or record.get("artifacts") != entry.get("artifacts")
            or record.get("controls") != control_identity(root)
            or record.get("source_sha256") != hash_file(root / (module.replace(".", "/") + ".lean"))):
        raise WorkflowError("Artifact entry lacks current source elaboration")
    for filename, key in (("SETUP.json", "setup_sha256"), ("COMMAND.json", "command_sha256"), ("LEAN.log", "log_sha256")):
        if hash_file(receipt.parent / filename) != record[key]:
            raise WorkflowError("Artifact elaboration evidence changed: " + filename)
    setup = read_json(receipt.parent / "SETUP.json")
    chain = toolchain(root)
    stem = receipt.parent / "fresh/module"
    expected_command = [str(chain / "bin/lean"), "-DwarningAsError=true", str(root / (module.replace(".", "/") + ".lean")),
                        "--setup", str(receipt.parent / "SETUP.json"), "-o", str(stem.with_suffix(".olean")),
                        "-i", str(stem.with_suffix(".ilean")), "-c", str(stem.with_suffix(".c"))]
    if read_json(receipt.parent / "COMMAND.json") != expected_command:
        raise WorkflowError("Artifact elaboration used another command")
    if re.search(r"\b(?:warning|error):", regular_bytes(receipt.parent / "LEAN.log").decode(errors="replace")):
        raise WorkflowError("Artifact elaboration emitted diagnostics")
    identity = digest({"fingerprint": record["fingerprint"], "controls": record["controls"], "setup": setup,
                       "imports": record["imports"], "toolchain": record["toolchain_pins"]})
    if identity != entry["identity"] or entry.get("fingerprint") != record["fingerprint"]:
        raise WorkflowError("Artifact identity does not bind its elaboration inputs")
    for mapping in (record["imports"], record["toolchain_pins"], record["artifacts"]):
        if not isinstance(mapping, dict): raise WorkflowError("Malformed artifact pins")
        for name, expected in mapping.items():
            if hash_file(Path(name)) != expected: raise WorkflowError("Changed elaboration input/output: " + name)
    for binary in ("lean", "lake"):
        if str(chain / "bin" / binary) not in record["toolchain_pins"]:
            raise WorkflowError("Artifact proof lacks actual toolchain executable pins")
    if current_artifacts(root, module) != entry["artifacts"]:
        raise WorkflowError("Artifact closure changed")
    for path, expected in prior_pins(receipt, record).items():
        if hash_file(Path(path)) != expected:
            raise WorkflowError("Preserved preexisting artifact changed")
    for suffix in (".olean", ".ilean"):
        if hash_file(stem.with_suffix(suffix)) != entry["artifacts"][str(module_stem(root, module)) + suffix]:
            raise WorkflowError("Installed artifact is not the freshly elaborated artifact")
    return record


@hash_transaction
def validate_manifest(root: Path, binding: dict, modules: list[str]) -> dict:
    path = Path(binding["path"])
    if not path.is_absolute() or sha(path) != binding["sha256"]:
        raise WorkflowError("Artifact authentication manifest changed")
    manifest = read_json(path)
    if (not isinstance(manifest, dict) or manifest.get("schema") != SCHEMA
            or not isinstance(manifest.get("entries"), dict) or set(manifest["entries"]) != set(modules)
            or manifest.get("controls") != control_identity(root)):
        raise WorkflowError("Artifact manifest does not authenticate the required closure")
    # One memo per validation avoids reading thousands of shared imports repeatedly.
    for module, entry in manifest["entries"].items():
        record = validate_entry(root, module, entry, sha)
        if record["toolchain_pins"] != manifest.get("toolchain_pins"):
            raise WorkflowError("Artifact entries disagree on their pinned toolchain")
    return manifest


@hash_transaction
def setup_from_manifest(root: Path, manifest: dict, name: str) -> dict:
    """Merge exactly authenticated import artifacts for a fixed generated driver."""
    imports, alias_pins = {}, {}
    external = _ExternalMappings(imports, alias_pins)
    for module, entry in manifest["entries"].items():
        setup = read_json(Path(entry["verification"]["path"]).parent / "SETUP.json")
        for imported_name, values in setup["importArts"].items():
            if imported_name == "TetraStereo" or imported_name.startswith("TetraStereo."):
                if imported_name in imports and imports[imported_name] != values:
                    raise WorkflowError("Conflicting authenticated local imports for " + imported_name)
                imports[imported_name] = values
            else:
                external.add(imported_name, values)
        imports[module] = [path for path in entry["artifacts"] if not path.endswith(".ilean")]
    return {"plugins": [], "package": "TetraStereo", "options": {}, "name": name,
            "isModule": False, "importArts": imports, "dynlibs": []}


@contextmanager
def artifact_lock(root: Path):
    """Serialize direct opt-in helper calls as well as claim-driven builds."""
    directory = root / ".cache"
    directory.mkdir(exist_ok=True)
    with secure_open(directory, directory=True) as parent:
        fd = os.open("claim-artifacts.lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600, dir_fd=parent)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise WorkflowError("Another artifact authentication process is active") from error
        yield
    finally:
        os.close(fd)


def artifact_provenance_inputs(binding: dict) -> dict[str, str]:
    """All exact provenance bytes for archival packaging; does not grant acceptance."""
    path = Path(binding["path"])
    if sha(path) != binding["sha256"]: raise WorkflowError("Changed artifact manifest")
    manifest = read_json(path)
    pins = {str(path): binding["sha256"], **manifest["toolchain_pins"]}
    toolchain_record = path.parent / "TOOLCHAIN.json"
    if toolchain_record.exists(): pins[str(toolchain_record)] = sha(toolchain_record)
    for entry in manifest["entries"].values():
        receipt = Path(entry["verification"]["path"])
        pins[str(receipt)] = entry["verification"]["sha256"]
        record = read_json(receipt)
        for filename, key in (("SETUP.json", "setup_sha256"), ("COMMAND.json", "command_sha256"), ("LEAN.log", "log_sha256")):
            pins[str(receipt.parent / filename)] = record[key]
        for mapping in (record["imports"], record["toolchain_pins"], record["artifacts"]): pins.update(mapping)
        pins.update(prior_pins(receipt, record))
        for suffix in (".olean", ".ilean", ".c"):
            fresh = receipt.parent / ("fresh/module" + suffix)
            pins[str(fresh)] = sha(fresh)
    return pins


def validate_imports(root: Path, text: str, setup: dict, manifest: dict) -> None:
    """Direct imports must resolve to the explicit authenticated map or pinned core."""
    chain = toolchain(root)
    available = set(manifest["toolchain_pins"])
    for name in lean_imports(text):
        if name in setup["importArts"]:
            continue
        core = str(chain / "lib/lean" / (name.replace(".", "/") + ".olean"))
        if core not in available:
            raise WorkflowError("Import is outside the authenticated closure: " + name)
