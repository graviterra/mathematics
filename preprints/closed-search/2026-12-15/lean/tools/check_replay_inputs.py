"""Match a local bounded-build checkout with this proof package before replay."""

import sys
from pathlib import Path

import build_lean_project_bounded as bounded


def check(project: Path) -> None:
    package = Path(__file__).resolve().parent.parent
    modules = [
        line.strip()
        for line in (package / "plan.log").read_text(encoding="utf-8").splitlines()
        if line.startswith("  TetraStereo.")
    ]
    paths = [Path(*name.split(".")).with_suffix(".lean") for name in modules]
    if not modules or len(set(modules)) != len(modules):
        raise ValueError("The list of Lean modules must be nonempty and unique")
    plan = bounded.topological_plan(project, paths)
    if paths != plan:
        raise ValueError("The module order differs from the packaged plan")
    for path in [
        Path("lean-toolchain"),
        Path("lakefile.lean"),
        Path("lake-manifest.json"),
        *paths,
    ]:
        if (package / path).read_bytes() != (project / path).read_bytes():
            raise ValueError(f"Source or toolchain differs from the package at {path}")
    progress = bounded.load_progress(project / ".lake/bounded-release-progress.json")
    context = bounded.build_context_fingerprint(project)
    fingerprints = bounded.transitive_fingerprints(project, paths, context)
    for path, name in zip(paths, modules, strict=True):
        if not bounded.cache_hit(project, path, progress, name, fingerprints[name]):
            raise ValueError(f"Rebuild required for {name}")
    print(
        f"Matched sources, build fingerprints and artifact presence for {len(paths)} modules"
    )


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
