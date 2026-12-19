"""Fixed source and command templates. Catalogs may select identifiers, never commands."""
from __future__ import annotations
from pathlib import Path
import sys
from typing import Any
from .common import WorkflowError

COMMAND_TIMEOUT = 900
HELPER_TIMEOUT_MAX = 7200


def expected_command_timeouts(stage: dict[str, Any]) -> list[int]:
    """Finite budgets in exact command order; only the serial helper scales."""
    recipe = stage["endpoint"]["recipe"]
    if recipe == "module":
        modules = stage["modules"]
        if not isinstance(modules, list) or not modules:
            raise WorkflowError("Helper budget requires a nonempty planned module list")
        helper = min(HELPER_TIMEOUT_MAX, max(COMMAND_TIMEOUT, 15 * len(modules)))
        return [COMMAND_TIMEOUT, helper]
    if recipe == "writer":
        return [COMMAND_TIMEOUT, COMMAND_TIMEOUT]
    if recipe == "emitted-file":
        return [COMMAND_TIMEOUT, COMMAND_TIMEOUT, COMMAND_TIMEOUT]
    raise WorkflowError("Unknown command recipe for timeout policy")


def lean_string(value: str) -> str:
    # Lean accepts these string escapes; arbitrary Unicode is literal UTF-8, never \uXXXX.
    if any(ord(char) < 32 for char in value):
        raise WorkflowError("Control characters in Lean path")
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'


def writer_source(stage: dict[str, Any], attempt: Path) -> str:
    endpoint = stage["endpoint"]
    directory = lean_string(str(attempt / "emitted"))
    filename = lean_string(endpoint["file_name"])
    return f'''import {stage["module"]}
set_option autoImplicit false
#eval (do
  let directory := {directory}
  if (← (System.FilePath.mk directory).pathExists) then
    throw (IO.userError "claim workflow output already exists")
  unless {endpoint["source_entry"]}.fileName == {filename} do
    throw (IO.userError "claim workflow file-name mismatch")
  let path ← {endpoint["writer"]} directory
  unless path == (System.FilePath.mk directory / {filename}) do
    throw (IO.userError "claim workflow output-path mismatch")
  let written ← IO.FS.readFile path
  unless written == {endpoint["source_entry"]}.fileSource do
    throw (IO.userError "production bytes differ from the compiler renderer")
  IO.println "CLAIM_WORKFLOW_REAL_WRITER_COMPLETED" : IO Unit)
'''



def expected_commands(stage: dict[str, Any], attempt: Path, emission: dict[str, Any] | None = None, root: Path | None = None) -> list[list[str]]:
    checked = [sys.executable, "tools/build_lean_project_bounded.py", "--check", "--module", stage["module"]]
    root = root or Path.cwd()
    recipe = stage["endpoint"]["recipe"]
    if recipe == "module":
        command = [sys.executable, "tools/build_lean_project_bounded.py", "--module", stage["module"],
                   "--artifact-ledger", str(root / ".cache/claim-artifacts.json"),
                   "--artifact-evidence", str(attempt / "artifact-proof")]
        return [checked, command]
    from .artifacts import toolchain
    chain = toolchain(root)
    prefix = [str(chain / "bin/lean"), "-DwarningAsError=true"]
    if recipe == "writer":
        return [checked, prefix + [str(attempt / "DRIVER.lean"), "--setup", str(attempt / "SETUP.json")]]
    return [checked, prefix + [str(Path(emission["path"])), "--setup", str(attempt / "SETUP.json"),
                              "-o", str(attempt / "ClaimWorkflowEmitted.olean")],
            prefix + [str(attempt / "ASSERTION.lean"), "--setup", str(attempt / "ASSERTION_SETUP.json")]]


def emitted_checker_source(stage: dict[str, Any]) -> str:
    return ("import ClaimWorkflowEmitted\nimport TetraStereo.KernelOnly\n"
            + "assert_kernel_only " + stage["endpoint"]["theorem"] + "\n"
            + '#eval IO.println "CLAIM_WORKFLOW_EMITTED_ASSERTION_COMPLETED"\n')
