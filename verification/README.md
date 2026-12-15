# How to check a claim

The 15 December 2026 edition contains two kinds of records. [Stereolib snapshot](../preprints/library.csv) papers and public downloads are pinned to revision `9419aa0`. The [geometry supplements](../formalizations/) come from two 14 December development archives. The integrated manuscript is outside this collection.

## Start with the offline checks

From the collection root, use Python 3.11 or newer with the standard library. In a Git checkout, use the original LF line endings.

```sh
python3 -B verification/check.py
```

The checker verifies [file digests](SHA256SUMS), the paper and question indexes, local declaration lines and both listening files. It independently enumerates 256 projected words and counts the matches of the four-note stencils. It reads the 87 package references without downloading them. To verify a downloaded public ZIP separately, match its digest to [the original checksums](records/stereolib-packages.sha256).

## Check a molecular shape after rounding

Run from the collection root. The script uses only the standard library.

```sh
python3 -B verification/rounded_shape.py | cmp - verification/data/rounded-shape.txt
```

[Family 008](../families/008/) gives the six edge lengths and the precise uncertainty model. The script constructs two 96-carbon point sets from the equations in the [study](../preprints/fiber/9419aa0.pdf). It bounds each distance using integer intervals. All six target lengths are different, so the order of corners is unique for any matching set. The first paper example corresponds to the second 24-step recording. We also checked the counts separately against the archived SDF coordinates in [shape-fiber.zip](../preprints/fiber/).

## Reproduce the geometry examples

From the same directory on Linux, reproduce five data files in a fresh location. These scripts perform finite checks using Python alone.

```sh
set -eu
out=$(mktemp -d)
src=formalizations/lean
python3 -B "$src/tools/export_cyclotetradecane.py" --out "$out"
python3 -B "$src/validation/ring-chronology/check_hexagon_cages.py" --examples "$out/examples" > "$out/cages.json"
python3 -B "$src/validation/ring-chronology/check_hexagon_turns.py" > "$out/turns.json"
for file in cages.json turns.json cyclotetradecane.json cyclotetradecane.xyz cyclotetradecane.sdf
do
  cmp "verification/data/$file" "$out/$file"
done
```

The [cage report](data/cages.json) includes 96 relabelings and the counts 0, 2, 4, 4, 4, 2. The [coordinate file](data/cyclotetradecane.json) stores exact integer triples in units of pm/√3. Use it for distance checks. The XYZ and SDF versions contain rounded coordinates.

## Read the Lean evidence

[Source register](../formalizations/README.md) · [All 88 assertion lines](../formalizations/endpoints.csv) · [Source inventory](records/origin.csv)

The two logs describe earlier focused runs on Lean 4.28.0 with cached dependencies, a 4 GiB aggregate memory limit and swap disabled for the build scope. Lake warned of local changes in dependency checkouts. Original filenames and module imports are preserved. Logs abbreviate the original project directory. Assertions count checks in two entry files. A correct axiom check still requires reading the statement to understand its assumptions.

For a tracked Git checkout, inspect each plan separately from the collection root. The following commands only print plans. They should select 98 and 134 project modules respectively.

```sh
cd formalizations/lean
python3 -B tools/build_lean_project_bounded.py --check --module TetraStereo.Combinatorics.HexagonCageResults
python3 -B tools/build_lean_project_bounded.py --check --module TetraStereo.Combinatorics.UniversalResults
```

The combined source extract contains 193 project modules. The earlier cage log counted a smaller source tree. The helper reads the Git index, so plan inspection requires a checkout. The original Lakefile refers to unrelated targets outside this extract. Never run an umbrella build. Any actual compilation requires the bounded helper, a single reviewed module and an enforced aggregate memory limit covering every descendant. See [Stereolib's build rules](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/BUILDING.md). There was no new Lean compilation for this edition.

## Source boundaries

| Original development archive | SHA-256 before extraction |
|---|---|
| `cage-proofs.zip` | `c76d28c5d61e614210e3e3cb9ed4f317d31c588fa05d9807361e5c152fd7a73a` |
| `universal-geometry.zip` | `82bfabbb5d8abee506d358f9b9bfb6ec00025250500dd18859372d2a399710b0` |

These identify the source archives, which are retained separately. The included subset has [its own inventory](records/origin.csv). The geometry note has been adapted for navigation, and shared sources appear once. The [history](../HISTORY.md) identifies the scope of the replay and unfinished work.
