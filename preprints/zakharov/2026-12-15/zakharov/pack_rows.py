"""Emit the lift rows and bounded kernel checks for GeoFaceInput.lean."""
from generate_face import code, source

folder, sp = source()
rows = sp.load_tables(folder / "tables")
reps = list(sp.representatives(rows))
parts = [set() for _ in range(94)]
for i, f in enumerate(reps):
    parts[i // 4].update(sp.orbit(f))
for i, f in enumerate(sorted(f for f in rows if not sp.anchor(f))):
    parts[i % len(parts)].add(f)
if set().union(*parts) != rows or sum(map(len, parts)) != len(rows):
    raise ValueError("not a partition of the lift table")
print("""import TetraStereo.Combinatorics.GeoFaceRows

/-! Full unfiltered large-face inputs, encoded as base-five integers.
Each batch has its own proposed part of the anchor list. The proof checks
that every input which passes the line tests does belong in that part
up to an explicit symmetry, and also contributes the corresponding bit
to the side table. -/
namespace Zakharov.Face
open Prepared
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
""")
nums = []
for i, group in enumerate(parts):
    print("def raw%d : List ℕ := [%s]" % (i, ",".join(str(code(r)) for r in sorted(group))))
    print(f"theorem raw{i}_ok : verifyInput (part{i},raw{i}) = true := by decide +kernel\n")
    nums.append(str(i))

print("def inputs : List (List ℕ) := [" + ",".join("raw"+i for i in nums) + "]")
print("def chunks := groups.zip inputs")
print("""
theorem raw_count : inputs.flatten.length = 2604 := by decide +kernel
theorem no_drop : inputs.length = groups.length := by decide +kernel
theorem raw_ok : chunks.all verifyInput = true := by
  simp only [chunks, groups,inputs,List.zip_cons_cons,List.zip_nil_left,List.all_cons,List.all_nil,
    """ + ",".join("raw"+i+"_ok" for i in nums) + """,Bool.and_self]

assert_kernel_only raw_count
assert_kernel_only no_drop
assert_kernel_only raw_ok
end Zakharov.Face""")
