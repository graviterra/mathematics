import TetraStereo.Combinatorics.GeoReducedMask

/-!
# Two facets without a gain

The two masks use the same first two coordinates. Forbidding the 57
sufficient patterns leaves just fourteen possible maximal supports.
-/
namespace Zakharov.Pair
open Family Family.Tetra Face Finset

def masks : List ℕ := [127,183,194,276,366,399,527,665,725,841,858,947,1004,1008]

def idx (x y : ℕ) := [0,4,7,9][x]?.getD 10 + y

theorem index_ok (x y z : Fin 4) (h : x.val+y.val+z.val = 3) :
    idx x y < 10 ∧ slot (idx x y) = (x.val,y.val,z.val) := by
  have all : ∀ a b c : Fin 4, a.val+b.val+c.val = 3 →
      idx a b < 10 ∧ slot (idx a b) = (a.val,b.val,c.val) := by decide +kernel
  exact all x y z h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem extend (s : ℕ) (lt : s < 1024) (bad : ¬ Good s) :
    ∃ m ∈ masks, ∀ j, s.testBit j → m.testBit j = true := by
  have all : (List.range 1024).all (fun i =>
      decide (Good i) || masks.any (fun m => i &&& m == i)) = true := by decide +kernel
  have e := List.all_eq_true.mp all s (List.mem_range.mpr lt)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at e
  obtain ⟨m,hm,eq⟩ := e.resolve_left bad
  refine ⟨m,hm,fun j hj => ?_⟩
  have hh := congrArg (fun v : ℕ => v.testBit j) eq
  simpa [Nat.testBit_and,hj] using hh

def allowed (m l x y z : ℕ) : Bool :=
  (decide (x+y+z < 3) || m.testBit (idx x y)) &&
    (decide (z ≠ 0) || l.testBit (idx x y))

variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {a b c d : I}

theorem bound_mask (P : Tetra B) (hd : Distinct a b c d)
    (bad : ¬ Good (P.faceMask a b c d)) :
    ∃ m ∈ masks, ∀ i, P.c i d = 0 → m.testBit (idx (P.c i a) (P.c i b)) = true := by
  obtain ⟨m,hm,sub⟩ := extend _ (P.faceMask_lt a b c d) bad
  refine ⟨m,hm,fun i hi => ?_⟩
  have h := P.total i
  rw [Chart.sum4 hd,hi] at h
  obtain ⟨lt,eq⟩ := index_ok (P.c i a) (P.c i b) (P.c i c) (by simpa using h)
  apply sub
  apply (P.faceMask_bit a b c d lt).2
  rw [eq]
  exact ⟨i,rfl,rfl,rfl,hi⟩

assert_kernel_only extend
assert_kernel_only bound_mask
end Zakharov.Pair
