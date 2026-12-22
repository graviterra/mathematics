import TetraStereo.Gaussian.ProbabilityMaskPortions

/-!
# Graviterra — two synchronized chains of moving prefix projections

Rows are split into pairs. Each half contains a nested interval of
any prescribed proportion. One permutation swaps the two intervals
simultaneously at every threshold.
-/

noncomputable section
namespace Graviterra.ProbabilityPlane
open Filter Hat Shear MatrixSlots ProbabilityMask
open scoped Topology

def order (n : ℕ) : Bits (depth n) ≃ Bool × Fin (2^n) :=
  Fintype.equivOfCardEq (by
    rw [bits_card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    change 2^(n+1) = _
    rw [pow_succ,mul_comm])

def side (i : Bool) (t : ℝ) : Region :=
  fun n => Finset.univ.filter fun p =>
    (order n p).1 = i ∧ (order n p).2.val < count (t/2) n

theorem side_mem (i : Bool) (t : ℝ) (n : ℕ) (p : Bits (depth n)) :
    p ∈ side i t n ↔ (order n p).1 = i ∧ (order n p).2.val < count (t/2) n :=
  by simp [side]

theorem full_count (n : ℕ) : count (1/2) n = 2^n := by
  change ⌊(2:ℝ)^(n+1) * (1/2)⌋₊ = _
  rw [pow_succ,mul_assoc,show (2:ℝ) * (1/2) = 1 by norm_num,mul_one]
  exact_mod_cast Nat.floor_natCast (R := ℝ) (2^n)

theorem full_mem (i : Bool) (n : ℕ) (p : Bits (depth n)) :
    p ∈ side i 1 n ↔ (order n p).1 = i := by
  rw [side_mem,full_count,and_iff_left (order n p).2.isLt]

variable {s t : ℝ}

theorem grows (h : s ≤ t) (n : ℕ) : count (s/2) n ≤ count (t/2) n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem nested (i : Bool) (h : s ≤ t) (n : ℕ) : side i s n ⊆ side i t n :=
  fun p hp => by
    rw [side_mem] at hp ⊢
    exact ⟨hp.1,hp.2.trans_le (grows h n)⟩

theorem opposite {i j : Bool} (h : i ≠ j) (s t : ℝ) (n : ℕ) :
    Disjoint (side i s n) (side j t n) :=
  Finset.disjoint_left.mpr fun _ x y =>
    h (((side_mem _ _ _ _).mp x).1.symm.trans ((side_mem _ _ _ _).mp y).1)

theorem cover (n : ℕ) : side false 1 n ∪ side true 1 n = Finset.univ := by
  ext p
  rw [Finset.mem_union,full_mem,full_mem]
  simp

theorem proportion (i : Bool) (ht : 0 ≤ t) (le : t ≤ 1) : share (side i t) (t/2) := by
  apply portion (by positivity)
  intro n
  have h := grows le n
  rw [full_count] at h
  let f := fun k : Fin (count (t/2) n) => (order n).symm (i,k.castLE h)
  have g : Function.Injective f := fun k l e =>
    Fin.ext (congrArg (fun q => q.2.val) ((order n).symm.injective e))
  have e : side i t n = Finset.univ.image f := by
    ext p
    rw [side_mem,Finset.mem_image]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨⟨(order n p).2.val,b⟩,Finset.mem_univ _,?_⟩
      apply (order n).injective
      unfold f
      rw [Equiv.apply_symm_apply]
      exact Prod.ext a.symm rfl
    rintro ⟨k,_,rfl⟩
    simp [f]
  rw [e,Finset.card_image_of_injective _ g,Finset.card_univ,Fintype.card_fin]

def reflect (n : ℕ) (p : Bits (depth n)) :=
  (order n).symm (!(order n p).1,(order n p).2)

theorem reflect_reflect (n : ℕ) (p : Bits (depth n)) :
    reflect n (reflect n p) = p := by simp [reflect]

theorem reflect_mem (i : Bool) (t : ℝ) (n : ℕ) (p : Bits (depth n)) :
    reflect n p ∈ side i t n ↔ p ∈ side (!i) t n := by
  simp only [side_mem,reflect,Equiv.apply_symm_apply]
  cases i <;> cases (order n p).1 <;> simp

#print axioms order
#print axioms side_mem
#print axioms full_count
#print axioms full_mem
#print axioms grows
#print axioms nested
#print axioms opposite
#print axioms cover
#print axioms proportion
#print axioms reflect_reflect
#print axioms reflect_mem

end Graviterra.ProbabilityPlane
end
