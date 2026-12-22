import TetraStereo.Gaussian.ScalarNegativeFinite
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Graviterra — splitting off a cyclic group of maximal order

The free cover with one generator for every group element is self-dual.
The characters annihilating its kernel can take every value on a
generator of maximal order. Restricting such a character to the quotient
gives a retraction to the selected cyclic subgroup.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative.Grid

open Set Function
variable {V : Type} [AddCommGroup V] {n : ℕ} [NeZero n]

theorem twice {I : Type} [Fintype I] (P : AddSubgroup (I → ZMod n)) :
    annihilator (AddMonoidHom.mul : ZMod n →+ ZMod n →+ ZMod n)
      (annihilator AddMonoidHom.mul P) = P := by
  have h : Balanced (AddMonoidHom.mul : ZMod n →+ ZMod n →+ ZMod n) := by
    apply cyclic
    intro x k
    exact (mul_one x).symm.trans (k 1)
  have sub : P ≤ annihilator AddMonoidHom.mul (annihilator AddMonoidHom.mul P) := by
    intro u hu w hw
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans (hw _ hu)
  apply Eq.symm
  refine AddSubgroup.eq_of_le_of_card_ge sub (le_of_eq ?_)
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := annihilator AddMonoidHom.mul P))
  rw [h, mul_comm _ (Nat.card P),h]

def generator (h : ∀ v : V, n • v = 0) (x : V) : ZMod n →+ V :=
  let g : ℤ →+ V := {
    toFun k := k • x
    map_zero' := zero_smul _ _
    map_add' := fun a b => add_smul a b x }
  ZMod.lift n ⟨g,by change (n:ℤ) • x = 0; rw [natCast_zsmul,h]⟩

omit [NeZero n] in
theorem generator_one (h : ∀ v : V, n • v = 0) (x : V) : generator h x 1 = x := by
  have e : generator h x ((1:ℤ) : ZMod n) = (1:ℤ) • x := by
    unfold generator
    rw [ZMod.lift_coe]
    rfl
  simpa using e

variable [Fintype V] [DecidableEq V] (h : ∀ v : V, n • v = 0)

def cover : (V → ZMod n) →+ V where
  toFun t := ∑ v, generator h v (t v)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

omit [NeZero n] in
theorem at_single (x : V) (t : ZMod n) : cover h (Pi.single x t) = generator h x t := by
  change ∑ v, generator h v ((Pi.single x t : V → ZMod n) v) = _
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same]
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv,map_zero]
  simp

omit [DecidableEq V] [NeZero n] in
theorem cover_onto : Surjective (cover h) := by
  classical
  exact fun x => ⟨_,(at_single h x 1).trans (generator_one h x)⟩

def evaluateAt (x : V) : (V → ZMod n) →+ ZMod n where
  toFun w := w x
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NeZero n] [AddCommGroup V] in
theorem single_dot (w : V → ZMod n) (x : V) (t : ZMod n) :
    dot AddMonoidHom.mul w (Pi.single x t) = w x * t := by
  change ∑ v, w v * (Pi.single x t : V → ZMod n) v = _
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same]
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv,mul_zero]
  simp

omit [DecidableEq V] in
theorem character (x : V) (ord : addOrderOf x = n) :
    ∃ w ∈ annihilator AddMonoidHom.mul (cover h).ker, w x = 1 := by
  classical
  let P := annihilator AddMonoidHom.mul (cover h).ker
  let H := P.map (evaluateAt x)
  let r := Nat.card H
  have z : Pi.single x (r : ZMod n) ∈ (cover h).ker := by
    rw [← twice (cover h).ker]
    intro w hw
    rw [single_dot,mul_comm,← nsmul_eq_mul]
    have hw' : w x ∈ H := ⟨w,hw,rfl⟩
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_,hw'⟩ : H)))
  have m : r • x = 0 := by
    rw [AddMonoidHom.mem_ker,at_single,← Nat.smul_one_eq_cast,map_nsmul,generator_one] at z
    exact z
  have e : n ≤ r := Nat.le_of_dvd (Nat.card_pos (α := H))
    (ord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr m)
  have eq : H = ⊤ := AddSubgroup.eq_top_of_le_card H (by
    rw [Nat.card_eq_fintype_card,ZMod.card]
    exact e)
  exact (show (1:ZMod n) ∈ H from eq.symm ▸ AddSubgroup.mem_top _)

include h in
omit [DecidableEq V] in
theorem retract (x : V) (ord : addOrderOf x = n) : ∃ r : V →+ ZMod n, r x = 1 := by
  classical
  obtain ⟨w,hw,e⟩ := character h x ord
  let g : (V → ZMod n) →+ ZMod n := {
    toFun u := dot AddMonoidHom.mul u w
    map_zero' := by simp [dot]
    map_add' := by intros; simp [dot,add_mul,Finset.sum_add_distrib] }
  have f : (cover h).ker ≤ g.ker := fun u hu => hw u hu
  let r := (cover h).liftOfSurjective (cover_onto h) ⟨g,f⟩
  refine ⟨r,?_⟩
  have a : cover h (Pi.single x 1) = x := (at_single h x 1).trans (generator_one h x)
  have b : r (cover h (Pi.single x 1)) = g (Pi.single x 1) :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  rw [a] at b
  rw [b]
  change ∑ i, ((Pi.single x 1 : V → ZMod n) i) * w i = _
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same,one_mul,e]
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv,zero_mul]
  simp

#print axioms twice
#print axioms generator_one
#print axioms cover_onto
#print axioms at_single
#print axioms single_dot
#print axioms character
#print axioms retract

end Graviterra.ScalarIteration.Negative.Grid
end
