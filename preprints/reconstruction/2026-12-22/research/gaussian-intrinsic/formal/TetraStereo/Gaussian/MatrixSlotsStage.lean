import TetraStereo.Gaussian.MatrixSlotsPrefix

/-!
# Graviterra — finite operators on the multiplicity coordinates

Transport any partial row selection through the genuine exterior
coordinate equivalence. Its output at a word copies the same tail
and the same two secondary bits at every site.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear
variable {N m : ℕ} (h : N ≤ m)

def slotMap (f : Mask (Bits N)) : AddMonoid.End (Stage N m) :=
  (group h).symm.toAddMonoidHom.comp ((Mask.action (Block h) f).comp
    (group h).toAddMonoidHom)

theorem group_slotMap (f : Mask (Bits N)) (x : Stage N m) :
    group h (slotMap h f x) = Mask.action (Block h) f (group h x) :=
  (group h).apply_symm_apply _

theorem slotMap_mul (f g : Mask (Bits N)) :
    slotMap h f * slotMap h g = slotMap h (fun p => (f p).bind g) := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  change group h (slotMap h f (slotMap h g x)) = _
  rw [group_slotMap,group_slotMap,group_slotMap,← Mask.mul]
  rfl

theorem slotMap_zero : slotMap h (fun _ => none) = 0 := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  rw [group_slotMap,Mask.zero]
  exact (map_zero (group h)).symm

theorem slotMap_one : slotMap h some = 1 := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  rw [group_slotMap,Mask.one]
  rfl

lemma read_slotMap (f : Mask (Bits N)) (x : Stage N m) (w : Word m) :
    read N m (slotMap h f x) w = match f (headBits h w) with
      | none => 0
      | some b => read N m x (fill b w) := by
  rw [← group_read h,group_slotMap,Mask.apply]
  cases f (headBits h w) with
  | none => rfl
  | some b => exact congrArg (read N m x) (fill_twice b (fun _ : Fin N => false) w)

#print axioms group_slotMap
#print axioms slotMap_mul
#print axioms slotMap_zero
#print axioms slotMap_one
#print axioms read_slotMap

end Graviterra.MatrixSlots
