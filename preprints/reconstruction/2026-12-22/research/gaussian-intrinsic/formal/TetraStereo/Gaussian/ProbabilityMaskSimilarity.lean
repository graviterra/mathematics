import TetraStereo.Gaussian.ProbabilityMaskTransport
import TetraStereo.Gaussian.ProbabilityMaskKernel
import TetraStereo.Gaussian.ShearDyadicHomogeneity

/-!
# Graviterra — a single relabeling for every common action

A relabeling for two partitions with the same support works for every
triple of arithmetic actions commuting with the prefix selectors. It
fixes every arithmetic predicate stable under all of these selectors.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms

variable {a b c d : ℝ} {A B C F : Region} {u : Ultrafilter ℕ}

theorem Partition.remainder (p : Partition A B a b) : share (ProbabilityMask.rest A B) (1-a-b) := by
  have e := ((tendsto_const_nhds (x := (1:ℝ))).sub p.first).sub p.second
  apply e.congr
  intro n
  dsimp only
  change 1 - _ - _ = (((A n ∪ B n)ᶜ.card : ℕ) : ℝ) / _
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _),
    Finset.card_union_of_disjoint (p.dis n),MatrixSlots.bits_card,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
  rw [sub_div,add_div,div_self (by positivity),sub_add_eq_sub_sub]

def SameSupport (a b c d : ℝ) : Prop :=
  (a = 0 ↔ c = 0) ∧ (b = 0 ↔ d = 0) ∧ (1-a-b = 0 ↔ 1-c-d = 0)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) [Module ℚ (Space (gaussian I u hu))]

local notation "S" => gaussian I u hu
local notation "W" => Space S
local notation "E" => ring I u hu

theorem similarity (p : Partition A B a b) (q : Partition C F c d)
    (s : SameSupport a b c d) :
    ∃ j : W ≃ₗ[ℚ] W,
      (∀ {J : Type} [Fintype J] {P : Set (J → W)}, (ambient S).alg.has P →
        stable I u hu P → ∀ v, v ∈ P ↔ j ∘ v ∈ P) ∧
      ∀ X Y Z : AddMonoid.End W, common X → common Y → common Z →
        ∀ v, j (mix A B X Y Z v) = mix C F X Y Z (j v) := by
  have l := equivalent I u hu (A := A) (B := C) (p.first.mono_left hu)
    (q.first.mono_left hu) p.a_pos q.a_pos s.1
  have m := equivalent I u hu (A := B) (B := F) (p.second.mono_left hu)
    (q.second.mono_left hu) p.b_pos q.b_pos s.2.1
  have r := equivalent I u hu (A := rest A B) (B := rest C F) (p.remainder.mono_left hu)
    (q.remainder.mono_left hu) p.rest q.rest s.2.2
  let H := {X : AddMonoid.End W // common X}
  let K := H × H × H
  obtain ⟨f,hf,g,hg,fg,gf,k⟩ := unit_transport (fun i : K => i.1.val)
    (fun i => i.2.1.val) (fun i => i.2.2.val) (fun i => i.1.property)
      (fun i => i.2.1.property) (fun i => i.2.2.property) p.dis q.dis l m r
  let e : W ≃ₗ[ℚ] W := {
    toFun := f
    invFun := g
    left_inv := DFunLike.congr_fun gf
    right_inv := DFunLike.congr_fun fg
    map_add' := map_add f
    map_smul' := map_rat_smul f }
  refine ⟨e,?_,fun X Y Z x y z => DFunLike.congr_fun (k (⟨X,x⟩,⟨Y,y⟩,⟨Z,z⟩))⟩
  intro J _ P hp t v
  refine ⟨hf hp t v,fun a => ?_⟩
  have h := hg hp t _ a
  rwa [show g ∘ e ∘ v = v from funext fun _ => e.symm_apply_apply _] at h

#print axioms Partition.remainder
#print axioms similarity

end Graviterra.ProbabilityMask
end
