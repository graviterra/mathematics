import TetraStereo.Combinatorics.UniversalMolDistanceEmbed
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Changing the field embedding of a squared-distance table

Only the distances have to lie in the field. The three pivot signs
must survive, but the coordinates need not belong to this field.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens

open HexagonStrip

namespace Transport
noncomputable section

variable {I : Type} {E : Subfield ℝ} (σ : E →+* ℝ)

def Moves (x y : ℝ) : Prop := ∃ t : E, (t : ℝ) = x ∧ σ t = y

variable {σ} {x y z w : ℝ}

theorem Moves.sub (h : Moves σ x y) (k : Moves σ z w) : Moves σ (x-z) (y-w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a-b,rfl,map_sub σ a b⟩

theorem Moves.add (h : Moves σ x y) (k : Moves σ z w) : Moves σ (x+z) (y+w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a+b,rfl,map_add σ a b⟩

theorem Moves.mul (h : Moves σ x y) (k : Moves σ z w) : Moves σ (x*z) (y*w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a*b,rfl,map_mul σ a b⟩

theorem Moves.half (h : Moves σ x y) : Moves σ (x/2) (y/2) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a/(1+1),by rw [Subfield.coe_div,Subfield.coe_add,Subfield.coe_one,one_add_one_eq_two],
    by rw [map_div₀,map_add,map_one,one_add_one_eq_two]⟩

theorem Moves.eq (h : Moves σ x y) (k : Moves σ z w) : x = z ↔ y = w := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  rw [σ.injective.eq_iff,Subtype.val_inj]

theorem Moves.zero (h : Moves σ x y) : x = 0 ↔ y = 0 :=
  h.eq ⟨0,rfl,map_zero σ⟩

theorem Moves.rat (σ : E →+* ℝ) (q : ℚ) : Moves σ q q :=
  ⟨q,by simp,map_ratCast σ q⟩

variable {D F : I → I → ℝ}

def Maps (σ : E →+* ℝ) (D F : I → I → ℝ) := ∀ i j, Moves σ (D i j) (F i j)

theorem Maps.gram (h : Maps σ D F) (a : I) :
    Maps σ (gramAt D a) (gramAt F a) := fun i j => (((h i a).add (h j a)).sub (h i j)).half

theorem Maps.next (h : Maps σ D F) (a : I) : Maps σ (peel D a) (peel F a) :=
  fun i j => ((h a a).mul (h i j)).sub ((h a i).mul (h a j))

assert_kernel_only Moves.sub
assert_kernel_only Moves.add
assert_kernel_only Moves.mul
assert_kernel_only Moves.half
assert_kernel_only Moves.eq
assert_kernel_only Moves.zero
assert_kernel_only Moves.rat
assert_kernel_only Maps.gram
assert_kernel_only Maps.next
end
end Transport
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens

