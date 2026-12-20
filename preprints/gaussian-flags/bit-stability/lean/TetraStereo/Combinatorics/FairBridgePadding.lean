import TetraStereo.Combinatorics.FairBridgeThird
import TetraStereo.Combinatorics.SignedOrbit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! # Spectator bits preserve rates and remove the divisibility obstruction -/
namespace Graviterra.FairBridge
open SignedOrbit Fintype
open scoped Classical
noncomputable section
variable {s t : Finset ℕ} (h : s ⊆ t)

def split : Cube t ≃ Cube s × Cube (t \ s) where
  toFun x := (fun i => x ⟨i,h i.property⟩, fun i => x ⟨i,(Finset.mem_sdiff.mp i.property).1⟩)
  invFun y i := if e : i.val ∈ s then y.1 ⟨i,e⟩ else y.2 ⟨i,Finset.mem_sdiff.mpr ⟨i.property,e⟩⟩
  left_inv := by
    intro x
    funext i
    dsimp only
    split <;> rfl
  right_inv := by
    intro y
    apply Prod.ext
    · funext i
      simp [i.property]
    funext i
    simp [(Finset.mem_sdiff.mp i.property).2]

def pad (f : Cube s → Bool) (x : Cube t) := f ((split h x).1)

theorem pad_on (f : Cube s → Bool) (x : World) :
    pad h f (restrict t x) = f (restrict s x) := rfl

private lemma count_split (p : Cube s → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x => p ((split h x).1)).card =
      (Finset.univ.filter p).card * card (Cube (t \ s)) := by
  let e := split h
  have k : (Finset.univ.filter fun x => p ((split h x).1)).map e.toEmbedding =
      Finset.univ.filter p ×ˢ (Finset.univ : Finset (Cube (t \ s))) := by
    ext x
    rw [Finset.mem_map_equiv]
    simp [e]
  rw [← Finset.card_map e.toEmbedding,k,Finset.card_product,Finset.card_univ]

theorem pad_fair {f : Cube s → Bool} (hf : Fair f) : Fair (pad h f) :=
  (count_split h (fun x => f x = true)).trans
    ((congrArg (· * card (Cube (t \ s))) hf).trans
      (count_split h (fun x => f x = false)).symm)

theorem pad_count (f g : Cube s → Bool) : mismatch (pad h f) (pad h g) =
    mismatch f g * card (Cube (t \ s)) := count_split h (fun x => f x ≠ g x)

theorem pad_even {f g : Cube s → Bool} (hf : Fair f) (hg : Fair g)
    (extra : (t \ s).Nonempty) : 4 ∣ mismatch (pad h f) (pad h g) := by
  rw [pad_count]
  have e : 2 ∣ mismatch f g := ⟨_,(fair_counts _ _ hf hg).1.symm⟩
  have a : 2 ∣ card (Cube (t \ s)) := by
    simp only [Cube, card_fun,card_bool,card_coe]
    exact dvd_pow_self _ (Finset.card_pos.mpr extra).ne'
  exact Nat.mul_dvd_mul e a

def rate {X : Type} [Fintype X] (f g : X → Bool) : ℝ :=
  (mismatch f g : ℝ) / card X

theorem pad_rate (f g : Cube s → Bool) : rate (pad h f) (pad h g) = rate f g := by
  have a : (card (Cube (t \ s)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Cube (t \ s))).ne'
  rw [rate,pad_count,card_congr (split h),card_prod,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ a]
  rfl

#print axioms pad_fair
#print axioms pad_even
#print axioms pad_rate
end
end Graviterra.FairBridge
