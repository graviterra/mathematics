import TetraStereo.Gaussian.Published
import TetraStereo.Gaussian.Separator
import TetraStereo.Gaussian.Variance

/-! Fresh copies and signed coordinates for uniform reports.
The inputs are (O1) for interchanges and (O2) for comparable pairs. -/
noncomputable section
open MeasureTheory Set Real
namespace Gaussian.Indicator.World
open Blocks Tail Asymptotic Fragment
variable {L : Type*} [Lattice L] [OrderBot L] (W : World L)

structure Copies (t : Finset ℕ) (X : L) where
  U : ℕ → L
  V : ℕ → L
  o1 : ∀ i, ∃ g : L ≃o L, (∀ A, W.d (g A) = W.d A) ∧ g X = U i ∧
    ∀ {s A}, s ⊆ t → W.Gen s A → g A = A
  opposite : ∀ i, W.d (U i ⊓ V i) = 0
  old : ∀ i {s A}, s ⊆ t → W.Gen s A → Separator.Law W.d W.G.std A (U i) (V i)
  other : ∀ i j, i ≠ j → Separator.Law W.d W.G.std (U i) (U j) (V j)

def SignedCoordinates : Prop :=
  ∀ {s t X}, Disjoint s t → W.Gen s X → Nonempty (W.Copies t X)

variable {W} {t : Finset ℕ} {X Y : L}
namespace Copies
variable (C : W.Copies t X)
theorem split (i : ℕ) {r A} (h : W.Con r A) (sub : r ⊆ t) :
    Signed.Splits W.d (C.U i) (C.V i) A := by
  induction h with
  | nil => exact Signed.split_bot W.zero
  | gen u => exact (Separator.separate W.mono W.modular (C.opposite i) (C.old i sub u)).2
  | enlarge st _ ih => exact ih (st.trans sub)
  | join _ _ h k => exact (Signed.closure W.mono W.modular (C.opposite i) (h sub) (k sub)).2.1

theorem fresh : Variance.Fresh W.d C.U (fun i => Signed.Splits W.d (C.U i) (C.V i)) where
  other h := (Separator.separate W.mono W.modular (C.opposite _) (C.other _ _ h)).2
  meet h k := (Signed.closure W.mono W.modular (C.opposite _) h k).1
  join h k := (Signed.closure W.mono W.modular (C.opposite _) h k).2.1
  distribute h k := (Signed.closure W.mono W.modular (C.opposite _) h k).2.2

theorem fixed (g : L ≃o L) (hg : ∀ {s A}, s ⊆ t → W.Gen s A → g A = A)
    {r A} (h : W.Con r A) (sub : r ⊆ t) : g A = A := by
  induction h with
  | nil => exact g.map_bot
  | gen u => exact hg sub u
  | enlarge st _ ih => exact ih (st.trans sub)
  | join _ _ h k => rw [map_sup,h sub,k sub]

include C in
theorem product (h : W.Con t Y) : W.d (X ⊓ Y) = W.d X * W.d Y := by
  have unit (i : ℕ) : W.d (C.U i) = W.d X := by
    obtain ⟨g,hd,hx,-⟩ := C.o1 i
    rw [← hx,hd]
  have pair (i j : ℕ) (ne : i ≠ j) : W.d (C.U i ⊓ C.U j) = W.d X ^ 2 := by
    rw [(Separator.separate W.mono W.modular (C.opposite j) (C.other i j ne)).1,unit,unit,sq]
  have joint (i : ℕ) : W.d (Y ⊓ C.U i) = W.d (X ⊓ Y) := by
    obtain ⟨g,hd,hx,hg⟩ := C.o1 i
    have hy := fixed g hg h (Finset.Subset.refl _)
    rw [inf_comm Y, ← hx, ← hd (X ⊓ Y), map_inf, hy]
  have nn (A : L) : 0 ≤ W.d A := W.zero ▸ W.mono (bot_le : ⊥ ≤ A)
  exact Variance.independence C.fresh W.modular W.mono nn W.mass unit pair
    (fun i => C.split i h (Finset.Subset.refl _)) joint
end Copies

theorem fresh_of_signed (h : W.SignedCoordinates) : W.Fresh := by
  intro s t X Y dis hx hy
  obtain ⟨C⟩ := h dis hx
  exact C.product hy

#print axioms Copies.fresh
#print axioms Copies.product
#print axioms fresh_of_signed

variable (W)
open Filter Topology
theorem field_infinite_lists (h : W.SignedCoordinates) :
    ∃ F G : ℕ → ℝ → L,
      (∀ i, Antitone (F i) ∧ Antitone (G i)) ∧
      (∀ i a, W.d (F i a) = upper a ∧ W.d (G i a) = upper a) ∧
      (∀ i j a b, W.d (F i a ⊓ F j b) = profile i j a b ∧
        W.d (G i a ⊓ G j b) = profile i j a b ∧ W.d (F i a ⊓ G j b) = upper a * upper b) ∧
      ∀ α : ℝ, 1 < α → α < √2 →
        Tendsto (fun n => W.d (span F n (level α n))) atTop (𝓝 0) ∧
        Tendsto (fun n => W.d (span G n (level α n))) atTop (𝓝 1) := by
  exact W.infinite_lists (fresh_of_signed h)

#print axioms field_infinite_lists
end Gaussian.Indicator.World
