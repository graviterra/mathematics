import TetraStereo.Combinatorics.AlphabetPlacementBound

/-!
# A finite set of entropy clocks for arbitrary cell sizes

At outcome a and integer k from 1 through N−1, record the last time at
which its cell contains at most k outcomes. These clocks detect precisely
the actual pair losses, with repetitions when a cell grows by several
outcomes at once.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet Fintype Real
open scoped Classical
noncomputable section
variable {A X : Type} [Fintype A] {v : ℝ → A → X} {first : ℝ}

def cell (v : ℝ → A → X) (a : A) (t : ℝ) :=
  Finset.univ.filter fun b => v t b = v t a

theorem cell_mem (a b : A) (t : ℝ) : b ∈ cell v a t ↔ v t b = v t a := by simp [cell]

theorem cell_one (a : A) (t : ℝ) : 1 ≤ (cell v a t).card :=
  Finset.card_pos.mpr ⟨a,(cell_mem _ _ _).mpr rfl⟩

def clock (v : ℝ → A → X) (a : A) (k : ℕ) := sSup {t | (cell v a t).card ≤ k}

namespace LossPath
variable (h : LossPath v first)
include h

theorem cellGrowth (a : A) {t u : ℝ} (e : t ≤ u) : cell v a t ⊆ cell v a u := by
  intro b hb
  exact (cell_mem _ _ _).mpr (h.grows e _ _ ((cell_mem _ _ _).mp hb))

theorem firstCell (a : A) {t : ℝ} (e : t ≤ first) : cell v a t = {a} := by
  ext b
  rw [cell_mem,Finset.mem_singleton]
  exact (h.injective e).eq_iff

theorem firstMerge (a : A) (t : ℝ) (small : (cell v a t).card < card A) :
    ∃ b, b ≠ a ∧ t ≤ boundary v b a ∧ cell v a (boundary v b a) = cell v a t := by
  let U := Finset.univ \ cell v a t
  have non : U.Nonempty := by
    by_contra hn
    have eq : Finset.univ ⊆ cell v a t := by
      intro b hb
      exact by_contra fun e => hn ⟨b,Finset.mem_sdiff.mpr ⟨hb,e⟩⟩
    exact (not_le.mpr small) (Finset.card_univ.symm.le.trans (Finset.card_le_card eq))
  obtain ⟨b,hb,m⟩ := U.exists_min_image (fun z => boundary v z a) non
  have sep : v t b ≠ v t a := (cell_mem a b t).not.mp (Finset.mem_sdiff.mp hb).2
  have ne : b ≠ a := fun e => sep (congrArg _ e)
  have before := (h.last ne t).mp sep
  refine ⟨b,ne,before,Finset.Subset.antisymm ?_ (h.cellGrowth a before)⟩
  intro c hc
  by_contra bad
  have dist : v t c ≠ v t a := (cell_mem _ _ _).not.mp bad
  have off : c ≠ a := fun e => dist (congrArg _ e)
  exact ((h.last off _).mpr (m c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bad⟩)))
    ((cell_mem _ _ _).mp hc)

theorem clockTest (a : A) {k : ℕ} (hk : k ∈ Finset.Ico 1 (card A)) (t : ℝ) :
    (cell v a t).card ≤ k ↔ t ≤ clock v a k := by
  let D := {s | (cell v a s).card ≤ k}
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
  have n : D.Nonempty := ⟨first,by
    change (cell v a first).card ≤ k
    rwa [h.firstCell a le_rfl,Finset.card_singleton]⟩
  obtain ⟨u,all⟩ := h.late
  have upper : BddAbove D := by
    refine ⟨u,?_⟩
    intro s hs
    apply le_of_not_ge
    intro e
    have eq : cell v a s = Finset.univ := by
      ext b
      exact iff_of_true ((cell_mem _ _ _).mpr (h.grows e _ _ (all _ _))) (Finset.mem_univ _)
    change (cell v a s).card ≤ k at hs
    rw [eq,Finset.card_univ] at hs
    exact hi.not_ge hs
  refine ⟨fun g => le_csSup upper g,?_⟩
  intro le
  have last : clock v a k ∈ D := by
    let r := clock v a k
    obtain ⟨s,sl,agree⟩ := h.earlier (t := r) (fun b : ↥(cell v a r) => b.val)
      (fun _ => a) (fun b => (cell_mem _ _ _).mp b.property)
    obtain ⟨p,hp,e⟩ := exists_lt_of_lt_csSup n sl
    have inc : cell v a r ⊆ cell v a p := by
      intro b hb
      exact (cell_mem _ _ _).mpr (h.grows e.le _ _ (agree ⟨b,hb⟩))
    exact (Finset.card_le_card inc).trans hp
  exact (Finset.card_le_card (h.cellGrowth a le)).trans last

theorem clockOccurs (a : A) {k : ℕ} (hk : k ∈ Finset.Ico 1 (card A)) :
    ∃ b, b ≠ a ∧ clock v a k = boundary v b a := by
  have e := (h.clockTest a hk _).mpr le_rfl
  obtain ⟨b,ne,t,u⟩ := h.firstMerge a _ (e.trans_lt (Finset.mem_Ico.mp hk).2)
  exact ⟨b,ne,le_antisymm t ((h.clockTest a hk _).mp (u.symm ▸ e))⟩

theorem detects {a b : A} (ne : b ≠ a) :
    ∃ k ∈ Finset.Ico 1 (card A), clock v a k = boundary v b a := by
  let t := boundary v b a
  let k := (cell v a t).card
  have lost : b ∉ cell v a t := (cell_mem _ _ _).not.mpr ((h.last ne _).mpr le_rfl)
  have mem : k ∈ Finset.Ico 1 (card A) := by
    refine Finset.mem_Ico.mpr ⟨cell_one _ _,?_⟩
    have s : cell v a t ⊂ Finset.univ :=
      ⟨Finset.subset_univ _,fun e => lost (e (Finset.mem_univ _))⟩
    exact (Finset.card_lt_card s).trans_eq Finset.card_univ
  have le : t ≤ clock v a k := (h.clockTest a mem _).mp le_rfl
  have eq : cell v a t = cell v a (clock v a k) :=
    Finset.eq_of_subset_of_card_le (h.cellGrowth a le) ((h.clockTest a mem _).mpr le_rfl)
  refine ⟨k,mem,le_antisymm ?_ le⟩
  exact (h.last ne _).mp ((cell_mem _ _ _).not.mp (eq ▸ lost))

end LossPath
#print axioms LossPath.firstMerge
#print axioms LossPath.clockTest
#print axioms LossPath.clockOccurs
#print axioms LossPath.detects
end
end Graviterra.AlphabetPlacement
