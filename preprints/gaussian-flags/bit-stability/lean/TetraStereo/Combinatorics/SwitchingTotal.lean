import TetraStereo.Combinatorics.SwitchingOrbit
import TetraStereo.Combinatorics.SwitchingAverage

/-! # The sum of all the arms is invariant even when selection depends on the context -/
namespace Graviterra.Switching
open GridMetric RankForcing RankForcing.Table SignedSelection Replication BorrowedBit
noncomputable section
variable {ι : Type} [DecidableEq ι] {n : ℕ}
  {S : Rules} (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S
local notation "J" => Bits (Fin n)
local notation "α" => Equiv.Perm (Bits ι)
open scoped Classical
namespace Deck
variable (d : Deck ι n)
open CubePaths Fintype

lemma agree_full (x y : Bits ι) :
    Agree d.full x y ↔ Agree d.base x y ∧ ∀ j, x (d.pool j) = y (d.pool j) := by
  simp only [Agree,full,Finset.mem_union,Finset.mem_map]
  constructor
  · exact fun h => ⟨fun i hi => h i (.inl hi),fun j => h _ (.inr ⟨j,Finset.mem_univ _,rfl⟩)⟩
  rintro ⟨hb,hp⟩ i (a|⟨j,_,rfl⟩)
  · exact hb i a
  exact hp j

lemma respects_full : Respects d.select d.full := by
  intro x y
  rw [view_iff,view_iff,agree_full,agree_full,agree_base,agree_base]
  change (_ ∧ _) ∧ (∀ j, d.edit id (fun _ => blank) id x (d.pool j) =
      d.edit id (fun _ => blank) id y (d.pool j)) ↔ _
  simp only [select,shuffle,Equiv.coe_fn_mk,edit_ctx,id_eq,edit_a,edit_pool]
  apply and_congr_right
  rintro ⟨a,_⟩
  rw [a]
  constructor
  · intro a j
    obtain ⟨i,rfl⟩ := (Equiv.swap blank (d.ctx y)).surjective j
    exact a i
  exact fun a j => a _

lemma respects_base : Respects d.select d.base := by
  intro x y
  rw [view_iff,view_iff,agree_base,agree_base]
  simp [select,shuffle]

lemma total : (∑ j : J, indicator (d.arm j)) =
    ((card (J) : ℝ) - 1) • indicator d.base + indicator d.full := by
  funext i
  rw [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases m : i ∈ d.base
  · simp [indicator,arm,full,m]
  by_cases f : ∃ j, d.pool j = i
  · obtain ⟨j,rfl⟩ := f
    simp [indicator,arm,full,d.pool.injective.eq_iff]
  simp [indicator,arm,full,m,f,fun j => Ne.symm (not_exists.mp f j)]

variable [Fintype ι]

theorem fix_total :
    schedule h u d.select (∑ j, indicator (d.arm j)) =
    schedule h u 1 (∑ j, indicator (d.arm j)) := by
  rw [d.total,identity,chart_eq]
  have nn : 0 ≤ (card (J) : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast
    (show 1 ≤ card (J) from Fintype.card_pos))
  exact ((level (family h u).product calibrated_half d.respects_base).smul nn).add
    (level (family h u).product calibrated_half d.respects_full)

theorem arm_cost (j : J) :
    sq (G) (panel h u 1 (d.arm blank)) (panel h u 1 (d.arm j)) =
    2 - if j = blank then 2 else 0 := by
  by_cases e : j = blank
  · simp [e,sq_same]
  rw [if_neg e,sub_zero]
  unfold panel
  rw [identity,identity]
  have v := (standardFlat h u).euclid (indicator (d.arm blank)) (indicator (d.arm j))
  refine v.trans ?_
  have f : (fun i => (indicator (d.arm blank) i - indicator (d.arm j) i)^2) =
      fun i => (if i = d.pool blank then (1:ℝ) else 0) + (if i = d.pool j then 1 else 0) := by
    funext i
    by_cases a : i = d.pool blank
    · subst i
      norm_num [indicator,arm,d.pool.injective.eq_iff,Ne.symm e]
    by_cases b : i = d.pool j
    · subst i
      norm_num [indicator,arm,d.pool.injective.eq_iff,e]
    simp [indicator,arm,a,b]
  rw [f,Finset.sum_add_distrib]
  norm_num

#print axioms fix_total
#print axioms arm_cost
end Deck
end
end Graviterra.Switching
