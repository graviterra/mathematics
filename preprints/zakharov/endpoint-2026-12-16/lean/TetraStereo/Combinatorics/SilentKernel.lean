import TetraStereo.Combinatorics.SilentAxis
import TetraStereo.Combinatorics.ActiveResult

/-! # A large contraction kernel from a single missing coordinate -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


theorem silent_extend (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f) (ht : PrivateLift b T)
    (rank : 5 ≤ normalRank f (nontrivialPeaks b)) :
    ∃ F ∈ nontrivialPeaks b,
      4 ≤ normalRank f (insert F ((nontrivialPeaks b).filter (SilentAt b f T))) := by
  let D := (nontrivialPeaks b).filter (SilentAt b f T)
  have bound : 3 ≤ normalRank f D :=
    rules.rank_three (filter_subset _ _) (le_trans (by decide) (silent_floor ho hu hn rules ht))
  by_cases e : normalSpan f (nontrivialPeaks b) ≤ normalSpan f D
  · obtain ⟨F,hF⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (support_floor ho hu hn))
    refine ⟨F,hF,?_⟩
    exact le_trans (le_trans (by decide : 4 ≤ 5) rank) (Submodule.finrank_mono
      (e.trans (normalSpan_mono _ (subset_insert _ _))))
  obtain ⟨F,hF,h⟩ : ∃ F ∈ nontrivialPeaks b, f F ∉ normalSpan f D := by
    by_contra! bad
    apply e
    apply Submodule.span_le.mpr
    rintro _ ⟨F,mem,rfl⟩
    exact bad F mem
  have lt : normalRank f D < normalRank f (insert F D) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (normalSpan_mono f (subset_insert _ _))
      (fun le => h (le (normalSpan_mem f (mem_insert_self _ _)))))
  exact ⟨F,hF,lt_of_le_of_lt bound lt⟩

theorem silent_kernel (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f) (ht : PrivateLift b T)
    (rank : 5 ≤ normalRank f (nontrivialPeaks b)) :
    ∃ F ∈ nontrivialPeaks b, ∃ x, Site b F x ∧
      3 ≤ finrank ℚ (LinearMap.ker (contract (T (quarticClass b x)))) := by
  obtain ⟨F,hF,big⟩ := silent_extend ho hu hn rules ht rank
  obtain ⟨x,hx⟩ := full_private hF
  obtain ⟨e,test⟩ := silent_axis rank
  let V := normalSpan f (insert F ((nontrivialPeaks b).filter (SilentAt b f T)))
  let L := contract (T (quarticClass b x))
  have killed (G) (hG : G ∈ nontrivialPeaks b) : V ≤ LinearMap.ker ((lowerCubic (f G)).comp L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U,hU,rfl⟩
    apply LinearMap.mem_ker.mpr
    change U ∈ insert F ((nontrivialPeaks b).filter (SilentAt b f T)) at hU
    rcases mem_insert.mp hU with equal|s
    · subst U
      have z := ht.kill (fun i hi => (rules.van F hF i).mpr hi) hx.mem_span
      rw [LinearMap.comp_apply,show L (f F) = 0 from LinearMap.mem_ker.mp z,map_zero]
    exact (mem_filter.mp s).2 G hG _
  let g : Form5 →ₗ[ℚ] ℚ := (LinearMap.proj (cubIndex e e e)).comp L
  have le : V ⊓ LinearMap.ker g ≤ LinearMap.ker L := by
    rintro a ⟨ha,h⟩
    exact LinearMap.mem_ker.mpr (test (L a) (fun G hG =>
      LinearMap.mem_ker.mp (killed G hG ha)) (LinearMap.mem_ker.mp h))
  refine ⟨F,hF,x,hx,le_trans ?_ (Submodule.finrank_mono le)⟩
  have d := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker g)
  have cap := Submodule.finrank_le (V ⊔ LinearMap.ker g)
  have r := g.finrank_range_add_finrank_ker
  have low := Submodule.finrank_le (LinearMap.range g)
  rw [finrank_self] at low
  rw [form_dim] at cap r
  change 4 ≤ finrank ℚ V at big
  omega

assert_kernel_only silent_extend
assert_kernel_only silent_kernel
#print axioms Zakharov.Lattice.silent_kernel
end Zakharov.Lattice
