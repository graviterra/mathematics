import TetraStereo.Combinatorics.ActiveCubic
import TetraStereo.Combinatorics.SlotRank

/-! # Every mixed contraction detects at most two carrier forms

A nonzero mixed contraction on the quotient has a kernel of dimension
at most one. This kernel contains both private classes, so they are
proportional. The three-carrier exclusion bounds all detections by two.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}

variable {q r : Fin 5 → ℤ}

theorem detected_class (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f) (ht : PrivateLift b T)
    (hF : F ∈ nontrivialPeaks b) (hG : G ∈ nontrivialPeaks b)
    (hq : Site b F q) (hr : Site b G r) {x : ClassSpace b}
    (nz : twice (f G) (f F) (T x) ≠ 0) :
    quarticClass b r ∈ carrierSpan b F := by
  let D := (lowerCubic (f G)).comp ((lowerSlot (f F)).comp T)
  have top : LinearMap.ker D < ⊤ := by
    apply lt_of_le_not_ge le_top
    exact fun le => nz (LinearMap.mem_ker.mp (le (Submodule.mem_top (x:=x))))
  have small : finrank ℚ (LinearMap.ker D) ≤ 1 := by
    have d := Submodule.finrank_lt_finrank_of_lt top
    rw [finrank_top,quartic_quotient_dim hu (by omega)] at d
    omega
  have left : quarticClass b q ∈ LinearMap.ker D := by
    apply LinearMap.mem_ker.mpr
    change lowerCubic (f G) (contract (T (quarticClass b q)) (f F)) = 0
    rw [LinearMap.mem_ker.mp (ht.kill (fun i hi => (rules.van F hF i).mpr hi) hq.mem_span),
      map_zero]
  have right : quarticClass b r ∈ LinearMap.ker D := by
    apply LinearMap.mem_ker.mpr
    change twice (f G) (f F) (T (quarticClass b r)) = 0
    rw [twice_comm,twice,LinearMap.mem_ker.mp
      (ht.kill (fun i hi => (rules.van G hG i).mpr hi) hr.mem_span),map_zero]
  have eq : Submodule.span ℚ {quarticClass b q} = LinearMap.ker D := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr left)
    rw [finrank_span_singleton (private_class_ne_zero ho hu (by omega) hq)]
    exact small
  rw [←eq] at right
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hq.mem_span right

theorem full_private {F : Finset (Fin n)} (hF : F ∈ nontrivialPeaks b) :
    ∃ q, Site b F q := by
  obtain ⟨peak,size⟩ := mem_nontrivialPeaks.mp hF
  obtain ⟨q,rep⟩ := peak.1
  exact ⟨q,full_site peak rep size⟩

theorem detected_cap (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f) (ht : PrivateLift b T)
    (hG : G ∈ nontrivialPeaks b) (x : ClassSpace b) :
    ((nontrivialPeaks b).filter (fun F => twice (f G) (f F) (T x) ≠ 0)).card ≤ 2 := by
  let D := (nontrivialPeaks b).filter (fun F => twice (f G) (f F) (T x) ≠ 0)
  have one : (D.erase G).card ≤ 1 := by
    apply card_le_one.mpr
    intro A a B c
    by_contra ab
    obtain ⟨ag,mem⟩ := mem_erase.mp a
    obtain ⟨bg,mem'⟩ := mem_erase.mp c
    obtain ⟨ha,da⟩ := mem_filter.mp mem
    obtain ⟨hb,db⟩ := mem_filter.mp mem'
    obtain ⟨q,hq⟩ := full_private hG
    obtain ⟨r,hr⟩ := full_private ha
    obtain ⟨s,hs⟩ := full_private hb
    exact no_three_tags ho hu hn hq hr hs ag.symm bg.symm ab
      (detected_class ho hu hn rules ht ha hG hr hq da)
      (detected_class ho hu hn rules ht hb hG hs hq db)
  change D.card ≤ 2
  have sub : D ⊆ insert G (D.erase G) := fun i hi => by
    by_cases e : i = G
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨e,hi⟩))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

assert_kernel_only detected_class
assert_kernel_only detected_cap
#print axioms Zakharov.Lattice.detected_cap
end Zakharov.Lattice
