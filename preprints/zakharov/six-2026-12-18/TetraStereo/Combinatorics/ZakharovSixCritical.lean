import TetraStereo.Combinatorics.ZakharovSixMoments
import TetraStereo.Combinatorics.ZakharovSixIrrational
import TetraStereo.Combinatorics.ZakharovSixSilent
import TetraStereo.Combinatorics.ZakharovSixResidual

/-!
# A two-way extremal criterion in dimension six

Choose the greatest number of rational coordinates possible over a fixed
prime limit field, allowing changes of the entire configuration. Every
admissible competitor of that shape then obeys the same obstructions.
-/

namespace Zakharov.Six
variable {K : Type} [Field K] [CharZero K] {n h k : ℕ}

/-- A blocking support exists for *every* proposed rational coordinate
and for *every* covering family used in the linear test. -/
structure Blocked (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K) : Prop
    extends Reduced X Y where
  quintic : ∀ w, Moments (fun i => pack (X i) (Y i)) w → w = 0
  survives : ∀ r, ∃ s, Active (augmented X r) s ∧ HeightSpan (augmented X r) Y s
  dependent : ∀ C, CoversSpan X Y C →
    ∃ s, C s ∧ ∀ e, OnBase X s e → e ∈ silentSpan X Y C

def ExistsAt (K : Type) [Field K] [CharZero K] (n h k : ℕ) : Prop :=
  ∃ (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K), Admissible X Y

theorem blocked_of_maximal (M : PrimeModel K) (five : Stable 5)
    (hn : L 6 < n) (hd : h+(k+1) = 6) (maximal : ¬ ExistsAt K n (h+1) k)
    {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}
    (adm : Admissible X Y) : Blocked X Y := by
  have full : Full X Y := by
    by_contra nf
    obtain ⟨U, V, _, hav⟩ := promote_spanning hn (by omega) adm
      (M.unsplit five hn hd adm).spans nf
    exact maximal ⟨U, V, hav⟩
  refine ⟨reduced_of_full hn (by omega) adm (M.unsplit five hn hd adm) full,
    M.quintic hd (Lower.threshold hn) adm, ?_, ?_⟩
  · intro r
    by_contra! hsmall
    obtain ⟨Z, hz⟩ := exchange adm r hsmall
    exact maximal ⟨_, Z, hz⟩
  · intro C cover
    by_contra! hfree
    obtain ⟨r, Z, hz⟩ := exchange_of_span adm cover hfree
    exact maximal ⟨augmented X r, Z, hz⟩

/-- Every alternative array over this field is allowed, including
changes to the rational projection and to the site populations. -/
structure Peak (K : Type) [Field K] [CharZero K] (n h k : ℕ) : Prop where
  attained : ExistsAt K n h (k+1)
  higher : ¬ ExistsAt K n (h+1) k
  all : ∀ (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin (k+1) → K),
    Admissible X Y → Blocked X Y

/-- Extra restrictions when there are two heights. The identity grouping
always admits the required rows by admissibility. -/
structure TwoHeight (X : Fin n → Fin 4 → ℚ) (Y : Fin n → Fin 2 → K) : Prop
    extends Obstructed X Y where
  no_glue : ∀ {G : Type} [Fintype G] (group : Supports X → G),
    ∃ g, ¬ Compatible X Y (differences X group) group g
  ratio : ∀ {G : Type} [Fintype G] (group : Supports X → G) (p : G → Row K),
    (∀ g, GroupRow X Y group g (p g)) →
    ∀ u v : Row K, det u v ≠ 0 →
      ∃ g, ¬ Aligned u v (p g) ∧
        ∃ x ∈ cancellations Y (differences X group) g, x ≠ 0 ∧ read (p g) x = 0 ∧
          ∃ t : K, (∀ q : ℚ, t ≠ (q : K)) ∧ t • x ∈ cancellations Y (differences X group) g

theorem two_height_of_large {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    (hn : L 6 < n) (adm : Admissible X Y) : TwoHeight X Y := by
  refine ⟨obstructed_of_large hn adm, ?_, ?_⟩
  · intro G _ group
    by_contra! hc
    exact hn.not_ge (six_interactions adm (differences X group) group
      (fun w hw => Submodule.subset_span ⟨w, hw, rfl, rfl⟩) hc)
  · intro G _ group p h u v hd
    exact irrational_overlap hn adm group p h hd

/-- Here the final index of Peak counts heights remaining after one exchange. -/
def Critical (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : PrimeModel K),
    Peak K n 2 3 ∨ Peak K n 3 2 ∨
      (Peak K n 4 1 ∧ ∀ (X : Fin n → Fin 4 → ℚ) (Y : Fin n → Fin 2 → K),
        Admissible X Y → TwoHeight X Y)

theorem critical_of_plain (M : PrimeModel K) (five : Stable 5)
    (hn : L 6 < n) {Z : Fin n → Fin 6 → K} (ha : Plain Z) : Critical n := by
  refine ⟨K, inferInstance, inferInstance, M, ?_⟩
  by_cases four : ExistsAt K n 4 2
  · have last : ¬ ExistsAt K n 5 1 := by
      rintro ⟨_, _, h⟩
      exact hn.not_ge (six_one h)
    exact .inr (.inr ⟨⟨four, last, fun _ _ => blocked_of_maximal M five hn rfl last⟩,
      fun _ _ => two_height_of_large hn⟩)
  by_cases three : ExistsAt K n 3 3
  · exact .inr (.inl ⟨three, four, fun _ _ => blocked_of_maximal M five hn rfl four⟩)
  let X := fun _ : Fin n => (0 : Fin 0 → ℚ)
  have us : Unsplit X Z := M.unsplit five hn rfl ha
  have lo := Lower.ninety_six
  have num : 2 ≤ n := by omega
  obtain ⟨U,V,au,su⟩ := promote_unsplit ha us
    (fun h => h.inactive ha (zero_active num X))
  obtain ⟨A,B,aa⟩ := promote au (su.segment num)
  exact .inl ⟨⟨A, B, aa⟩, three, fun _ _ => blocked_of_maximal M five hn rfl three⟩

theorem Peak.plain (hd : h + (k+1) = 6) (p : Peak K n h k) :
    ∃ Y : Fin n → Fin 6 → K, Plain Y := by
  obtain ⟨_, _, ha⟩ := p.attained
  rw [← hd]
  exact ⟨_, ha.packed⟩

theorem stable_iff_no_critical (five : Stable 5) :
    Stable 6 ↔ ¬ Critical (L 6 + 1) := by
  rw [stable_iff_plain]
  constructor
  · rintro st ⟨K, _, _, M, h⟩
    have ex : ∃ Y : Fin (L 6 + 1) → Fin 6 → K, Plain Y := by
      rcases h with p|p|⟨p,_⟩
      · exact p.plain rfl
      · exact p.plain rfl
      · exact p.plain rfl
    obtain ⟨Y, ha⟩ := ex
    exact st K M Y ha
  · intro nc K _ _ M Y ha
    exact nc (critical_of_plain M five (Nat.lt_succ_self _) ha)

end Zakharov.Six
