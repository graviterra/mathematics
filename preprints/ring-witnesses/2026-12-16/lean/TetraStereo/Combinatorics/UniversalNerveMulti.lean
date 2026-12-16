import TetraStereo.Combinatorics.UniversalExchangeUnitCriterion
import Mathlib.Data.Finset.Powerset

/-!
# Covering a requested set of shifts by at most q starting geometries

One admissible placement can be replaced by the regular pose of a single
prime divisor, without losing any of its feasible powers. Each set of q
distinct primes is therefore a candidate cover. A request rules out the
candidate exactly when it misses every prime of the candidate.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve

open Nat

/-- All the paths start at one of at most q admissible placements. -/
def Multi (n q : ℕ) (K : Set ℕ) :=
  ∃ X : Finset (XYZ (Site n) → ℝ), X.card ≤ q ∧
    (∀ x ∈ X, x ∈ admissible n) ∧
    ∀ k ∈ K, ∃ x ∈ X, Moves (marking n) (admissible n) x (step n ^ k)

/-- The primes whose canonical witnesses miss the request k. -/
def missed (n k : ℕ) := n.primeFactors.filter (fun p => ¬ p ∣ k)

/-- Inclusion-minimal finite failure at budget q. -/
def MinimalFailure (n q : ℕ) (S : Finset ℕ) :=
  ¬ Multi n q S ∧ ∀ T ⊂ S, Multi n q T

variable {n q : ℕ} [NeZero n] (hn : 3 ≤ n)
include hn

theorem multi_iff (q : ℕ) (K : Set ℕ) :
    Multi n q K ↔ ∃ P ⊆ n.primeFactors, P.card ≤ q ∧ ∀ k ∈ K, ∃ p ∈ P, p ∣ k := by
  classical
  constructor
  · rintro ⟨X,small,adm,cover⟩
    have pick (x : ↥X) : ∃ p ∈ n.primeFactors, ∀ k : ℕ,
        Moves (marking n) (admissible n) x.val (step n ^ k) → p ∣ k := by
      let Kx := {k : ℕ | Moves (marking n) (admissible n) x.val (step n ^ k)}
      have all : realizes n (admissible n) Kx :=
        ⟨x.val,adm x.val x.property,fun _ h => h⟩
      rw [exact_criterion hn, Prime.not_coprime_iff_dvd] at all
      obtain ⟨p,pr,dn,d⟩ := all
      exact ⟨p,mem_primeFactors.mpr ⟨pr,dn,NeZero.ne n⟩,dvd_setGcd_iff.mp d⟩
    choose f sub divides using pick
    refine ⟨X.attach.image f,?_,Finset.card_image_le.trans (by simpa using small),?_⟩
    · intro p hp
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
      exact sub x
    intro k hk
    obtain ⟨x,hx,ok⟩ := cover k hk
    exact ⟨f ⟨x,hx⟩,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),divides ⟨x,hx⟩ k ok⟩
  rintro ⟨P,sub,small,cover⟩
  refine ⟨P.image (fun p => pose (n := n) p 1),Finset.card_image_le.trans small,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact pose_ok hn (prime_of_mem_primeFactors (sub hp)) _
  intro k hk
  obtain ⟨p,hp,d⟩ := cover k hk
  obtain ⟨pr,pn,_⟩ := mem_primeFactors.mp (sub hp)
  exact ⟨_,Finset.mem_image_of_mem _ hp,multiple hn pr pn d⟩

variable (hq : q ≤ n.primeFactors.card)
include hq

theorem multi_candidates (K : Set ℕ) :
    Multi n q K ↔ ∃ P ∈ n.primeFactors.powersetCard q, ∀ k ∈ K, ¬ P ⊆ missed n k := by
  rw [multi_iff hn]
  constructor
  · rintro ⟨P,sub,small,cover⟩
    obtain ⟨A,pa,an,sz⟩ := Finset.exists_subsuperset_card_eq sub small hq
    refine ⟨A,Finset.mem_powersetCard.mpr ⟨an,sz⟩,?_⟩
    intro k hk miss
    obtain ⟨p,hp,d⟩ := cover k hk
    exact (Finset.mem_filter.mp (miss (pa hp))).2 d
  rintro ⟨A,ha,hit⟩
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp ha
  refine ⟨A,sub,sz.le,?_⟩
  intro k hk
  obtain ⟨p,hp,present⟩ := Finset.not_subset.mp (hit k hk)
  exact ⟨p,hp,Classical.byContradiction fun d => present (Finset.mem_filter.mpr ⟨sub hp,d⟩)⟩

theorem multi_failure (K : Set ℕ) :
    ¬ Multi n q K ↔ ∀ P ∈ n.primeFactors.powersetCard q, ∃ k ∈ K, P ⊆ missed n k := by
  rw [multi_candidates hn hq]
  push Not
  rfl

/-- Even failure of an infinite request is witnessed by finitely many shifts. -/
theorem multi_obstruction {K : Set ℕ} (bad : ¬ Multi n q K) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ K ∧ S.card ≤ n.primeFactors.card.choose q ∧
      ¬ Multi n q S := by
  have reject (P : ↥(n.primeFactors.powersetCard q)) :
      ∃ k ∈ K, P.val ⊆ missed n k := (multi_failure hn hq _).mp bad P.val P.property
  choose f sub miss using reject
  refine ⟨Finset.univ.image f,?_,Finset.card_image_le.trans (by simp),?_⟩
  · intro k hk
    rw [Finset.mem_coe] at hk
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hk
    exact sub P
  apply (multi_failure hn hq _).mpr
  intro P hp
  exact ⟨f ⟨P,hp⟩,Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ _)),miss ⟨P,hp⟩⟩

theorem multi_bound {S : Finset ℕ} (h : MinimalFailure n q S) :
    S.card ≤ n.primeFactors.card.choose q := by
  obtain ⟨T,sub,size,bad⟩ := multi_obstruction hn hq h.1
  have eq : T = S := Finset.Subset.antisymm sub (Classical.byContradiction fun b => bad (h.2 T ⟨sub,b⟩))
  exact eq ▸ size

assert_kernel_only multi_iff
assert_kernel_only multi_candidates
assert_kernel_only multi_failure
assert_kernel_only multi_obstruction
assert_kernel_only multi_bound

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
