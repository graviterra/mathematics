import TetraStereo.Combinatorics.LeapCodeCollision
import TetraStereo.Combinatorics.UniversalNerveCompression
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Actual movement tests, complementary readings, and uncompressed distance
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

open UniversalStereo
variable {n q p r a : ℕ} [NeZero n] {S : Finset ℕ}

def response (n p k : ℕ) [NeZero n] :=
  Moves (marking n) (admissible n) (pose p 1) (step n ^ k)

theorem pose_bit (hn : 3 ≤ n) (hp : p ∈ n.primeFactors) (k : ℕ) :
    pose p 1 ∈ admissible n ∧ (response n p k ↔ p ∣ k) := by
  obtain ⟨pr,dv,_⟩ := mem_primeFactors.mp hp
  exact ⟨pose_ok hn pr _,divisor_period hn pr.ne_one dv k⟩

theorem read_cut (hn : 3 ≤ n) {B : Finset ℕ}
    (hb : B ∈ cuts n.primeFactors q (S.image (missed n)) a) :
    ∃ k ∈ S, (∀ p ∈ n.primeFactors, p ∈ B ↔ response n p k) ∨
      (∀ p ∈ n.primeFactors, p ∈ B ↔ ¬ response n p k) := by
  rcases (mem_filter.mp hb).2.2 with l|l
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp l
    refine ⟨k,hk,Or.inr (fun p hp => ?_)⟩
    simp [missed,hp,(pose_bit hn hp k).2]
  obtain ⟨k,hk,e⟩ := mem_image.mp l
  refine ⟨k,hk,Or.inl (fun p hp => ?_)⟩
  have x : p ∈ missed n k ↔ p ∈ n.primeFactors \ B := by rw [e]
  rw [(pose_bit hn hp k).2]
  simp only [missed,mem_filter,hp,true_and,mem_sdiff] at x
  exact not_iff_not.mp x.symm

theorem response_twins (hn : 3 ≤ n) (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) :
    Twins S p r ↔ ∀ k ∈ S, response n p k ↔ response n r k := by
  simp only [Twins,fun k => (pose_bit hn hp k).2,fun k => (pose_bit hn hr k).2]

/-- Every row that agrees on p and r descends to one fewer prime. Its
trace is still part of an antichain. This argument also applies when
some rows disagree. -/
theorem raw_distance (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (h : MinimalFailure n q S) (hp : p ∈ n.primeFactors) (_hr : r ∈ n.primeFactors)
    (ne : p ≠ r) :
    S.card ≤ (2*q-1).choose (q-1) + dist (S.image (missed n)) p r := by
  let W := n.primeFactors.erase p
  let F := S.image (missed n)
  let G := F.filter fun A => p ∈ A ↔ r ∈ A
  let f (A : Finset ℕ) := (univ : Finset ↥W).filter fun x => x.val ∈ A
  have eq {A B : Finset ℕ} (ha : A ∈ G) (hb : B ∈ G) (sub : f A ⊆ f B) : A = B := by
    obtain ⟨e,s⟩ := mem_filter.mp ha
    obtain ⟨t,c⟩ := mem_filter.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp t
    have pass {x : ℕ} (hx : x ∈ missed n i) (nx : x ≠ p) : x ∈ missed n j := by
      let y : ↥W := ⟨x,mem_erase.mpr ⟨nx,(mem_filter.mp hx).1⟩⟩
      exact (mem_filter.mp (sub (show y ∈ f (missed n i) from
        mem_filter.mpr ⟨mem_univ _,hx⟩))).2
    obtain ⟨P,_,l,u⟩ := private_row hn (by omega) h hi
    have s' : P ⊆ missed n j := by
      intro x hx
      by_cases same : x = p
      · subst x
        exact c.mpr (pass (s.mp (l hx)) ne.symm)
      exact pass (l hx) same
    rw [u _ hj s']
  have ac : IsAntichain (· ⊆ ·) (↑(G.image f) : Set (Finset ↥W)) := by
    intro A ha B hb d
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    exact fun l => d (congrArg f (eq hA hB l))
  have c : (G.image f).card = G.card :=
    card_image_iff.mpr (fun _ ha _ hb e => eq ha hb (subset_of_eq e))
  have cw : Fintype.card ↥W = 2*q-1 := by
    rw [Fintype.card_coe,show W = n.primeFactors.erase p from rfl,card_erase_of_mem hp,w]
  have b := ac.sperner
  rw [c,cw,show (2*q-1)/2 = q-1 by omega] at b
  have z := card_filter_add_card_filter_not (s := F) (fun A => p ∈ A ↔ r ∈ A)
  change G.card + dist F p r = F.card at z
  have fsz : F.card = S.card := card_image_iff.mpr (missed_inj hn (by omega) h)
  change S.card ≤ _ + dist F p r
  omega

assert_kernel_only pose_bit
assert_kernel_only read_cut
assert_kernel_only response_twins
assert_kernel_only raw_distance

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
