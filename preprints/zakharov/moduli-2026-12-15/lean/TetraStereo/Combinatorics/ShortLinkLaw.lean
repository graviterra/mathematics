import TetraStereo.Combinatorics.ShortLinkMean
import TetraStereo.Combinatorics.ShortLinkPeriod
import TetraStereo.Combinatorics.ShortLinkEventually

/-!
# An eventual divisibility law for each fixed configuration

At a fixed integral mean, the lengths of nonconstant lists producing
that mean are closed under addition. The positive lengths are eventually
the multiples of one number, with zero denoting no positive lengths.
The finite union over all possible means accounts for every failure.
-/
namespace Zakharov.Link
open Finset EmptySimplexPacking
variable {r d : ℕ} (X : Configuration (Fin r) d)

theorem law :
    ∃ M : ℕ, ∃ D : Finset ℕ, 0 ∉ D ∧ ∀ n ≥ M,
      (¬ Hollow n (reduce n X)) ↔ ∃ a ∈ D, a ∣ n := by
  classical
  choose m t h using fun y : Mean X => period (Bad X y) (add_bad X y)
  let M := (∑ y, m y) + 1
  refine ⟨M,(univ.image t).erase 0,notMem_erase _ _,fun n hn => ?_⟩
  have pos : 0 < n := (Nat.succ_pos _).trans_le hn
  have large (y : Mean X) : m y ≤ n :=
    (single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
      (Nat.le_of_succ_le hn)
  rw [bad_iff]
  constructor
  · rintro ⟨y,hy⟩
    have hd := (h y n (large y)).mp hy
    have ne : t y ≠ 0 := by
      intro he
      rw [he,zero_dvd_iff] at hd
      omega
    exact ⟨t y,mem_erase.mpr ⟨ne,mem_image_of_mem _ (mem_univ _)⟩,hd⟩
  · rintro ⟨a,ha,hd⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_erase.mp ha).2
    exact ⟨y,(h y n (large y)).mpr hd⟩

/-- The two notions of recurrence agree, even for composite indices. -/
theorem unit_iff : UnitConfig X ↔ ∀ M : ℕ, ∃ n ≥ M, Hollow n (reduce n X) := by
  refine ⟨fun hu M => ?_, unit_recurs⟩
  obtain ⟨B,hB⟩ := eventual_reduction hu
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max M B)
  exact ⟨p,by omega,hB p (by omega) pr⟩

/-- In a unit configuration no divisor in the list can be one. -/
theorem unit_law :
    UnitConfig X ↔ ∃ M : ℕ, ∃ D : Finset ℕ, (∀ a ∈ D, 2 ≤ a) ∧
      ∀ n ≥ M, (¬ Hollow n (reduce n X)) ↔ ∃ a ∈ D, a ∣ n := by
  constructor
  · intro hu
    obtain ⟨M,D,hn,hl⟩ := law X
    obtain ⟨n,ge,ok⟩ := (unit_iff X).mp hu M
    refine ⟨M,D,fun a ha => ?_,hl⟩
    have h0 : a ≠ 0 := fun e => hn (e ▸ ha)
    have h1 : a ≠ 1 := fun e => (hl n ge).mpr ⟨a,ha,by rw [e]; exact one_dvd _⟩ ok
    omega
  · rintro ⟨M,D,hd,hl⟩
    apply unit_recurs
    intro B
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max B (max M (D.sum id + 1)))
    refine ⟨p,by omega,?_⟩
    by_contra he
    obtain ⟨a,ha,da⟩ := (hl p (by omega)).mp he
    have le : a ≤ D.sum id := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) ha
    have := hd a ha
    rcases (Nat.dvd_prime pr).mp da with h|h <;> omega

def Rough (B n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → B ≤ q

theorem unit_rough (hu : UnitConfig X) :
    ∃ B : ℕ, ∀ n : ℕ, 1 < n → Rough B n → Hollow n (reduce n X) := by
  obtain ⟨M,D,hd,hl⟩ := (unit_law X).mp hu
  refine ⟨max M (D.sum id + 1),fun n hn h => ?_⟩
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have low := h p pr hp
  have le := Nat.le_of_dvd (show 0 < n by omega) hp
  by_contra he
  obtain ⟨a,ha,da⟩ := (hl n (by omega)).mp he
  have u := hd a ha
  obtain ⟨q,qr,hq⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have := h q qr (hq.trans da)
  have qa := Nat.le_of_dvd (show 0 < a by omega) hq
  have la : a ≤ D.sum id := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) ha
  omega

assert_kernel_only law
assert_kernel_only unit_iff
assert_kernel_only unit_law
assert_kernel_only unit_rough
#print axioms Zakharov.Link.unit_law
end Zakharov.Link
