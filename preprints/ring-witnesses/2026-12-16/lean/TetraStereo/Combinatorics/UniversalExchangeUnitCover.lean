import TetraStereo.Combinatorics.UniversalExchangeUnitCriterion

/-!
# Exact witness count and obstruction size on the unit-pendant cycle

One placement for each distinct prime divisor covers every individually
available power. No placement can supply two different prime exponents.
In the opposite direction, a failed request set always has a failed
subset of at most that same size. The bound is attained by the powers
that remove one full prime part of the ring size at a time.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing

open Set Nat

def Covers (n : ℕ) (xs : List (XYZ (Site n) → ℝ)) :=
  (∀ x ∈ xs, x ∈ admissible n) ∧
    ∀ k ∈ possible (marking n) (admissible n) (step n),
      ∃ x ∈ xs, Moves (marking n) (admissible n) x (step n ^ k)

noncomputable def starts (n : ℕ) [NeZero n] : List (XYZ (Site n) → ℝ) :=
  n.primeFactors.toList.map fun p => pose p 1

theorem starts_length (n : ℕ) [NeZero n] : (starts n).length = n.primeFactors.card := by
  simp [starts]

variable {n : ℕ} [NeZero n] (hn : 3 ≤ n)
include hn

theorem starts_cover : Covers n (starts n) := by
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact pose_ok hn (prime_of_mem_primeFactors (Finset.mem_toList.mp hp)) _
  intro k hk
  obtain ⟨p,pr,b,a⟩ :=
    (fixed_backbone hn {k}).mp ((singleton_iff n (admissible n) k).mpr hk)
  have m : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨pr,b,NeZero.ne n⟩
  exact ⟨_,List.mem_map.mpr ⟨p,Finset.mem_toList.mpr m,rfl⟩,a k rfl⟩

/-- Distinct prime exponents require different starting geometries. -/
theorem prime_unique {x : XYZ (Site n) → ℝ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : Moves (marking n) (admissible n) x (step n ^ p))
    (b : Moves (marking n) (admissible n) x (step n ^ q)) : p = q := by
  have e : realizes n (admissible n) {p,q} := by
    refine ⟨x,a.2.source_mem,?_⟩
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro k (rfl|rfl)
    · exact a
    exact b
  rw [exact_criterion hn,Prime.not_coprime_iff_dvd] at e
  obtain ⟨r,pr,_,h⟩ := e
  have divides := dvd_setGcd_iff.mp h
  exact ((prime_dvd_prime_iff_eq pr hp).mp (divides p (by simp))).symm.trans
    ((prime_dvd_prime_iff_eq pr hq).mp (divides q (by simp)))

theorem cover_lower {xs : List (XYZ (Site n) → ℝ)} (c : Covers n xs) :
    n.primeFactors.card ≤ xs.length := by
  classical
  have hit (p : ↥n.primeFactors) : ∃ x : ↥xs.toFinset,
      Moves (marking n) (admissible n) x.val (step n ^ p.val) := by
    obtain ⟨pr,dv,_⟩ := mem_primeFactors.mp p.property
    obtain ⟨x,h,e⟩ := c.2 p.val ⟨_,multiple hn pr dv dvd_rfl⟩
    exact ⟨⟨x,List.mem_toFinset.mpr h⟩,e⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro p q e
    have h := hf p
    rw [e] at h
    exact Subtype.ext (prime_unique hn (prime_of_mem_primeFactors p.property)
      (prime_of_mem_primeFactors q.property) h (hf q))
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at b
  exact b.trans (List.toFinset_card_le _)

theorem minimum_cover :
    IsLeast {r : ℕ | ∃ xs, Covers n xs ∧ xs.length = r} n.primeFactors.card := by
  refine ⟨⟨starts n,starts_cover hn,starts_length n⟩,?_⟩
  rintro _ ⟨xs,c,rfl⟩
  exact cover_lower hn c

/-- For each prime divisor choose one request excluding that start.
Duplicate requests only reduce the size of the resulting certificate. -/
theorem finite_obstruction {K : Set ℕ} (bad : ¬ realizes n (admissible n) K) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ K ∧ S.card ≤ n.primeFactors.card ∧
      ¬ realizes n (admissible n) S := by
  have exclude (p : ↥n.primeFactors) : ∃ k ∈ K,
      ¬ Moves (marking n) (admissible n) (pose p.val 1) (step n ^ k) := by
    by_contra! h
    exact bad ⟨_,pose_ok hn (prime_of_mem_primeFactors p.property) _,h⟩
  choose f sub fail using exclude
  refine ⟨Finset.univ.image f,?_,Finset.card_image_le.trans (by simp),?_⟩
  · intro k hk
    change k ∈ Finset.univ.image f at hk
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
    exact sub p
  intro ok
  obtain ⟨p,pr,dv,h⟩ := (fixed_backbone hn _).mp ok
  let i : ↥n.primeFactors := ⟨p,mem_primeFactors.mpr ⟨pr,dv,NeZero.ne n⟩⟩
  exact fail i (h (f i) (by rw [Finset.mem_coe]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

def obstructions (n : ℕ) := n.primeFactors.image (fun p => ordCompl[p] n)

omit [NeZero n] hn in
private theorem divides_other {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (ne : p ≠ q) : p ∣ ordCompl[q] n := by
  obtain ⟨pr,dv,_⟩ := mem_primeFactors.mp hp
  apply dvd_ordCompl_of_dvd_not_dvd dv
  exact mt (prime_dvd_prime_iff_eq (prime_of_mem_primeFactors hq) pr).mp (Ne.symm ne)

omit hn in
theorem obstruction_size : (obstructions n).card = n.primeFactors.card := by
  apply Finset.card_image_iff.mpr
  intro p hp q hq e
  by_contra ne
  have a := divides_other hp hq ne
  change ordCompl[p] n = ordCompl[q] n at e
  rw [← e] at a
  exact not_dvd_ordCompl (prime_of_mem_primeFactors hp) (NeZero.ne n) a

theorem obstruction_sharp {S : Finset ℕ} (sub : S ⊆ obstructions n) :
    realizes n (admissible n) S ↔ S ≠ obstructions n := by
  constructor
  · rintro ⟨x,hx,a⟩ rfl
    exact (unit_sharp hn (Finset.Subset.refl n.primeFactors)).mp
      ⟨x,hx,fun p hp => a _ (by rw [Finset.mem_coe,obstructions]; exact Finset.mem_image.mpr ⟨p,hp,rfl⟩)⟩ rfl
  intro ne
  obtain ⟨k,hk,b⟩ := Finset.exists_of_ssubset (show S ⊂ obstructions n from
    ⟨sub,fun w => ne (Finset.Subset.antisymm sub w)⟩)
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨pr,dv,_⟩ := mem_primeFactors.mp hp
  refine ⟨_,pose_ok hn pr 1,fun j hj => multiple hn pr dv ?_⟩
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (sub hj)
  exact divides_other hp hq (fun e => b (e.symm ▸ hj))

assert_kernel_only starts_length
assert_kernel_only starts_cover
assert_kernel_only prime_unique
assert_kernel_only cover_lower
assert_kernel_only minimum_cover
assert_kernel_only finite_obstruction
assert_kernel_only obstruction_size
assert_kernel_only obstruction_sharp

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing
