import TetraStereo.Combinatorics.UniversalExchangeUnitCover

/-!
# Compressing cyclic requests before a placement domain is chosen

For a positive period n, the greatest common divisor of n with the requested
exponents determines the accepting placements in every model. One request
per prime dividing n suffices, even for infinite request sets. The converse
already holds in a single domain, the unit-pendant model.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
open Nat UniversalStereo Set HexagonStrip HexagonCage

variable {n d : ℕ} {K L : Set ℕ}

/-- Retain one request that fails the lowest failed power at each
relevant prime. Primes whose whole part divides every request need no test. -/
theorem gcd_core (hn : n ≠ 0) (K : Set ℕ) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ K ∧ S.card ≤ n.primeFactors.card ∧
      n.gcd (setGcd K) = n.gcd (setGcd S) := by
  classical
  let P := n.primeFactors.filter (fun p => ∃ e : ℕ, p ^ e ∣ n ∧ ¬ p ^ e ∣ setGcd K)
  have pick (p : ↥P) : ∃ k ∈ K,
      ∀ e : ℕ, p.val ^ e ∣ n → p.val ^ e ∣ k → p.val ^ e ∣ setGcd K := by
    have h : ∃ e : ℕ, p.val ^ e ∣ n ∧ ¬ p.val ^ e ∣ setGcd K :=
      (Finset.mem_filter.mp p.property).2
    have bad := (Nat.find_spec h).2
    rw [dvd_setGcd_iff] at bad
    push_neg at bad
    obtain ⟨k,hk,reject⟩ := bad
    refine ⟨k,hk,fun e a b => ?_⟩
    by_contra ne
    exact reject ((pow_dvd_pow p.val (Nat.find_min' h ⟨a,ne⟩)).trans b)
  choose f hf detect using pick
  let S := Finset.univ.image f
  have sub : (S : Set ℕ) ⊆ K := by
    intro k hk
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
    exact hf p
  have size : S.card ≤ P.card := Finset.card_image_le.trans (by simp)
  refine ⟨S,sub,size.trans (Finset.card_le_card (Finset.filter_subset _ _)),
    Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_) (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)⟩
  · exact dvd_setGcd_iff.mpr (fun _ h =>
      (Nat.gcd_dvd_right _ _).trans (setGcd_dvd_of_mem (sub h)))
  apply (dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp h
  by_contra ne
  have a := h.trans (Nat.gcd_dvd_left n (setGcd S))
  have pos : e ≠ 0 := by rintro rfl; simp at ne
  have mem : p ∈ P := Finset.mem_filter.mpr
    ⟨mem_primeFactors.mpr ⟨hp,(dvd_pow_self p pos).trans a,hn⟩,e,a,ne⟩
  let i : ↥P := ⟨p,mem⟩
  have b : f i ∈ (S : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
  exact ne (detect i e a ((h.trans (Nat.gcd_dvd_right _ _)).trans (setGcd_dvd_of_mem b)))

/-- Every power of one operation is tested from the very same start. -/
def Accepts {I : Type} (m : Marking I) (D : Set (XYZ I → ℝ)) (g : Op I)
    (x : XYZ I → ℝ) (K : Set ℕ) :=
  ∀ k ∈ K, Moves m D x (g ^ k)

/-- The start is fixed. No arithmetic hypothesis on the set of possible
moves across different starts enters the proof. -/
theorem accepts_iff {I : Type} {m : Marking I} {D : Set (XYZ I → ℝ)} {g : Op I}
    {x : XYZ I → ℝ} (period : Period (fun k : ℕ => Moves m D x (g ^ k)) d)
    (dn : d ∣ n) (K : Set ℕ) :
    Accepts m D g x K ↔ d ∣ n.gcd (setGcd K) := by
  constructor
  · exact fun h => Nat.dvd_gcd dn (dvd_setGcd_iff.mpr (fun k hk => (period k).mp (h k hk)))
  exact fun h k hk => (period k).mpr ((h.trans (Nat.gcd_dvd_right _ _)).trans (setGcd_dvd_of_mem hk))

def Entails (n : ℕ) (K L : Set ℕ) :=
  ∀ (I : Type) (m : Marking I) (D : Set (XYZ I → ℝ)) (g : Op I), g ^ n = 1 →
    ∀ x ∈ D, Accepts m D g x K → Accepts m D g x L

theorem entails_of_dvd (h : n.gcd (setGcd K) ∣ n.gcd (setGcd L)) : Entails n K L := by
  intro I m D g e x hx
  obtain ⟨d,a,_⟩ := motion_period m hx g
  have dn : d ∣ n := (a n).mp (by dsimp only; rw [e]; exact Moves.one _ hx)
  rw [accepts_iff a dn, accepts_iff a dn]
  exact fun b => b.trans h

/-- The subset can be selected before the sites, graph marking, placement
domain, operation and starting placement are known. -/
theorem compression (hn : n ≠ 0) (K : Set ℕ) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ K ∧ S.card ≤ n.primeFactors.card ∧
      ∀ (I : Type) (m : Marking I) (D : Set (XYZ I → ℝ)) (g : Op I), g ^ n = 1 →
        ∀ x ∈ D, Accepts m D g x K ↔ Accepts m D g x S := by
  obtain ⟨S,sub,size,e⟩ := gcd_core hn K
  exact ⟨S,sub,size,fun I m D g ord x hx =>
    ⟨entails_of_dvd (dvd_of_eq e) I m D g ord x hx,
      entails_of_dvd (dvd_of_eq e.symm) I m D g ord x hx⟩⟩

section Ring

variable [NeZero n] (hn : 3 ≤ n)
include hn

private theorem oriented (d : ℕ) (u : Circle) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i : ZMod n,
      (orientation i).eval (pose d u) = if d ∣ i.val then c else -c := by
  obtain ⟨c,hc,f⟩ := vol_pose hn
  refine ⟨c,hc,fun i => ?_⟩
  have e : (orientation i).eval (pose d u) = c * height d (i,true) := by
    rw [orientation,eval_anchoredVolume]
    exact f d u i
  by_cases h : d ∣ i.val <;> simp [e,height,h]

theorem divisor_pose (hd : d ≠ 1) (u : Circle) : pose d u ∈ admissible n := by
  obtain ⟨c,hc,a⟩ := oriented hn d u
  have z : (orientation (0 : ZMod n)).eval (pose d u) = c := by simp [a]
  have small : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have b : (orientation (1 : ZMod n)).eval (pose d u) = -c := by simp [a,small,hd]
  refine (admitted _).mpr ⟨distinct _ _,metric_pose _ _,fun i => ?_,?_⟩
  · rw [a]; split <;> simp [hc]
  rcases lt_or_gt_of_ne hc with l | l
  · exact ⟨⟨1,by linarith only [l,b]⟩,⟨0,by linarith only [l,z]⟩⟩
  exact ⟨⟨0,by linarith only [l,z]⟩,⟨1,by linarith only [l,b]⟩⟩

/-- All nontrivial divisors occur as exact periods using identical backbone
coordinates, pendant lengths and bond angles in the same placement domain. -/
theorem divisor_period (hd : d ≠ 1) (dn : d ∣ n) :
    Period (fun k : ℕ => Moves (marking n) (admissible n) (pose d 1) (step n ^ k)) d := by
  intro k
  constructor
  · intro h
    dsimp only at h
    rw [step_pow] at h
    obtain ⟨c,hc,a⟩ := oriented hn d 1
    have z : (orientation (k : ZMod n)).eval (act (shift (k : ZMod n)) (pose d 1)) = c := by
      simp [at_shift,a]
    by_contra ne
    have v : ¬ d ∣ (k : ZMod n).val := by
      rwa [residue dn,map_natCast,ZMod.natCast_eq_zero_iff]
    have b : (orientation (k : ZMod n)).eval (pose d 1) = -c := by rw [a,if_neg v]
    rcases lt_or_gt_of_ne hc with l | l
    · have w := positive h.2 (k : ZMod n) (by linarith only [b,l])
      linarith only [l,w,z]
    have w := positive h.2.symm (k : ZMod n) (by linarith only [z,l])
    linarith only [l,w,b]
  intro hk
  refine ⟨by rw [step_pow]; exact shift_allowed _,?_⟩
  rw [rotate_eq dn hk]
  suffices ∀ v : Circle, JoinedIn (admissible n) (pose d 1) (pose d v) from this _
  intro v
  have l : JoinedIn univ (0:ℝ) (Complex.arg v) :=
    joinedIn_univ.mpr (PathConnectedSpace.joined _ _)
  have e := l.map Circle.exp.continuous
  rw [Circle.exp_zero,Circle.exp_arg] at e
  apply (e.map (pose_cont n d)).mono
  rintro _ ⟨z,_,rfl⟩
  exact divisor_pose hn hd z

/-- Compare the entire sets of accepting poses on just one fixed ring. -/
def Starts (n : ℕ) (K : Set ℕ) :=
  {x | x ∈ admissible n ∧ Accepts (marking n) (admissible n) (step n) x K}

theorem starts_subset :
    Starts n K ⊆ Starts n L ↔ n.gcd (setGcd K) ∣ n.gcd (setGcd L) := by
  constructor
  · intro h
    let d := n.gcd (setGcd K)
    by_cases e : d = 1
    · exact (dvd_of_eq e).trans (one_dvd _)
    have dn : d ∣ n := Nat.gcd_dvd_left _ _
    have a := accepts_iff (divisor_period hn e dn) dn
    exact (a L).mp (h (show pose d 1 ∈ Starts n K from
      ⟨divisor_pose hn e _,(a K).mpr dvd_rfl⟩)).2
  intro h x hx
  exact ⟨hx.1,entails_of_dvd h _ _ _ _ (full_turn n) _ hx.1 hx.2⟩

theorem starts_eq :
    Starts n K = Starts n L ↔ n.gcd (setGcd K) = n.gcd (setGcd L) := by
  rw [Set.Subset.antisymm_iff, starts_subset hn, starts_subset hn]
  exact ⟨fun h => Nat.dvd_antisymm h.1 h.2,fun e => ⟨dvd_of_eq e,dvd_of_eq e.symm⟩⟩

/-- This ring detects exactly the implications that hold for every action
annihilated by n, even on unrelated markings and placement domains. -/
theorem ring_universal : Entails n K L ↔ Starts n K ⊆ Starts n L := by
  constructor
  · exact fun h _ hx => ⟨hx.1,h _ _ _ _ (full_turn n) _ hx.1 hx.2⟩
  exact fun h => entails_of_dvd ((starts_subset hn).mp h)

/-- The universal compression bound is already sharp on this fixed ring. -/
theorem least_compression :
    IsLeast {b : ℕ | ∀ K : Set ℕ, ∃ S : Finset ℕ,
      (S : Set ℕ) ⊆ K ∧ S.card ≤ b ∧ Starts n K = Starts n S} n.primeFactors.card := by
  constructor
  · intro K
    obtain ⟨S,sub,size,e⟩ := gcd_core (NeZero.ne n) K
    exact ⟨S,sub,size,(starts_eq hn).mpr e⟩
  intro b a
  obtain ⟨S,sub,size,e⟩ := a (obstructions n)
  have eq : S = obstructions n := by
    by_contra ne
    obtain ⟨x,hx,h⟩ := (obstruction_sharp hn sub).mpr ne
    have mem : x ∈ Starts n (obstructions n) := e.symm ▸ (show x ∈ Starts n S from ⟨hx,h⟩)
    exact (obstruction_sharp hn (Finset.Subset.refl (obstructions n))).mp
      ⟨_,mem.1,mem.2⟩ rfl
  rwa [eq, obstruction_size] at size

end Ring

assert_kernel_only gcd_core
assert_kernel_only accepts_iff
assert_kernel_only entails_of_dvd
assert_kernel_only compression
assert_kernel_only divisor_pose
assert_kernel_only divisor_period
assert_kernel_only starts_subset
assert_kernel_only starts_eq
assert_kernel_only ring_universal
assert_kernel_only least_compression
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
