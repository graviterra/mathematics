import TetraStereo.Combinatorics.UniversalRecoverQuestion
import TetraStereo.Combinatorics.UniversalRecoverDefectBridge

/-!
# Generating questions by collisions of two walks

Every ordered unlike pair launches the same process. One walker keeps
its velocity, the other adds twice the initial displacement at each step.
A gate fires when the two walkers coincide on every launch. The update
takes neither a site of origin, a list of primes, nor a target predicate.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Defect Function

variable {n : ℕ} [NeZero n] {w : ZMod n → Bool} {p : ℕ}

/-- Maximal sets of return times among nonconstant colorings. -/
def MaximalReturn (w : ZMod n → Bool) : Prop :=
  Mixed w ∧ ∀ v : ZMod n → Bool, Mixed v →
    (∀ t, Echo w t → Echo v t) → ∀ t, Echo v t → Echo w t

theorem maximal_iff (h : Mixed w) (hp : 2 ≤ p) (hn : p ∣ n)
    (s : ∀ t, Echo w t ↔ p ∣ t) : MaximalReturn w ↔ p.Prime := by
  constructor
  · intro m
    obtain ⟨r,pr,d⟩ := Nat.exists_prime_and_dvd (show p ≠ 1 by omega)
    have rn := d.trans hn
    have u := primitive_pulse pr.two_le
    have k := echo_primitive rn u
    have v := m.2 _ (on_ring rn u.1).2 (fun t ht => (k t).mpr (d.trans ((s t).mp ht)))
    have pd := (s r).mp (v r ((k r).mpr dvd_rfl))
    rwa [Nat.dvd_antisymm pd d]
  · intro pr
    refine ⟨h, ?_⟩
    intro v hv cover t ht
    obtain ⟨r,⟨hr,_,_,a⟩,_⟩ := echo_period hv
    have d := (a p).mp (cover p ((s p).mpr dvd_rfl))
    have eq := (pr.eq_one_or_self_of_dvd _ d).resolve_left (by omega)
    exact (s t).mpr (eq ▸ (a t).mp ht)

theorem emergent_primes (w : ZMod n → Bool) :
    MaximalReturn w ↔ Mixed w ∧ ∃ p ∈ n.primeFactors, ∀ t, Echo w t ↔ p ∣ t := by
  constructor
  · intro m
    obtain ⟨p,⟨a,d,_,s⟩,_⟩ := echo_period m.1
    exact ⟨m.1,p,Nat.mem_primeFactors.mpr
      ⟨(maximal_iff m.1 a d s).mp m,d,NeZero.ne n⟩,s⟩
  · rintro ⟨h,p,k,s⟩
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp k
    exact (maximal_iff h pr.two_le d s).mpr pr

theorem every_prime (hp : p ∈ n.primeFactors) :
    ∃ w : ZMod n → Bool, MaximalReturn w ∧ ∀ t, Echo w t ↔ p ∣ t := by
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  have u := primitive_pulse pr.two_le
  have a := echo_primitive d u
  exact ⟨_,(emergent_primes _).mpr ⟨(on_ring d u.1).2,p,hp,a⟩,a⟩

structure Walk (n : ℕ) where
  slow : ZMod n
  fast : ZMod n
  step : ZMod n
  velocity : ZMod n

def launch (a b : ZMod n) : Walk n := ⟨a,a,b-a,b-a⟩
def move (v : Walk n) : Walk n :=
  ⟨v.slow + v.step, v.fast + v.velocity, v.step, v.velocity + 2*v.step⟩

omit [NeZero n] in
theorem walk_formula (a b : ZMod n) (t : ℕ) :
    move^[t] (launch a b) =
      ⟨tick a b t, tick a b (t*t), b-a, (2*t+1 : ZMod n)*(b-a)⟩ := by
  induction t with
  | zero => simp [launch,tick]
  | succ t ih =>
    rw [iterate_succ_apply',ih]
    simp only [move,tick,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Walk.mk.injEq]
    refine ⟨by ring,by ring,trivial,by ring⟩

def Gate (w : ZMod n → Bool) (t : ℕ) :=
  ∀ a b, w a ≠ w b → (move^[t] (launch a b)).fast = (move^[t] (launch a b)).slow

omit [NeZero n] in
theorem meeting (a b : ZMod n) (t : ℕ) :
    (move^[t+1] (launch a b)).fast - (move^[t+1] (launch a b)).slow =
      ↑(t*(t+1)) * (b-a) := by
  rw [walk_formula]
  simp only [tick,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

/-- Even if launched only from unlike pairs, the gate clock is the same
for every mixed word on the ring. -/
theorem gate_iff (h : Mixed w) (t : ℕ) : Gate w (t+1) ↔ n ∣ t*(t+1) := by
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro g
    obtain ⟨p,⟨hp,_,_,s⟩,_⟩ := echo_period h
    have jump : ∃ a, w a ≠ w (a+1) := by
      by_contra! no
      have d := (s 1).mp ((echo_iff w 1).mpr (by simpa [Periodic] using fun a => (no a).symm))
      have := Nat.le_of_dvd (by decide : 0 < 1) d
      omega
    obtain ⟨a,d⟩ := jump
    have eq := meeting a (a+1) t
    rw [g a (a+1) d] at eq
    simpa using eq.symm
  · intro z a b _
    exact sub_eq_zero.mp (by rw [meeting,z,zero_mul])

assert_kernel_only maximal_iff
assert_kernel_only emergent_primes
assert_kernel_only every_prime
assert_kernel_only walk_formula
assert_kernel_only gate_iff
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
