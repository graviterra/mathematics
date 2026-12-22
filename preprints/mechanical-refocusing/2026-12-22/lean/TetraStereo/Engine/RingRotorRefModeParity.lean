import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeSign
import Mathlib.Algebra.Field.NegOnePow

/-!
# The observation fixes which sign belongs to which survey time

When a mode flips at one reference time, its half-period index there
is odd. Compare the two routes to a common integer multiple of that
time and any other survey time. This pins all signs once that first
one is known. Giving it the positive sign would make every competing
reading positive and lose a reference endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

variable {a k t : ℝ}

theorem Reads.unique (hc : Complete F) (hd : ⟪d,d⟫_ℝ = 1)
    (r : Reads F d h a) (s : Reads F d h b) : a = b := by
  obtain ⟨q,v,hq,_,m⟩ := hc d 0
  have e := (r q v m).symm.trans (s q v m)
  rw [hq,hd,mul_one,mul_one] at e
  exact e

theorem Reads.multiple (r : Reads F d h a) (ha : a = 1 ∨ a = -1) (n : ℤ) :
    Reads F d (n*h) (a^n) := by
  intro q v m
  rcases ha with rfl|rfl
  · have hm : Function.Periodic (fun s => ⟪d,q s⟫_ℝ) h := by
      intro s
      simpa only [add_zero,one_mul] using r _ _ (m.shift s)
    rw [one_zpow,one_mul]
    exact hm.int_mul_eq n
  · have hm : Function.Antiperiodic (fun s => ⟪d,q s⟫_ℝ) h := by
      intro s
      simpa only [add_zero,neg_one_mul] using r _ _ (m.shift s)
    simpa only [zero_add,Int.cast_negOnePow] using hm.add_int_mul_eq (x := 0) n

/-- If h has odd half-period index, its competing sign determines
the sign at every other lag, even if the gcd is never sampled. -/
theorem Reads.cross (hc : Complete F) (hd : ⟪d,d⟫_ℝ = 1)
    (r : Reads F d h a) (ha : a = 1 ∨ a = -1)
    (p : Reads F d t 1 ∨ Reads F d t (-1))
    (hk : 0 < k) (hs : Real.sin (k*h) = 0) (hu : Real.cos (k*h) = -1)
    {n : ℤ} (hn : n*Real.pi = k*t) : Reads F d t (a^n) := by
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hs
  have eq : (m:ℝ)*t = n*h := by
    apply mul_left_cancel₀ hk.ne'
    calc
      _ = m * (k*t) := by ring
      _ = n * (k*h) := by rw [← hn,← hm]; ring
      _ = _ := by ring
  have key := r.multiple ha n
  rw [← eq] at key
  have odd : (-1:ℝ)^m = -1 := by rw [← Real.cos_int_mul_pi,hm,hu]
  rcases p with plus|minus
  · have w := key.unique hc hd (plus.multiple (Or.inl rfl) m)
    rw [one_zpow] at w
    rwa [w]
  · have w := key.unique hc hd (minus.multiple (Or.inr rfl) m)
    rw [odd] at w
    rwa [w]

variable [FiniteDimensional ℝ X]

/-- The lags in the observation are unreported. Equality of the
underlying schedules still forces the precise lag-by-lag sign. -/
theorem Axis.lock (r : Axis F d k) (hc : Complete F)
    (hs : ∀ t ∈ L, Real.sin (k*t) = 0) (hg : Complete G) (hd : ContDiff ℝ 1 G)
    (he : observation F L = observation G L) :
    ∀ t ∈ L, Reads G d t (Real.cos (k*t)) := by
  have alt (t : ℝ) (ht : t ∈ L) : Real.cos (k*t) = 1 ∨ Real.cos (k*t) = -1 :=
    Real.sin_eq_zero_iff_cos_eq.mp (hs t ht)
  have p (t : ℝ) (ht : t ∈ L) : Reads F d t 1 ∨ Reads F d t (-1) := by
    have e := r.reads (hs t ht)
    rcases alt t ht with hp|hn
    · exact Or.inl (hp ▸ e)
    · exact Or.inr (hn ▸ e)
  have g (t : ℝ) (ht : t ∈ L) := signed he p hg hd ht
  by_cases flip : ∃ u ∈ L, Real.cos (k*u) = -1
  · obtain ⟨u,hu,hf⟩ := flip
    rcases g u hu with plus|minus
    · have same (t : ℝ) (ht : t ∈ L) : Reads G d t 1 := by
        obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp (hs t ht)
        simpa only [one_zpow] using plus.cross hg r.unit (Or.inl rfl) (g t ht) r.positive
          (hs u hu) hf hn
      have bad := (r.reads (hs u hu)).unique hc r.unit (Reads.transfer he.symm same hu)
      exact (show False by linarith).elim
    · intro t ht
      obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp (hs t ht)
      have hit := minus.cross hg r.unit (Or.inr rfl) (g t ht) r.positive (hs u hu) hf hn
      rwa [← hn,Real.cos_int_mul_pi]
  · have same (t : ℝ) (ht : t ∈ L) : Real.cos (k*t) = 1 :=
      (alt t ht).resolve_right fun h => flip ⟨t,ht,h⟩
    intro t ht
    rw [same t ht]
    exact Reads.transfer he (fun u hu => (same u hu) ▸ r.reads (hs u hu)) ht

assert_kernel_only Reads.unique
assert_kernel_only Reads.multiple
assert_kernel_only Reads.cross
assert_kernel_only Axis.lock

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
