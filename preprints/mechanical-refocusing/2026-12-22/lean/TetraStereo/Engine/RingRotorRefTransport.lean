import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportMoments

/-! # An adaptive transport theorem, including both parities of E6 -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

def cost (l : List Move) (n : ℕ) := tally l fun p => |p.b-p.a|^n

theorem Fits.bound {t : List ℝ} {σ : ℝ} {p : Move} (h : Fits t σ p) :
    |p.b-p.a|^(t.length+1) ≤ ((t.length+1:ℕ):ℝ) * middle t.length *
      (σ * ∫ x in p.a..p.b, poly t x) := by
  unfold Fits at h
  split at h <;> rename_i e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    exact floor_bound e h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge e)),
      intervalIntegral.integral_symm,mul_neg,← neg_mul]
    exact floor_bound (le_of_not_ge e) h

theorem sum_bound {t : List ℝ} {σ : ℝ} {l : List Move} (h : ∀ p ∈ l, Fits t σ p)
    (hw : ∀ p ∈ l, 0 < p.w) :
    cost l (t.length+1) ≤ ((t.length+1:ℕ):ℝ) * middle t.length * (σ * flux l (poly t)) := by
  induction l with
  | nil => simp [cost,tally,flux]
  | cons p l ih =>
    have e := mul_le_mul_of_nonneg_left (h p (by simp)).bound (hw p (by simp)).le
    have f := ih (fun q hq => h q (by simp [hq])) (fun q hq => hw q (by simp [hq]))
    simp only [cost,flux,tally_cons] at f ⊢
    linarith only [e,f]

variable {R : ℝ} {μ ν : Atoms R} {l : List Move}

theorem Match.bound (h : Match μ ν l) {σ : ℝ} (hσ : |σ| = 1) {t : List ℝ}
    (ht : ∀ c ∈ t, |c| ≤ R) (hf : ∀ p ∈ l, Fits t σ p)
    (hR : 0 ≤ R) (d : ℕ) (hd : t.length ≤ d) :
    cost l (d+1) ≤ middle d * error μ ν d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction m generalizing t with
  | zero =>
    rw [Nat.add_zero]
    have hm : 0 ≤ middle t.length := Nat.cast_nonneg _
    have e : σ * flux l (poly t) ≤ |flux l (poly t)| := by
      simpa only [abs_mul,hσ,one_mul] using le_abs_self (σ * flux l (poly t))
    apply (sum_bound hf (fun p hp => (h.legal _ hp).1)).trans
    apply (mul_le_mul_of_nonneg_left e (mul_nonneg (Nat.cast_nonneg _) hm)).trans
    rw [mul_comm _ (middle _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.moments t hR ht) hm
  | succ n ih =>
    have hf' : ∀ p ∈ l, Fits (0::t) σ p := fun p hp =>
      (hf p hp).prepend (μ.box _ (h.legal _ hp).2.1).1 (ν.box _ (h.legal _ hp).2.2).1
    have ht' : ∀ c ∈ (0::t : List ℝ), |c| ≤ R := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simpa using hR
      exact ht c hc
    simpa only [List.length_cons, show t.length+1+n = t.length+(n+1) by omega] using ih ht' hf' (Nat.le_add_right _ _)

def Wpow (μ ν : Atoms R) (n : ℕ) :=
  sInf {q : ℝ | ∃ l, Match μ ν l ∧ cost l n = q}

theorem Match.Wle (h : Match μ ν l) (n : ℕ) : Wpow μ ν n ≤ cost l n := by
  apply csInf_le _ (show cost l n ∈ {q : ℝ | ∃ z, Match μ ν z ∧ cost z n = q} from ⟨_,h,rfl⟩)
  refine ⟨0,?_⟩
  rintro q ⟨z,hz,rfl⟩
  unfold cost tally
  apply List.sum_nonneg
  intro v hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (hz.legal p hp).1.le (pow_nonneg (abs_nonneg _) _)

/-- One coupling controls every order at or above its own number of runs. -/
theorem adaptive (μ ν : Atoms R) (hm : μ.mass = ν.mass) (hp : 0 < μ.mass) :
    ∃ l k, Match μ ν l ∧ 0 < k ∧ k ≤ 2 * μ.s.card ∧ k ≤ 2 * ν.s.card ∧
      k + 1 ≤ μ.s.card + ν.s.card ∧
      ∀ d, k ≤ d+1 → cost l (d+1) ≤ middle d * error μ ν d := by
  have ne (a : Atoms R) (p : 0 < a.mass) : a.s.Nonempty := by
    by_contra he
    rw [Atoms.mass,a.zero (Finset.not_nonempty_iff_eq_empty.mp he)] at p
    exact lt_irrefl _ p
  have hs := ne μ hp
  have hu := ne ν (hm ▸ hp)
  obtain ⟨l,t,h,ht⟩ := greedy μ ν hm hs hu
  have e := ht.src
  have f := ht.dst
  refine ⟨l,t.length+1,h,by omega,by omega,by omega,?_,?_⟩
  · split at e <;> rename_i h' <;> simp [h'] at f <;> omega
  intro d hd
  have ha := μ.box _ (Finset.min'_mem _ hs)
  refine h.bound (σ := phase (μ.s.min' hs) (ν.s.min' hu) t) ?_ ?_ ht.fits
    (ha.1.trans ha.2) d (by omega)
  · unfold phase
    split <;> simp [abs_pow]
  · intro c hc
    obtain ⟨i,j⟩ := ht.box _ hc
    rwa [abs_of_nonneg (ha.1.trans ((le_max_left _ _).trans i))]

theorem transport (μ ν : Atoms R) (hm : μ.mass = ν.mass) (hp : 0 < μ.mass)
    (d : ℕ) (hd : 2 * μ.s.card ≤ d+1 ∨ 2 * ν.s.card ≤ d+1 ∨
      μ.s.card + ν.s.card ≤ d+2) :
    Wpow μ ν (d+1) ≤ middle d * error μ ν d := by
  obtain ⟨l,k,h,_,i,j,q,b⟩ := adaptive μ ν hm hp
  exact (h.Wle _).trans (b d (by omega))

theorem equal_lower (μ ν : Atoms R) (hm : μ.mass = ν.mass) (hp : 0 < μ.mass)
    (d : ℕ) (hd : 2 * μ.s.card ≤ d+1 ∨ 2 * ν.s.card ≤ d+1 ∨
      μ.s.card + ν.s.card ≤ d+2) (he : ∀ i < d+1, gap μ ν i = 0) :
    Wpow μ ν (d+1) ≤ middle d * |gap μ ν (d+1)| := by
  have h := transport μ ν hm hp d hd
  unfold error at h
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self _))] at h
  · simpa using h
  · intro i hi hi'
    have := Finset.mem_range.mp hi
    simp [he _ (show i+1 < d+1 by omega)]

assert_kernel_only adaptive
assert_kernel_only transport
assert_kernel_only equal_lower
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
