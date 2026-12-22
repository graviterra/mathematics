import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportCone

/-! # A finite inverse estimate for triangular observations of raw moments -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

variable {R ε L K : ℝ} {ι Q : Type} [Fintype ι] [Fintype Q] {n : ℕ}

/-- A triangular response, in difference form. A acts on the newest raw
moments. B is a bounded left inverse. F bounds changes from lower orders. -/
structure Response (a b : ι → Atoms R) (n : ℕ) (L K ε : ℝ) (Q : Type) [Fintype Q] where
  A : ℕ → Q → ι → ℝ
  B : ℕ → ι → Q → ℝ
  F : ℕ → Q → ℝ
  obs : ∀ j < n, ∀ q, |(∑ i, A j q i * gap (a i) (b i) j) + F j q| ≤ ε
  lip : ∀ j < n, ∀ D : ℝ, 0 ≤ D → (∀ k < j, ∀ i, |gap (a i) (b i) k| ≤ D) →
    ∀ q, |F j q| ≤ K*D
  inv : ∀ j < n, ∀ u : ι → ℝ, ∀ i, ∑ q, B j i q * (∑ e, A j q e * u e) = u i
  bound : ∀ j < n, ∀ i, ∑ q, |B j i q| ≤ L

def gain (L K : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => gain L K j + L*(1 + K*gain L K j)

theorem gain_pos (hl : 0 ≤ L) (hk : 0 ≤ K) (j : ℕ) : 0 ≤ gain L K j := by
  induction j with
  | zero => simp [gain]
  | succ j ih => rw [gain]; positivity

variable {a b : ι → Atoms R}

theorem Response.raw (r : Response a b n L K ε Q)
    (hl : 0 ≤ L) (hk : 0 ≤ K) (he : 0 ≤ ε) :
    ∀ j < n, ∀ i, |gap (a i) (b i) j| ≤ gain L K n * ε := by
  suffices ∀ m ≤ n, ∀ j < m, ∀ i, |gap (a i) (b i) j| ≤ gain L K m * ε from this n le_rfl
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm j hj i
    have hn : m < n := hm
    have g := gain_pos hl hk m
    have lo := ih hn.le
    rw [gain,add_mul]
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with h|h
    · subst j
      apply le_add_of_nonneg_of_le (mul_nonneg g he)
      let z (q : Q) := ∑ e, r.A m q e * gap (a e) (b e) m
      have hz (q : Q) : |z q| ≤ ε + K*(gain L K m * ε) := by
        have l := r.lip m hn _ (mul_nonneg g he) lo q
        have t := abs_sub (z q + r.F m q) (r.F m q)
        rw [add_sub_cancel_right] at t
        exact t.trans (add_le_add (r.obs m hn q) l)
      have eq : ∑ q, r.B m i q * z q = gap (a i) (b i) m :=
        r.inv m hn (fun e => gap (a e) (b e) m) i
      rw [← eq,show L * (1+K*gain L K m) * ε = L * (ε + K*(gain L K m * ε)) by ring]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (r.bound m hn i) (by positivity :
        0 ≤ ε + K*(gain L K m * ε)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun q _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz q) (abs_nonneg _)
    · exact le_add_of_le_of_nonneg (lo _ h i) (by positivity)

theorem Atoms.moment_box (a : Atoms R) (j : ℕ) :
    |a.val (fun x => x^j)| ≤ a.mass * R^j := by
  unfold Atoms.mass Atoms.val
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [abs_mul,abs_pow,abs_of_pos (a.pos i hi),abs_of_nonneg (a.box i hi).1,mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (a.box i hi).1 (a.box i hi).2 _) (a.pos i hi).le

variable {m δ : ℝ}

theorem unit_gap (u v : Atoms R) (hu : 0 < u.mass) (hv : 0 < v.mass)
    (hm : 0 < m) (hl : m ≤ v.mass) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (j : ℕ) (h0 : |gap u v 0| ≤ δ) (hj : |gap u v j| ≤ δ) :
    |gap (u.unit hu) (v.unit hv) j| ≤ ((1+R^j)/m)*δ := by
  have eq : v.mass * gap (u.unit hu) (v.unit hv) j =
      gap u v j - gap u v 0 * (u.unit hu).val (fun x => x^j) := by
    simp only [gap,pow_zero,Atoms.unit_val]
    change v.mass * (_ - _) = _ - (v.mass - u.mass) * _
    field_simp
    ring
  have hb := (u.unit hu).moment_box j
  rw [Atoms.unit_mass,one_mul] at hb
  have ht := abs_sub (gap u v j) (gap u v 0 * (u.unit hu).val (fun x => x^j))
  rw [← eq,abs_mul,abs_of_pos hv,abs_mul] at ht
  have hz := ht.trans (add_le_add hj (mul_le_mul h0 hb (abs_nonneg _) hδ))
  apply le_of_mul_le_mul_left _ hm
  apply (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans
  apply hz.trans
  field_simp
  exact le_of_eq (by ring)

def factor (R m : ℝ) (d : ℕ) :=
  middle d * ∑ j ∈ Finset.range (d+1),
    ((d+1).choose (j+1) : ℝ) * R^(d-j) * ((1+R^(j+1))/m)

theorem normalize_transport (u v : Atoms R) (hu : 0 < u.mass) (hv : 0 < v.mass)
    (hm : 0 < m) (hl : m ≤ v.mass) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (d : ℕ) (cap : 2*u.s.card ≤ d+1 ∨ u.s.card+v.s.card ≤ d+2)
    (err : ∀ j ≤ d+1, |gap u v j| ≤ δ) :
    Wpow (u.unit hu) (v.unit hv) (d+1) ≤ factor R m d * δ := by
  have h := transport (u.unit hu) (v.unit hv) ((u.unit_mass hu).trans (v.unit_mass hv).symm)
    (by rw [u.unit_mass]; norm_num) d (cap.imp_right Or.inr)
  apply h.trans
  unfold factor error
  rw [mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ middle d from Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_assoc _ ((1+R^(j+1))/m) δ]
  exact mul_le_mul_of_nonneg_left
    (unit_gap u v hu hv hm hl hδ hR _ (err 0 (by omega)) (err _ (Finset.mem_range.mp hj)))
    (by positivity)

assert_kernel_only Response.raw
assert_kernel_only normalize_transport
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
