import TetraStereo.Combinatorics.LeapPoseWindow

/-! # Arc grid with uniform spacing in the half-angle parameter -/
namespace TetraStereo.Combinatorics.Universal.LeapPose
noncomputable section

def param {K : Type} [Field K] {n : ℕ} (M : K) (i : Fin n) : K := -(i.val:K) * D n M
def gx {K : Type} [Field K] (M p : K) := (M*(1-p^2)-2*p)/(1+p^2)
def gy {K : Type} [Field K] (M p : K) := (1-p^2+2*M*p)/(1+p^2)
def arc (M : ℝ) := Set.Icc (-(1/M)) 0
def proj (M p x y : ℝ) := gx M p*x + gy M p*y

variable {n : ℕ} {M : ℝ}

theorem param_mem (hn : 3 ≤ n) (hm : 4 ≤ M) (i : Fin n) : param M i ∈ arc M := by
  obtain ⟨hd,_,_,h⟩ := spacing hn hm
  have b : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have c : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  unfold param
  exact ⟨by nlinarith,by nlinarith⟩

theorem nearest (hn : 3 ≤ n) (hm : 4 ≤ M) {p : ℝ} (hp : p ∈ arc M) :
    ∃ i : Fin n, |param M i - p| ≤ D n M/2 := by
  obtain ⟨hd,_,_,h⟩ := spacing hn hm
  obtain ⟨h₁,h₂⟩ := hp
  let t := -p/D n M + 1/2
  have e : t*D n M = -p + D n M/2 := by
    unfold t
    rw [add_mul,div_mul_cancel₀ _ hd.ne']
    ring
  have nt : 0 ≤ t := by
    have := div_nonneg (neg_nonneg.mpr h₂) hd.le
    unfold t
    linarith
  have lt : t < n := (mul_lt_mul_iff_left₀ hd).mp (by linarith)
  let i : Fin n := ⟨⌊t⌋₊,(Nat.floor_lt nt).mpr lt⟩
  have a : (i.val:ℝ)*D n M ≤ t*D n M := mul_le_mul_of_nonneg_right (Nat.floor_le nt) hd.le
  have b : t*D n M < ((i.val:ℝ)+1)*D n M :=
    mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hd
  exact ⟨i,by unfold param; rw [abs_le]; constructor <;> linarith⟩

theorem separated (hn : 3 ≤ n) (hm : 4 ≤ M) {i j : Fin n} (ne : i ≠ j) :
    D n M ≤ |param M i - param M j| := by
  have h := (spacing hn hm).1
  have key {a b : Fin n} (e : a < b) : D n M ≤ param M a - param M b := by
    have t : (a.val:ℝ)+1 ≤ (b.val:ℝ) := by exact_mod_cast e
    unfold param
    nlinarith
  rcases lt_or_gt_of_ne ne with e|e
  · exact (key e).trans (le_abs_self _)
  rw [abs_sub_comm]
  exact (key e).trans (le_abs_self _)

theorem circle (M p : ℝ) : gx M p ^ 2 + gy M p ^ 2 = S M := by
  have h : 0 < 1+p^2 := by positivity
  unfold gx gy S
  field_simp
  ring

theorem gx_min (hm : 4 ≤ M) {p : ℝ} (hp : p ∈ arc M) : M ≤ gx M p := by
  obtain ⟨a,b⟩ := hp
  have c : 0 < M := by linarith
  have d : -1 ≤ M*p := by
    have f := mul_le_mul_of_nonneg_left a c.le
    rw [mul_neg,mul_one_div,div_self c.ne'] at f
    exact f
  unfold gx
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ M*p+1) b]

theorem dot_identity (M p q : ℝ) :
    (S M-proj M q (gx M p) (gy M p))*((1+p^2)*(1+q^2)) = 2*S M*(q-p)^2 := by
  have a : 0 < 1+p^2 := by positivity
  have b : 0 < 1+q^2 := by positivity
  unfold proj gx gy S
  field_simp
  ring

assert_kernel_only nearest
assert_kernel_only separated
assert_kernel_only circle
assert_kernel_only gx_min
assert_kernel_only dot_identity
end
end TetraStereo.Combinatorics.Universal.LeapPose
