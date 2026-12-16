import TetraStereo.Combinatorics.LeapGateStability

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! The permitted output wires are rational affine combinations of X and S.
Structural rows also use H. A wire has a rational reference value and a
global Lipschitz bound on all signed unit fields. -/

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Field (k : ℕ) := Fin k → V
abbrev Table (k : ℕ) := Fin k → Reading
abbrev Wire (k : ℕ) := Table k → ℝ

variable {n k : ℕ}

def Box (x : Vec n) := ∀ i, |x i| ≤ 1
def Valid (p : Field k) := ∀ i, Signed (p i)
def obs (p : Field k) : Table k := fun i => Chain.observed i (p i)
def refField (k : ℕ) : Field k := fun _ => chart 0

@[simp] theorem obs_apply (p : Field k) (i : Fin k) : obs p i = measured (p i) :=
  Chain.observed_eq i _

theorem ref_valid (k : ℕ) : Valid (refField k) :=
  fun _ => chart_signed (by norm_num)

inductive Aff (k : ℕ) : Wire k → Prop
  | x (i : Fin k) : Aff k (fun z => X (z i))
  | s (i : Fin k) : Aff k (fun z => S (z i))
  | const (q : ℚ) : Aff k (fun _ => q)
  | add {f g : Wire k} : Aff k f → Aff k g → Aff k (fun z => f z + g z)
  | scale (q : ℚ) {f : Wire k} : Aff k f → Aff k (fun z => q * f z)

variable {f g : Wire k}

theorem Aff.sub (hf : Aff k f) (hg : Aff k g) : Aff k (fun z => f z - g z) := by
  simpa only [Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg] using
    hf.add (hg.scale (-1))

def drop {α : Type} (v : Fin (k+2) → α) : Fin k → α := fun i => v i.succ.succ

theorem Aff.drop (hf : Aff k f) :
    Aff (k+2) (fun z => f (LeapGate.drop z)) := by
  induction hf with
  | x i => exact .x i.succ.succ
  | s i => exact .s i.succ.succ
  | const q => exact .const q
  | add _ _ ih jh => exact ih.add jh
  | scale q _ ih => exact ih.scale q

@[simp] theorem obs_drop (p : Field (k+2)) : obs (drop p) = drop (obs p) := by
  funext i
  simp only [drop,obs_apply]

theorem Aff.rational (hf : Aff k f) : ∃ q : ℚ, f (obs (refField k)) = q := by
  induction hf with
  | x i => exact ⟨0,by simp only [obs_apply,refField,chart_X,Rat.cast_zero]⟩
  | s i => exact ⟨0,by simp only [obs_apply,refField,chart_S,Rat.cast_zero]; norm_num⟩
  | const q => exact ⟨q,rfl⟩
  | add _ _ ih jh =>
    obtain ⟨a,r⟩ := ih
    obtain ⟨b,s⟩ := jh
    exact ⟨a+b,by simp only [r,s,Rat.cast_add]⟩
  | scale q _ ih =>
    obtain ⟨a,r⟩ := ih
    exact ⟨q*a,by simp only [r,Rat.cast_mul]⟩

theorem S_lipschitz {p q : V} (hp : Signed p) (hq : Signed q) :
    |S (measured p) - S (measured q)| ≤ 10*‖p-q‖ := by
  have h : |a p - a q| ≤ 2*‖p-q‖ := by
    have hh := frame_sub p q
    exact abs_le.mpr (by constructor <;>
      nlinarith [sq_nonneg (p 0-q 0),sq_nonneg (b p-b q),norm_nonneg (p-q)])
  have k : |a p + a q| ≤ 5 := (abs_add_le _ _).trans (by linarith [hp.a_bound,hq.a_bound])
  rw [S_measured,S_measured,sq_sub_sq,abs_mul]
  exact (mul_le_mul k h (abs_nonneg _) (by norm_num)).trans (by linarith)

def Lip (f : Wire k) (C : ℝ) := 0 ≤ C ∧ ∀ (p q : Field k), Valid p → Valid q →
    ∀ d : ℝ, 0 ≤ d → (∀ i, ‖p i - q i‖ ≤ d) → |f (obs p) - f (obs q)| ≤ C*d

theorem Aff.lip (hf : Aff k f) : ∃ C, Lip f C := by
  induction hf with
  | x i =>
    refine ⟨10,by norm_num,fun p q hp hq d _ h => ?_⟩
    simp only [obs_apply]
    exact (X_lipschitz (hp i) (hq i)).trans (by linarith [h i])
  | s i =>
    refine ⟨10,by norm_num,fun p q hp hq d _ h => ?_⟩
    simp only [obs_apply]
    exact (S_lipschitz (hp i) (hq i)).trans (by linarith [h i])
  | const q => exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ => by simp⟩
  | @add f g _ _ ih jh =>
    obtain ⟨A,ha,hf⟩ := ih
    obtain ⟨B,hb,hg⟩ := jh
    refine ⟨A+B,add_nonneg ha hb,fun p q hp hq d hd h => ?_⟩
    rw [add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf p q hp hq d hd h) (hg p q hp hq d hd h))
  | scale q _ ih =>
    obtain ⟨A,ha,hf⟩ := ih
    refine ⟨|(q:ℝ)| * A,mul_nonneg (abs_nonneg _) ha,fun p p' hp hp' d hd h => ?_⟩
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf p p' hp hp' d hd h) (abs_nonneg _)

theorem lips {v : Fin n → Wire k} (h : ∀ i, Aff k (v i)) :
    ∃ C, 0 ≤ C ∧ ∀ i, Lip (v i) C := by
  choose C hc using fun i => (h i).lip
  have h₀ := Finset.sum_nonneg (s := Finset.univ) (f := C) (fun i _ => (hc i).1)
  refine ⟨∑ i, C i,h₀,fun i => ⟨h₀,fun p q hp hq d hd g => ?_⟩⟩
  exact ((hc i).2 p q hp hq d hd g).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => (hc j).1) (Finset.mem_univ i)) hd)

theorem Aff.bound (hf : Aff k f) : ∃ B : ℝ, ∀ p : Field k, Valid p → |f (obs p)| ≤ B := by
  obtain ⟨C,_,hc⟩ := hf.lip
  refine ⟨C*2 + |f (obs (refField k))|,fun p hp => ?_⟩
  have hh := hc p (refField k) hp (ref_valid k) 2 (by norm_num) (fun i => by
    have h := norm_sub_le (p i) (refField k i)
    rw [(hp i).1,(ref_valid k i).1] at h
    linarith)
  linarith [abs_sub_abs_le_abs_sub (f (obs p)) (f (obs (refField k)))]

theorem Aff.continuous (hf : Aff k f) : Continuous (fun p : Field k => f (obs p)) := by
  induction hf with
  | x i =>
    simp only [obs_apply,X_measured,a]
    fun_prop
  | s i =>
    simp only [obs_apply,S_measured,a]
    fun_prop
  | const q => exact continuous_const
  | add _ _ ih jh => exact ih.add jh
  | scale q _ ih => exact continuous_const.mul ih

assert_kernel_only Aff.rational
assert_kernel_only Aff.lip
assert_kernel_only Aff.bound
assert_kernel_only Aff.continuous

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
