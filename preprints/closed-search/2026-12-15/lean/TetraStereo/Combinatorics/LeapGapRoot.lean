import TetraStereo.Combinatorics.LeapGapSign

/-! # Integer polynomials cannot change sign at small positive arguments

Coefficients are in ascending order and may contain arbitrary numbers
of zeros at either end. The bound uses their total absolute mass only.
-/
namespace TetraStereo.Combinatorics.Gap
noncomputable section
namespace Coeff

def mass : List ℤ → ℝ
  | [] => 0
  | k :: p => |(k:ℝ)| + mass p

def val (e : ℝ) : List ℤ → ℝ
  | [] => 0
  | k :: p => (k:ℝ) + e * val e p

theorem nonneg (p : List ℤ) : 0 ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (abs_nonneg _) ih

theorem val_bound {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (p : List ℤ) :
    |val e p| ≤ mass p := by
  induction p with
  | nil => simp [mass,val]
  | cons a p ih =>
    rw [mass,val]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg he]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) he').trans ih)

/-- After removing the constant coefficient, the tail has size < 1. -/
theorem tail_bound {k : ℤ} {p : List ℤ} {e : ℝ} (he : 0 < e) (h : e ≤ 1)
    (hsmall : e * mass (k::p) < 1) : |e * val e p| < 1 := by
  rw [abs_mul,abs_of_pos he]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((val_bound he.le h p).trans (le_add_of_nonneg_left (abs_nonneg (k:ℝ)))) he.le) hsmall

/-- One sign on the entire punctured interval, even if the polynomial
vanishes identically or has arbitrarily high multiplicity at zero. -/
theorem same (p : List ℤ) {e f : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (hf : 0 < f) (hf' : f ≤ 1) (h : e * mass p < 1) (k : f * mass p < 1) :
    Same (val e p) (val f p) := by
  induction p with
  | nil => exact Same.refl _
  | cons a p ih =>
    obtain ⟨b,c⟩ := abs_lt.mp (tail_bound he he' h)
    obtain ⟨u,v⟩ := abs_lt.mp (tail_bound hf hf' k)
    rw [val,val]
    rcases lt_trichotomy a 0 with neg | rfl | pos
    · have an : (a:ℝ) ≤ -1 := by
        have : a ≤ -1 := by omega
        exact_mod_cast this
      exact Same.both_neg (by linarith) (by linarith)
    · simp only [mass,Int.cast_zero,abs_zero,zero_add] at h k ⊢
      exact (Same.both_pos he hf).mul (ih h k)
    have ap : (1:ℝ) ≤ a := by
      have : 1 ≤ a := by omega
      exact_mod_cast this
    exact Same.both_pos (by linarith) (by linarith)

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

theorem plus_spec (e : ℝ) (p q : List ℤ) :
    val e (plus p q) = val e p + val e q ∧ mass (plus p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [plus,mass,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,mass,val]
    | cons b q =>
      rw [plus,val,val,val,mass,mass,mass,(ih q).1,Int.cast_add]
      exact ⟨by ring,by linarith only [abs_add_le (a:ℝ) (b:ℝ),(ih q).2]⟩

def scale (a : ℤ) (p : List ℤ) := p.map (a*·)

theorem scale_spec (e : ℝ) (a : ℤ) (p : List ℤ) :
    val e (scale a p) = a * val e p ∧ mass (scale a p) = |(a:ℝ)| * mass p := by
  induction p with
  | nil => simp [val,mass,scale]
  | cons b p ih =>
    rw [show scale a (b::p) = (a*b)::scale a p from rfl,
      val,val,mass,mass,Int.cast_mul,abs_mul,ih.1,ih.2]
    constructor <;> ring

def prod : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => plus (scale a q) (0::prod p q)

theorem prod_spec (e : ℝ) (p q : List ℤ) :
    val e (prod p q) = val e p * val e q ∧ mass (prod p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [prod,mass,val]
  | cons a p ih =>
    obtain ⟨h,k⟩ := plus_spec e (scale a q) (0 :: prod p q)
    obtain ⟨s,t⟩ := scale_spec e a q
    rw [prod,h,s,val,val,ih.1,mass]
    rw [t,mass,Int.cast_zero,abs_zero,zero_add] at k
    exact ⟨by push_cast; ring,by linarith only [k,ih.2]⟩
end Coeff

/-- A polynomial function with an explicit integer coefficient mass budget. -/
def Mass (f : ℝ → ℝ) (B : ℝ) :=
  ∃ p : List ℤ, (∀ t, Coeff.val t p = f t) ∧ Coeff.mass p ≤ B

namespace Mass
variable {f g : ℝ → ℝ} {B C : ℝ}

theorem nonneg (h : Mass f B) : 0 ≤ B := by
  obtain ⟨p,_,hp⟩ := h
  exact (Coeff.nonneg p).trans hp

theorem mono (h : Mass f B) (le : B ≤ C) : Mass f C := by
  obtain ⟨p,hp,l⟩ := h
  exact ⟨p,hp,l.trans le⟩

theorem const (a : ℤ) : Mass (fun _ => (a:ℝ)) |(a:ℝ)| :=
  ⟨[a],by simp [Coeff.val],by simp [Coeff.mass]⟩

theorem ident : Mass (fun e => e) 1 :=
  ⟨[0,1],by simp [Coeff.val],by simp [Coeff.mass]⟩

theorem add (h : Mass f B) (k : Mass g C) : Mass (fun t => f t + g t) (B+C) := by
  obtain ⟨p,hp,l⟩ := h
  obtain ⟨q,hq,m⟩ := k
  exact ⟨Coeff.plus p q,fun t => by rw [(Coeff.plus_spec t p q).1,hp,hq],
    (Coeff.plus_spec 0 p q).2.trans (add_le_add l m)⟩

theorem neg (h : Mass f B) : Mass (fun t => -f t) B := by
  obtain ⟨p,hp,l⟩ := h
  refine ⟨Coeff.scale (-1) p,fun t => ?_,?_⟩
  · simp [(Coeff.scale_spec t (-1) p).1,hp]
  · simpa [(Coeff.scale_spec 0 (-1) p).2] using l

theorem sub (h : Mass f B) (k : Mass g C) : Mass (fun t => f t - g t) (B+C) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Mass f B) (k : Mass g C) : Mass (fun t => f t * g t) (B*C) := by
  have nb := h.nonneg
  obtain ⟨p,hp,l⟩ := h
  obtain ⟨q,hq,m⟩ := k
  exact ⟨Coeff.prod p q,fun t => by rw [(Coeff.prod_spec t p q).1,hp,hq],
    (Coeff.prod_spec 0 p q).2.trans (mul_le_mul l m (Coeff.nonneg q) nb)⟩

theorem same (h : Mass f B) {M e e' : ℝ} (hm : 1 ≤ M) (hb : B ≤ M)
    (he : 0 < e) (u : e < 1/M) (he' : 0 < e') (v : e' < 1/M) :
    Same (f e) (f e') := by
  obtain ⟨p,hp,l⟩ := h
  have mp := zero_lt_one.trans_le hm
  rw [← hp,← hp]
  have low : 1/M ≤ 1 := (div_le_iff₀ mp).mpr (by simpa using hm)
  exact Coeff.same p he (u.le.trans low) he' (v.le.trans low) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (l.trans hb) he.le)
    ((lt_div_iff₀ mp).mp u)) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (l.trans hb) he'.le) ((lt_div_iff₀ mp).mp v))

end Mass
assert_kernel_only Coeff.same
assert_kernel_only Mass.mul
assert_kernel_only Mass.same
end
end TetraStereo.Combinatorics.Gap
