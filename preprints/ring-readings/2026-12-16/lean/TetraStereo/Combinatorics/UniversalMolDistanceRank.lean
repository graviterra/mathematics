import TetraStereo.KernelOnly
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A dimension test by fraction-free Gram pivots

An all-zero array fits in dimension zero. Every other successful step
chooses a strictly positive diagonal and replaces the array by a scaled
Schur complement. The test itself uses no division or square roots.
Both operations occur only in the proof that a successful test lifts to
vectors. Conversely, a reflection aligning any chosen vector with the
first coordinate gives the smaller Gram realization.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic

open scoped InnerProductSpace
open Submodule

noncomputable section

variable {I : Type*}

def peel (G : I → I → ℝ) (i a b : I) : ℝ := G i i * G a b - G i a * G i b

def RankOK : (I → I → ℝ) → ℕ → Prop
  | G, 0 => ∀ a b, G a b = 0
  | G, n+1 => (∀ a b, G a b = 0) ∨ ∃ i, 0 < G i i ∧ RankOK (peel G i) n

theorem rank_zero (G : I → I → ℝ) : RankOK G 0 ↔ ∀ a b, G a b = 0 := Iff.rfl

theorem rank_succ (G : I → I → ℝ) (n : ℕ) :
    RankOK G (n+1) ↔ (∀ a b, G a b = 0) ∨ ∃ i, 0 < G i i ∧ RankOK (peel G i) n := Iff.rfl

theorem peel_sym {G : I → I → ℝ} (sym : ∀ i j, G i j = G j i) (i a b : I) :
    peel G i a b = peel G i b a := by
  rw [peel,peel,sym a b,mul_comm (G i a)]

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {G : I → I → ℝ} {n : ℕ}

private def prepend (s : ℝ) (v : V n) : V (n+1) := WithLp.toLp 2 (Fin.cons s v)

private def tail (v : V (n+1)) : V n := WithLp.toLp 2 (fun i => v i.succ)

private theorem prepend_inner (s t : ℝ) (x y : V n) :
    ⟪prepend s x,prepend t y⟫_ℝ = s * t + ⟪x,y⟫_ℝ := by
  simp [prepend,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]

private theorem tail_inner (x y : V (n+1)) :
    ⟪x,y⟫_ℝ = x 0 * y 0 + ⟪tail x,tail y⟫_ℝ := by
  simp [tail,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]

/-- Recover a Gram realization by adding one coordinate. -/
theorem lift_gram (i : I) (pos : 0 < G i i)
    (q : I → EuclideanSpace ℝ (Fin n)) (hq : ∀ a b, ⟪q a,q b⟫_ℝ = peel G i a b) :
    ∃ p : I → EuclideanSpace ℝ (Fin (n+1)), ∀ a b, ⟪p a,p b⟫_ℝ = G a b := by
  let r := Real.sqrt (G i i)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  have sq : r^2 = G i i := Real.sq_sqrt pos.le
  refine ⟨fun a => r⁻¹ • prepend (G i a) (q a),?_⟩
  intro a b
  rw [real_inner_smul_left,real_inner_smul_right,prepend_inner,hq,peel]
  calc
    _ = r⁻¹ * (r⁻¹ * (G i i * G a b)) := by ring
    _ = G a b := by rw [← sq]; field_simp

/-- The residual is realizable for every pivot of an actual Gram array,
including a zero pivot, in which case the residual vanishes. -/
theorem peel_gram (p : I → EuclideanSpace ℝ (Fin (n+1)))
    (hp : ∀ a b, ⟪p a,p b⟫_ℝ = G a b) (i : I) :
    ∃ q : I → EuclideanSpace ℝ (Fin n), ∀ a b, ⟪q a,q b⟫_ℝ = peel G i a b := by
  let r := ‖p i‖
  let e : V (n+1) := EuclideanSpace.single 0 r
  let R := (ℝ ∙ (p i - e))ᗮ.reflection
  have align : R (p i) = e := by
    apply reflection_sub
    simp [e,r]
  have sq : G i i = r^2 := (hp i i).symm.trans (real_inner_self_eq_norm_sq _)
  have head (a : I) : G i a = r * R (p a) 0 := by
    rw [← hp,← R.inner_map_map,align]
    simp [e,EuclideanSpace.inner_single_left]
  refine ⟨fun a => r • tail (R (p a)),?_⟩
  intro a b
  have full : G a b = R (p a) 0 * R (p b) 0 + ⟪tail (R (p a)),tail (R (p b))⟫_ℝ :=
    (hp a b).symm.trans ((R.inner_map_map _ _).symm.trans (tail_inner _ _))
  rw [real_inner_smul_left,real_inner_smul_right,peel,sq,head a,head b,full]
  ring

/-- Symmetry and nonnegative diagonals follow from the predicate itself.
The index type need not be finite, decidable, or inhabited. -/
theorem rank_exact (G : I → I → ℝ) (n : ℕ) :
    RankOK G n ↔ ∃ p : I → EuclideanSpace ℝ (Fin n), ∀ i j, ⟪p i,p j⟫_ℝ = G i j := by
  induction n generalizing G with
  | zero =>
    rw [rank_zero]
    constructor
    · intro zero
      exact ⟨fun _ => 0,fun i j => by simp [zero i j]⟩
    rintro ⟨p,hp⟩ i j
    rw [← hp]
    simp [PiLp.inner_apply]
  | succ n ih =>
    rw [rank_succ]
    constructor
    · rintro (zero | ⟨i,pos,smaller⟩)
      · exact ⟨fun _ => 0,fun i j => by simp [zero i j]⟩
      obtain ⟨q,hq⟩ := (ih _).mp smaller
      exact lift_gram i pos q hq
    rintro ⟨p,hp⟩
    by_cases z : ∀ i, p i = 0
    · exact Or.inl fun a b => by rw [← hp,z a,inner_zero_left]
    push Not at z
    obtain ⟨i,hi⟩ := z
    exact Or.inr ⟨i,by rw [← hp]; exact real_inner_self_pos.mpr hi,
      (ih _).mpr (peel_gram p hp i)⟩

/-- Specialization for a caller already working with symmetric arrays. -/
theorem rank_iff (G : I → I → ℝ) (_sym : ∀ i j, G i j = G j i) (n : ℕ) :
    RankOK G n ↔ ∃ p : I → EuclideanSpace ℝ (Fin n), ∀ i j, ⟪p i,p j⟫_ℝ = G i j :=
  rank_exact G n

/-- A positive pivot can be selected deterministically, without branching
over alternative pivot orders. -/
theorem pivot_iff (i : I) (pos : 0 < G i i) :
    RankOK G (n+1) ↔ RankOK (peel G i) n := by
  constructor
  · intro ok
    obtain ⟨p,hp⟩ := (rank_exact G _).mp ok
    exact (rank_exact _ _).mpr (peel_gram p hp i)
  exact fun smaller => (rank_succ _ _).mpr (Or.inr ⟨i,pos,smaller⟩)

theorem peel_ok (_sym : ∀ i j, G i j = G j i) (ok : RankOK G (n+1))
    (i : I) (pos : 0 < G i i) : RankOK (peel G i) n :=
  (pivot_iff i pos).mp ok

assert_kernel_only lift_gram
assert_kernel_only peel_gram
assert_kernel_only rank_exact
assert_kernel_only rank_iff
assert_kernel_only pivot_iff
assert_kernel_only peel_ok
end

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic
