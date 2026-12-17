import TetraStereo.Combinatorics.UniversalMolLensSpatial

/-!
# One system of positive integer weights separates a finite set of shapes

Adding t units at two sites changes each weighted sum quadratically.
Every distinction already achieved rules out at most two new values
of t. A new pair of tables differs in a leading coefficient.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens

open HexagonStrip

namespace Transport
noncomputable section

variable {I : Type} {E : Subfield ℝ} (σ : E →+* ℝ)

variable [Fintype I]

def pool (D : I → I → ℝ) (w : I → ℕ) :=
  ∑ i, ∑ j, (w i : ℝ) * (w j : ℝ) * D i j

def shift (w u : I → ℕ) (t : ℕ) (i : I) := w i + t*u i

def linear (D : I → I → ℝ) (w u : I → ℕ) :=
  ∑ i, ∑ j, ((w i : ℝ) * (u j : ℝ) + (w j : ℝ) * (u i : ℝ)) * D i j

theorem pool_shift (D : I → I → ℝ) (w u : I → ℕ) (t : ℕ) :
    pool D (shift w u t) = pool D w + t * linear D w u + (t:ℝ)^2 * pool D u := by
  simp only [pool,linear,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [shift,Nat.cast_add,Nat.cast_mul]
  ring

def spikes [DecidableEq I] (a b i : I) : ℕ := (if i = a then 1 else 0) + if i = b then 1 else 0

theorem pool_spikes [DecidableEq I] (n : ℕ) (D : I → I → ℝ) (m : Metric D n) (a b : I) :
    pool D (spikes a b) = 2 * D a b := by
  obtain ⟨p,_,h⟩ := m
  unfold pool
  simp [spikes,add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,h,norm_sub_rev (p b) (p a)]
  ring

theorem distinct_roots {a b c x y : ℝ} (ne : x ≠ y)
    (u : a + x*b + x^2*c = 0) (v : a + y*b + y^2*c = 0) :
    b + (x+y)*c = 0 := by
  have e : (x-y)*(b+(x+y)*c) = 0 := by linarith only [u,v]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)

theorem finite_zeros (a b c : ℝ) (ne : a ≠ 0 ∨ c ≠ 0) :
    Set.Finite {t : ℕ | a + (t:ℝ)*b + (t:ℝ)^2*c = 0} := by
  let s := {t : ℕ | a + (t:ℝ)*b + (t:ℝ)^2*c = 0}
  by_contra infinite
  have inf : s.Infinite := infinite
  obtain ⟨i,u⟩ := inf.nonempty
  obtain ⟨j,v,hj⟩ := inf.exists_notMem_finset {i}
  obtain ⟨k,w,hk⟩ := inf.exists_notMem_finset {i,j}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj hk
  have eq := distinct_roots (show (i:ℝ) ≠ j by exact_mod_cast (Ne.symm hj)) u v
  have eq' := distinct_roots (show (i:ℝ) ≠ k by exact_mod_cast (Ne.symm hk.1)) u w
  have q : ((j:ℝ)-k)*c = 0 := by linarith only [eq,eq']
  have nc := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hk.2)))
  have nb : b = 0 := by simpa [nc] using eq
  have na : a = 0 := by simpa [s,nb,nc] using u
  exact ne.elim (fun e => e na) (fun e => e nc)

assert_kernel_only pool_shift
assert_kernel_only pool_spikes
assert_kernel_only distinct_roots
assert_kernel_only finite_zeros
end
end Transport
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens

