import TetraStereo.Combinatorics.ShortExactTrioDescent

/-!
# A determinant of order three for each silent support

One projection must work in a frame chosen on a different side.
An entire basis of prime-valued readings on a support allows the
change-of-basis determinant to serve as a single cubic condition.
A scalar and a minor of order two fit in the same degree budget.
-/
namespace Zakharov.Transport.Trio
open Specialize.Triple Finset EmptySimplexPacking
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

open Polynomial in
theorem avoid_cubic [Finite K] [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) K)
    (h : 3 * Fintype.card ι < p) (nz : ∀ i, (A i).det ≠ 0) :
    ∃ φ : K →ₗ[ZMod p] ZMod p, ∀ i, ((A i).map φ).det ≠ 0 := by
  let Good (g : K → K) := ∀ i, ((A i).map g).det ≠ 0
  have lines (f : K →ₗ[ZMod p] K) (u : K →ₗ[ZMod p] ZMod p) (a : K) :
      ∃ P : K[X], P.natDegree < p ∧ ∀ t : K,
        P.eval t ≠ 0 ↔ Good (fun x => f x + u x • (t - a)) := by
    let F (x : K) := C (f x) + C (algebraMap (ZMod p) K (u x)) * (X - C a)
    let D (i) := ((A i).map F).det
    have deg (x) : (F x).natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le (by simp)
      exact natDegree_mul_le.trans (by simp)
    have three (i) : (D i).natDegree ≤ 3 := by
      unfold D
      rw [Matrix.det_apply]
      apply natDegree_sum_le_of_forall_le
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
      · rw [e,one_smul]
        exact (natDegree_prod_le _ _).trans (by
          simpa using sum_le_sum (s:=univ) (fun j _ => deg (A i (σ j) j)))
      · rw [e,Units.neg_smul,one_smul,natDegree_neg]
        exact (natDegree_prod_le _ _).trans (by
          simpa using sum_le_sum (s:=univ) (fun j _ => deg (A i (σ j) j)))
    refine ⟨∏ i, D i,?_,fun t => ?_⟩
    · exact (natDegree_prod_le _ _).trans_lt ((sum_le_sum (s:=univ)
        (fun i _ => three i)).trans_lt (by simpa [mul_comm] using h))
    · have eq (i) : (D i).eval t =
          ((A i).map (fun x => f x + u x • (t-a))).det := by
        change evalRingHom t ((A i).map F).det = _
        rw [RingHom.map_det]
        congr 1
        ext j k
        simp [F,Algebra.smul_def]
      simp only [eval_prod,eq,ne_eq,prod_eq_zero_iff,mem_univ,true_and,not_exists,Good]
  obtain ⟨φ,hφ⟩ := Quadratic.specialize Good (by simpa [Good] using nz) lines
  refine ⟨φ,fun i hi => hφ i ?_⟩
  have e := congrArg (algebraMap (ZMod p) K) hi
  rw [RingHom.map_det,map_zero] at e
  exact e

def Cubic (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (U : Fin 3 → E K) (V : E K → Prop) :=
  ∃ A : Matrix (Fin 3) (Fin 3) K, A.det ≠ 0 ∧
    ∀ φ : K →ₗ[ZMod p] ZMod p, (A.map φ).det ≠ 0 →
      ∀ v, V v → ¬ ∀ j, φ (test (U j) v) = 0

variable {U : Fin 3 → E K} {V : E K → Prop}

theorem Handles.cubic [Finite K] (h : Handles p U V) (seen : Seen p V) : Cubic p U V := by
  have aux : ∃ t : K, ∃ z w : Fin 2 → K, t ≠ 0 ∧ wedge z w ≠ 0 ∧
      ∀ φ : K →ₗ[ZMod p] ZMod p, φ t ≠ 0 → wedge (φ ∘ z) (φ ∘ w) ≠ 0 →
        ∀ v, V v → ¬ ∀ j, φ (test (U j) v) = 0 := by
    rcases h with ⟨x,y,a,hx,hy⟩|⟨t,nt,ht⟩
    · exact guard seen hx hy a
    · exact ⟨t,![1,0],![0,1],nt,by simp [wedge],fun φ nz _ => ht φ nz⟩
  obtain ⟨t,z,w,nt,nw,keep⟩ := aux
  let A : Matrix (Fin 3) (Fin 3) K := !![t,0,0; 0,z 0,z 1; 0,w 0,w 1]
  refine ⟨A,?_,fun φ hφ => ?_⟩
  · simpa [Matrix.det_fin_three,A,wedge,mul_sub,mul_assoc] using mul_ne_zero nt nw
  · have h : φ t * wedge (φ ∘ z) (φ ∘ w) ≠ 0 := by
      simpa [Matrix.det_fin_three,A,wedge,mul_sub,mul_assoc] using hφ
    exact keep φ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

variable {B : ι → Fin 2 → ZMod p} {X : ι → E K} [Finite K] [DecidableEq ι] [Fintype ι]

theorem descend_cubic (hp : 3 * 2 ^ Fintype.card ι < p)
    (hu : ∀ S, Cubic p U (Sums B X S)) :
    ∃ φ : K →ₗ[ZMod p] ZMod p, Hollow p (projected B X U φ) := by
  choose A nz keep using hu
  obtain ⟨φ,hφ⟩ := avoid_cubic (p:=p) A (by simpa using hp) nz
  refine ⟨φ,fun f hz i j => ?_⟩
  by_contra ne
  have silent : Silent B f := by
    intro l
    simpa [projected,sum_apply] using congrFun hz (Fin.castAdd 3 l)
  apply keep (univ.image f) φ (hφ _) _ ⟨f,rfl,silent,⟨i,j,ne⟩,rfl⟩
  intro l
  rw [← test_sum,map_sum]
  simpa [projected,sum_apply] using congrFun hz (Fin.natAdd 2 l)

assert_kernel_only avoid_cubic
assert_kernel_only Handles.cubic
assert_kernel_only descend_cubic
end Zakharov.Transport.Trio
