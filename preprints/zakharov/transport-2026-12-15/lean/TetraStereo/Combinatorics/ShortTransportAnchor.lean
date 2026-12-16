import TetraStereo.Combinatorics.ShortTransportSwitch

/-!
# Transport after translating one point to the origin

There are only 630 remaining entries on 127 labels. After the first
adjoining step, constants of the old chain at depth one are available
at depth zero. This pays for the larger row bound on the extra label.
-/
namespace Zakharov.Transport
open Polynomial
variable {K F : Type} [Field K] [Field F]

private theorem promote (R : Chain K F) (x : K) (y : F) {a : K} {b : F}
    (h : R.rel 1 a b) : (R.adjoin x y).rel 0 a b := by
  refine ⟨C a,C b,?_,by simp,by simp,eval_C,eval_C⟩
  intro i
  rw [coeff_C,coeff_C]
  split
  · exact R.mono (by decide) h
  · exact R.zero _

theorem extended [Finite K] [Infinite F] [IsAlgClosed F] {k : ℕ}
    (R : Chain K F) (ok : R.Sound (depth (k+1))) (v : Fin (k+1) → K) :
    ∃ S : Chain K F, S.Sound 6000 ∧ (∀ a b, R.rel 1 a b → S.rel 0 a b) ∧
    ∃ w : Fin (k+1) → F, ∀ i, S.rel 0 (v i) (w i) := by
  obtain ⟨y,hy⟩ := choose_target R (t := depth k) ok (v 0)
  obtain ⟨S,os,sub,w,hw⟩ := extend _ hy (fun i : Fin k => v i.succ)
  refine ⟨S,os,fun _ _ e => sub _ _ (promote _ _ _ e),Fin.cons y w,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa using sub _ _ (R.adjoin_self (v 0) y)
  | succ j => simpa using hw j

theorem anchor [Finite K] {p : ℕ} [CharP K p]
    (hp : height (depth 630) < p) (X : Fin 127 → Fin 5 → K) :
    ∃ Y : Fin 127 → Fin 5 → AlgebraicClosure ℚ,
    ∀ (H : Type) [Fintype H] (f : H → Fin 127) (r : H → ℤ),
      (∀ i, (r i).natAbs ≤ 2^5370) → Short.affine (X ∘ f) r → Short.affine (Y ∘ f) r := by
  let R := sameIntegers K (AlgebraicClosure ℚ)
  have ok : R.Sound (depth 630) := by
    rintro _ _ ⟨z,hz,rfl,rfl⟩
    exact (faithful_prime K hp z hz).trans Int.cast_eq_zero.symm
  let e : Fin 126 × Fin 5 ≃ Fin 630 := Fintype.equivFinOfCardEq (by simp)
  let U := fun i j => X i j - X 0 j
  obtain ⟨S,os,sub,w,hw⟩ := extended (k:=629) R ok
    (fun i => U (e.symm i).1.succ (e.symm i).2)
  let Y : Fin 127 → Fin 5 → AlgebraicClosure ℚ :=
    Fin.cons 0 (fun i j => w (e (i,j)))
  have rel (i j) : S.rel 0 (U i j) (Y i j) := by
    cases i using Fin.cases with
    | zero => simpa [U,Y] using S.zero 0
    | succ i => simpa [Y] using hw (e (i,j))
  refine ⟨Y,?_⟩
  intro H _ f r hr h
  have hr' (i) : S.rel 0 (r i : K) (r i : AlgebraicClosure ℚ) :=
    sub _ _ ⟨r i,by simpa only [height,pow_one,show 2685 * 2 = 5370 by decide] using hr i,rfl,rfl⟩
  apply (affine_iff S (U ∘ f) (Y ∘ f) (fun i => rel (f i)) r hr' os).mp
  obtain ⟨c,u,hu⟩ := h
  refine ⟨c + ∑ j, u j * X 0 j,u,fun i => ?_⟩
  rw [hu i]
  simp only [Function.comp_apply,U,mul_sub,Finset.sum_sub_distrib]
  ring

assert_kernel_only extended
assert_kernel_only anchor
#print axioms Zakharov.Transport.anchor
end Zakharov.Transport
