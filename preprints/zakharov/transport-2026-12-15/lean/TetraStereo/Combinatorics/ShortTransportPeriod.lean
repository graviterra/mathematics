import TetraStereo.Combinatorics.ShortTransportFixed
import TetraStereo.Combinatorics.ShortTransportOrbit
import TetraStereo.Combinatorics.ShortTransportEscape

/-!
# One bounded extension step

Every nonzero target polynomial of degree at most D with coefficients
fixed by the old Frobenius iterate has all its roots fixed after
multiplying the period by D!. If the selected value is no such root,
move it outside that fixed field, inside its quadratic extension.
-/
namespace Zakharov.Transport
open Polynomial
variable {K : Type} [Field K] [Finite K] {p e t D : ℕ} [Fact p.Prime]
local notation "F" => AlgebraicClosure (ZMod p)

theorem choose_fixed (R : Chain K F) (ok : R.Sound (step t))
    (fix : R.Fixed p e) (he : 0 < e) (hd : 2^t ≤ D) (x : K) :
    ∃ z : F, (R.adjoin x z).Sound t ∧ (R.adjoin x z).Fixed p (e * factor D) := by
  obtain ⟨y,hy⟩ := choose_target R ok x
  have hf := fix.multiple (factor D)
  by_cases h : y ^ (p^(e * D.factorial)) = y
  · refine ⟨y,hy,hf.adjoin x ?_⟩
    rw [factor,← Nat.mul_assoc]
    exact fixed_multiple h 2
  obtain ⟨z,hz,avoid⟩ := escape (p := p) (Nat.mul_pos he (Nat.factorial_pos D))
  refine ⟨z,?_,hf.adjoin x (by rwa [factor,← Nat.mul_assoc])⟩
  rintro a b ⟨P,Q,hpq,da,db,rfl,rfl⟩
  have eq := hy (show (R.adjoin x y).rel t (P.eval x) (Q.eval y) from
    ⟨P,Q,hpq,da,db,rfl,rfl⟩)
  refine eq.trans ?_
  by_cases hn : Q = 0
  · simp [hn]
  have root {w : F} (hw : Q.eval w = 0) : w ^ (p^(e * D.factorial)) = w :=
    bounded_root hn (db.trans hd) (fun i => fix (hpq i)) hw
  exact iff_of_false (fun q => h (root q)) (fun q => avoid (root q))

theorem extend_fixed {r : ℕ} (R : Chain K F) (ok : R.Sound (depth r))
    (fix : R.Fixed p e) (he : 0 < e) (hd : 2^(depth r) ≤ D) (v : Fin r → K) :
    ∃ S : Chain K F, S.Sound 6000 ∧ S.Fixed p (e * (factor D)^r) ∧
      (∀ a b, R.rel 0 a b → S.rel 0 a b) ∧
      ∃ w : Fin r → F, ∀ i, S.rel 0 (v i) (w i) := by
  induction r generalizing R e with
  | zero => exact ⟨R,ok,by simpa using fix,fun _ _ h => h,Fin.elim0,fun i => i.elim0⟩
  | succ r ih =>
    have d : 2^(depth r) ≤ D :=
      (Nat.pow_le_pow_right (by decide) (depth_mono (Nat.le_succ r))).trans hd
    obtain ⟨y,hy,fy⟩ := choose_fixed R (t := depth r) ok fix he d (v 0)
    obtain ⟨S,os,fs,sub,w,hw⟩ := ih _ hy fy (Nat.mul_pos he (factor_pos D)) d
      (fun i => v i.succ)
    refine ⟨S,os,?_,fun _ _ h => sub _ _ (R.rel_adjoin _ _ h),Fin.cons y w,?_⟩
    · rwa [pow_succ',← Nat.mul_assoc]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using sub _ _ (R.adjoin_self (v 0) y)
      | succ j => simpa using hw j

assert_kernel_only choose_fixed
assert_kernel_only extend_fixed
#print axioms Zakharov.Transport.extend_fixed
end Zakharov.Transport
