import TetraStereo.Combinatorics.ShortExactCapsFlat

/-!
# Exact replacement of a prescribed block of affine coordinates

Project an arbitrary completion back into the original row space.
This fixes the prescribed block pointwise and keeps all restricted
affine tests in both directions, even for a deficient original array.
-/
namespace Zakharov.Transport
open Finset ShortDimension Last Short
open scoped Classical
variable {m t d s p : ℕ} {K : Type} [Field K]

private theorem block_mem {X : Fin m → Fin s → K} {b : Fin t → Fin m → K}
    (hb : ∀ j, b j ∈ LinearMap.range (ev X)) (c : K) (u : Fin t → K) :
    (fun i => c + ∑ j, u j * b j i) ∈ LinearMap.range (ev X) := by
  let V := LinearMap.range (ev X)
  have one : (fun _ : Fin m => c) ∈ V := ⟨(c,0), by ext; simp [ev]⟩
  have h := V.add_mem one (V.sum_mem fun j (_ : j ∈ univ) => V.smul_mem (u j) (hb j))
  convert h using 1
  funext i
  simp [sum_apply]

theorem exact_chart [Finite K] (X : Fin m → Fin (t+d) → K) (b : Fin t → Fin m → K)
    (hb : ∀ j, ∃ c : K, ∃ a : Fin (t+d) → K, ∀ i, b j i = c + ∑ k, a k * X i k)
    (hi : ∀ c : K, ∀ a : Fin t → K,
      (∀ i, c + ∑ k, a k * b k i = 0) → c = 0 ∧ ∀ k, a k = 0) :
    ∃ Z : Fin m → Fin d → K, let W := fun i => Fin.append (fun j => b j i) (Z i);
                              Carries X W ∧ Carries W X := by
  letI := Fintype.ofFinite K
  obtain ⟨w,hw⟩ := Family.many_fields (d:=t) (e:=d) X b hb hi
  let V := LinearMap.range (ev X)
  obtain ⟨g,hg⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let P := V.subtype.comp g
  have fix (r) (hr : r ∈ V) : P r = r := by
    have e := DFunLike.congr_fun hg (⟨r,hr⟩ : V)
    exact congrArg V.subtype e
  have mem (j) : b j ∈ V := by
    obtain ⟨c,u,hu⟩ := hb j
    exact ⟨(c,u),funext fun i => (hu i).symm⟩
  refine ⟨fun i j => P (w j) i, ?_,?_⟩
  · intro r hr
    obtain ⟨⟨u,v⟩,hu⟩ := (show r ∈ V from hr)
    obtain ⟨a,c,s,e⟩ := hw r ⟨u,v,fun i => congrFun hu.symm i⟩
    let z := fun i => c + ∑ j, s j * b j i
    have eq : r = (∑ j, a j • w j) + z := by
      funext i
      simpa only [Pi.add_apply, sum_apply, Pi.smul_apply, smul_eq_mul, z] using e i
    have ep := congrArg P eq
    rw [fix r hr,map_add,map_sum,fix z (block_mem mem c s)] at ep
    simp only [map_smul] at ep
    refine ⟨(c,Fin.append s a),?_⟩
    funext i
    change c + ∑ j : Fin (t+d), _ = r i
    rw [Fin.sum_univ_add, ep]
    simp only [Fin.append_left,Fin.append_right,Pi.add_apply,sum_apply,Pi.smul_apply,
      smul_eq_mul,z]
    ac_rfl
  · rintro _ ⟨⟨c,u⟩,rfl⟩
    refine block_mem (b:=fun k : Fin (t+d) => fun i =>
      (Fin.append (fun j => b j i) (fun j => P (w j) i)) k) ?_ c u
    intro k
    cases k using Fin.addCases with
    | left j => simpa only [Fin.append_left] using mem j
    | right j =>
      simp only [Fin.append_right]
      exact (g (w j)).property

theorem saturated_extension [Fact p.Prime] [Algebra (ZMod p) K] {X : Fin m → Fin d → K}
    {A : Matrix (Fin (t+1)) (Fin m) ℤ} (ha : Rows 126 A)
    (hp : cost 126 t < p) (hf : ∀ i, Short.affine X (A.row i))
    {r : Row (Fin m)} (hr : (fun i => (r i : ℚ)) ∈ integralRows A) :
    Short.affine X r := by
  have h := ShortMinors.saturated_mod A (bounds 126 t) ha.bound ha.independent
    ((Short.product 126 t).trans_lt hp) r hr
  apply ShortTarget.affine_span (A.map (Int.castRingHom K)) X hf
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp h
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i => algebraMap (ZMod p) K (v i),?_⟩
  funext i
  simpa [sum_apply, Matrix.row, Algebra.smul_def] using congrArg (algebraMap (ZMod p) K) (congrFun hv i)

assert_kernel_only exact_chart
assert_kernel_only saturated_extension
end Zakharov.Transport
