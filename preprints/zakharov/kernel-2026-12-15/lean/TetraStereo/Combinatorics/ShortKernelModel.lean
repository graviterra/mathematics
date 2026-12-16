import TetraStereo.Combinatorics.ShortDimension

/-!
# A configuration realizing a kernel containing the constants

Anchor at one label to split off the constant functions. The remaining
space has dimension at most d, so a basis, padded with zero coordinates,
gives a realization whose affine evaluations are exactly the kernel.
-/
namespace Zakharov.Last
open Finset Submodule
open scoped Classical
variable {I J K : Type} [Fintype J] [Field K] {d : ℕ}

private theorem padding (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h : Module.finrank K V ≤ d) :
    ∃ y : Fin d → V, ∀ v : V, ∃ u : Fin d → K, ∑ j, u j • y j = v := by
  let B := Module.finBasis K V
  let f := Fin.castLEEmb h
  let y : Fin d → V := Function.extend f B (fun _ => 0)
  have hs : span K (Set.range B) ≤ span K (Set.range y) := by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨f i,f.injective.extend_apply _ _ _⟩
  rw [B.span_eq] at hs
  exact ⟨y,fun v => (mem_span_range_iff_exists_fun K).mp (hs (show v ∈ (⊤ : Submodule K V) from trivial))⟩

theorem kernel_exact (A : Matrix I J K) (hm : ∀ i, ∑ j, A i j = 0)
    (hd : Fintype.card J ≤ A.rank + (d+1)) :
    ∃ Y : J → Fin d → K, (∀ i l, ∑ j, A i j * Y j l = 0) ∧
      ∀ v : J → K, (∀ i, ∑ j, A i j * v j = 0) →
        ∃ c : K, ∃ u : Fin d → K, ∀ i, v i = c + ∑ j, u j * Y i j := by
  cases isEmpty_or_nonempty J with
  | inl empty =>
    exact ⟨0,fun _ _ => by simp, fun _ _ => ⟨0,0,fun i => isEmptyElim i⟩⟩
  | inr nonempty =>
    let o := Classical.choice nonempty
    let S := LinearMap.ker A.mulVecLin
    let ev : S →ₗ[K] K := (LinearMap.proj o).comp S.subtype
    have const (c : K) : (fun _ : J => c) ∈ S := by
      apply LinearMap.mem_ker.mpr
      funext i
      change ∑ j, A i j * c = 0
      rw [← Finset.sum_mul,hm,zero_mul]
    have top : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr
      (fun c => ⟨⟨_,const c⟩,rfl⟩)
    have hs : Module.finrank K (LinearMap.ker ev) ≤ d := by
      have e := ev.finrank_range_add_finrank_ker
      rw [top,finrank_top,Module.finrank_self] at e
      have h := A.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card] at h
      change A.rank + Module.finrank K S = Fintype.card J at h
      omega
    obtain ⟨y,hy⟩ := padding (K:=K) (d:=d) (LinearMap.ker ev) hs
    refine ⟨fun i l => (y l).val.val i,fun i l => ?_,fun v hv => ?_⟩
    · exact congrFun (LinearMap.mem_ker.mp (y l).val.property) i
    · have hv' : v ∈ S := LinearMap.mem_ker.mpr (funext hv)
      let x : S := ⟨v - (fun _ => v o),S.sub_mem hv' (const _)⟩
      have hx : x ∈ LinearMap.ker ev := LinearMap.mem_ker.mpr (sub_self (v o))
      obtain ⟨u,hu⟩ := hy ⟨x,hx⟩
      refine ⟨v o,u,fun i => ?_⟩
      have h := congrArg (fun z : LinearMap.ker ev => z.val.val i) hu
      simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
        Pi.smul_apply,smul_eq_mul] at h
      rw [h]
      change v i = v o + (v i - v o)
      ring

theorem kernel_model [Fintype I] (A : Matrix I J K) (hm : ∀ i, ∑ j, A i j = 0)
    (hd : Fintype.card J ≤ A.rank + (d+1)) :
    ∃ Y : J → Fin d → K, ∀ v : J → K, (∀ i, ∑ j, A i j * v j = 0) →
      ∃ c : K, ∃ u : Fin d → K, ∀ i, v i = c + ∑ j, u j * Y i j := by
  obtain ⟨Y,_,hY⟩ := kernel_exact A hm hd
  exact ⟨Y,hY⟩

assert_kernel_only kernel_exact
assert_kernel_only kernel_model
end Zakharov.Last
