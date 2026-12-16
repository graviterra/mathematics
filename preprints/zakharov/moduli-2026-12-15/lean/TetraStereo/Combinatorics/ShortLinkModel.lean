import TetraStereo.Combinatorics.ShortKernelFive

/-!
# Selecting five bounded coordinates from a spanning set

Starting with the constants, add one of the original integral vectors
whenever the current subspace is proper. Every addition strictly raises
its dimension, and zero vectors pad any unused positions.
-/
namespace Zakharov.Link
open Submodule
open scoped Classical

private theorem select_rows {r : ℕ} (U : Submodule ℚ (Fin r → ℚ))
    (F : Finset (Fin r → ℤ))
    (hs : span ℚ ((fun v : Fin r → ℤ => fun j => (v j : ℚ)) '' (F : Set (Fin r → ℤ))) = U)
    (k : ℕ) (S : Submodule ℚ (Fin r → ℚ)) (hS : S ≤ U)
    (hd : Module.finrank ℚ U ≤ Module.finrank ℚ S + k) :
    ∃ Y : Fin k → Fin r → ℤ, (∀ j, Y j = 0 ∨ Y j ∈ F) ∧
      ∀ v ∈ U, ∃ z ∈ S, ∃ u : Fin k → ℚ, ∀ i, v i = z i + ∑ j, u j * (Y j i : ℚ) := by
  induction k generalizing S with
  | zero =>
    have eq := Submodule.eq_of_le_of_finrank_le hS (by simpa using hd)
    exact ⟨0,fun _ => Or.inl rfl,fun v hv => ⟨v,eq.symm ▸ hv,0,by simp⟩⟩
  | succ k ih =>
    by_cases done : U ≤ S
    · exact ⟨0,fun _ => Or.inl rfl,fun v hv => ⟨v,done hv,0,by simp⟩⟩
    obtain ⟨w,hw,ne⟩ : ∃ w ∈ F, (fun i => (w i : ℚ)) ∉ S := by
      by_contra! h
      apply done
      rw [← hs]
      apply span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      exact h w hw
    let x := fun i => (w i : ℚ)
    have hx : x ∈ U := hs ▸ subset_span (R:=ℚ)
      (show x ∈ (fun v : Fin r → ℤ => fun j => (v j : ℚ)) '' (F : Set (Fin r → ℤ))
        from ⟨w,hw,rfl⟩)
    let T := S ⊔ span ℚ {x}
    have le : T ≤ U := sup_le hS ((span_singleton_le_iff_mem x U).mpr hx)
    have lt : S < T := lt_of_le_not_ge le_sup_left (fun h => ne
      (h (show x ∈ T from (le_sup_right : span ℚ {x} ≤ T) (mem_span_singleton_self x))))
    have dim := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨Y,hy,gen⟩ := ih T le (by omega)
    refine ⟨Fin.cons w Y,fun j => ?_,fun v hv => ?_⟩
    · cases j using Fin.cases with
      | zero => exact Or.inr hw
      | succ j => exact hy j
    obtain ⟨z,hz,u,hu⟩ := gen v hv
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    refine ⟨a,ha,Fin.cons c u,fun i => ?_⟩
    rw [hu,Fin.sum_univ_succ]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.cons_zero,Fin.cons_succ,x,add_assoc]

theorem small_model (U : Submodule ℚ (Fin 48 → ℚ)) (h1 : (fun _ => 1) ∈ U)
    (hd : Module.finrank ℚ U ≤ 6) (F : Finset (Fin 48 → ℤ))
    (hb : ∀ v ∈ F, ∀ j, (v j).natAbs ≤ 2^130000)
    (hs : span ℚ ((fun v : Fin 48 → ℤ => fun j => (v j : ℚ)) '' (F : Set (Fin 48 → ℤ))) = U) :
    ∃ Y : Configuration (Fin 48) 5, (∀ i j, (Y i j).natAbs ≤ 2^130000) ∧
      ∀ v ∈ U, ∃ c : ℚ, ∃ u : Fin 5 → ℚ, ∀ i, v i = c + ∑ j, u j * (Y i j : ℚ) := by
  let x : Fin 48 → ℚ := fun _ => 1
  let S := span ℚ {x}
  have le : S ≤ U := (span_singleton_le_iff_mem x U).mpr h1
  have one : 1 ≤ Module.finrank ℚ S := by
    apply Submodule.one_le_finrank_iff.mpr
    intro h
    have hx : x ∈ S := mem_span_singleton_self x
    rw [h,Submodule.mem_bot] at hx
    exact one_ne_zero (congrFun hx 0)
  obtain ⟨Y,hy,gen⟩ := select_rows U F hs 5 S le (by omega)
  refine ⟨fun i j => Y j i,fun i j => ?_,fun v hv => ?_⟩
  · rcases hy j with h|h
    · change (Y j i).natAbs ≤ _
      rw [h]
      exact Nat.zero_le _
    · exact hb _ h i
  obtain ⟨z,hz,u,hu⟩ := gen v hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨c,u,fun i => by simpa only [x,Pi.smul_apply,smul_eq_mul,mul_one] using hu i⟩

assert_kernel_only small_model
end Zakharov.Link
