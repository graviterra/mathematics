import TetraStereo.Combinatorics.GeoClassTrio

/-! # A triangular change with a two-dimensional first block -/
namespace Zakharov.Specialize.Triple
open Finset
open scoped Classical
variable {ι κ : Type} [Fintype κ] {p : ℕ} {B : κ → ι → ℤ} {I : ι → Prop}
variable {T U F : ι → ℤ} {Y Z V : ι → ZMod p}

/-- Both old and new first-block rows are allowed to have arbitrary
contributions from the fixed base. A zero coefficient on the final
row represents a support that needs no additional bounded row. -/
theorem change_plane
    (ht : Mix B I Y Z (fun i => (T i : ZMod p)))
    (hu : Mix B I Y Z (fun i => (U i : ZMod p)))
    (hy : Mix B I (fun i => (T i : ZMod p)) (fun i => (U i : ZMod p)) Y)
    (hz : Mix B I (fun i => (T i : ZMod p)) (fun i => (U i : ZMod p)) Z)
    (hf : Via (extra (extra B T) U) V I F) :
    ∃ s : ZMod p, SameSpan I (fun k i => (extra (extra (extra B T) U) F k i : ZMod p))
      (Sum.elim (fun k i => (B k i : ZMod p)) (![Y,Z,fun i => s*V i] : Fin 3 → ι → ZMod p)) := by
  obtain ⟨s,d,hd⟩ := hf
  simp only [Fintype.sum_option,extra] at hd
  obtain ⟨a,b,m,hm⟩ := ht
  obtain ⟨c,e,l,hl⟩ := hu
  dsimp only at hm hl
  refine ⟨s,?_,?_⟩
  · intro t
    cases t with
    | inl k =>
      refine ⟨fun j => if j = some (some (some k)) then 1 else 0,fun i _ => ?_⟩
      simp [extra]
    | inr k =>
      fin_cases k
      · obtain ⟨j,k,w,hw⟩ := hy
        refine ⟨fun t => t.elim 0 (fun t => t.elim k (fun t => t.elim j w)),fun i hi => ?_⟩
        simp only [Fintype.sum_option,extra,Option.elim,Sum.elim_inr,zero_mul,zero_add]
        change Y i = _
        rw [hw i hi]
        abel
      · obtain ⟨j,k,w,hw⟩ := hz
        refine ⟨fun t => t.elim 0 (fun t => t.elim k (fun t => t.elim j w)),fun i hi => ?_⟩
        simp only [Fintype.sum_option,extra,Option.elim,Sum.elim_inr,zero_mul,zero_add]
        change Z i = _
        rw [hw i hi]
        abel
      · refine ⟨fun t => t.elim 1 (fun k => -d k),fun i hi => ?_⟩
        simp only [Fintype.sum_option,extra,Option.elim,Sum.elim_inr,neg_mul,one_mul,
          sum_neg_distrib]
        change s * V i = _
        rw [hd i hi]
        abel
  · intro t
    cases t with
    | none =>
      let f := d none
      let g := d (some none)
      refine ⟨Sum.elim (fun k => d (some (some k))+f*l k+g*m k)
        ![f*c+g*a,f*e+g*b,1],fun i hi => ?_⟩
      simp only [extra,Fin.sum_univ_three,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val,one_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
      rw [hd i hi,hl i hi,hm i hi]
      unfold f g
      ring
    | some k =>
      cases k with
      | none =>
        refine ⟨Sum.elim l ![c,e,0],fun i hi => ?_⟩
        simp only [extra,Fin.sum_univ_three,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
          Matrix.cons_val,zero_mul,add_zero]
        rw [hl i hi]
        abel
      | some k =>
        cases k with
        | none =>
          refine ⟨Sum.elim m ![a,b,0],fun i hi => ?_⟩
          simp only [extra,Fin.sum_univ_three,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
            Matrix.cons_val,zero_mul,add_zero]
          rw [hm i hi]
          abel
        | some k =>
          refine ⟨fun j => if j = Sum.inl k then 1 else 0,fun i _ => ?_⟩
          simp [extra]

theorem Mix.down {J : ι → Prop} (h : Mix B I Y Z V) (hJ : ∀ i, J i → I i) :
    Mix B J Y Z V := by
  obtain ⟨a,b,c,hc⟩ := h
  exact ⟨a,b,c,fun i hi => hc i (hJ i hi)⟩

assert_kernel_only change_plane
end Zakharov.Specialize.Triple
