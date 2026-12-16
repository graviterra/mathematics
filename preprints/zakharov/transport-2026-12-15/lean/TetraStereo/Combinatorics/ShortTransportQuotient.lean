import TetraStereo.Combinatorics.ShortTransportReadout

/-!
# The prime-valued affine readings as coordinates

Each reading on a surjective list descends to the label set, since equal
labels give equal field values. Taking all these coordinates excludes every
full-support zero sum. Affine combinations remain affine after pullback.
-/
namespace Zakharov.Transport
open Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {ι : Type} (X : ι → Fin 5 → K)

private theorem pullback {d : ℕ} (Y : ι → Fin d → ZMod p)
    (ha : ∀ j, ∃ c : K, ∃ u : Fin 5 → K, ∀ i, algebraMap (ZMod p) K (Y i j) =
      c + ∑ k, u k * X i k) (r : ι → ℤ) (hr : Short.affine Y r) : Short.affine X r := by
  obtain ⟨c,v,hv⟩ := hr
  choose a u hu using ha
  let φ := algebraMap (ZMod p) K
  refine ⟨φ c + ∑ j, φ (v j) * a j,fun k => ∑ j, φ (v j) * u j k,fun i => ?_⟩
  have he := congrArg φ (hv i)
  simp only [φ,map_intCast,map_add,map_sum,map_mul,hu,mul_add,mul_sum,sum_add_distrib] at he
  rw [he,add_assoc]
  simp only [φ,sum_mul,mul_assoc]
  rw [sum_comm (f := fun j k => algebraMap (ZMod p) K (v j) * (u j k * X i k))]

theorem quotient [Fintype ι] [Nontrivial ι] (h : Readout p X) :
    ∃ d : ℕ, ∃ Y : ι → Fin d → ZMod p,
      (∀ f : Fin p → ι, Function.Surjective f → (∑ i, Y (f i)) ≠ 0) ∧
      (∀ r : ι → ℤ, Short.affine Y r → Short.affine X r) := by
  classical
  let R := {w : ι → ZMod p // ∃ c : K, ∃ u : Fin 5 → K, ∀ i,
    algebraMap (ZMod p) K (w i) = c + ∑ j, u j * X i j}
  let d := Fintype.card R
  let e : R ≃ Fin d := Fintype.equivFin R
  let Y (i : ι) (j : Fin d) := (e.symm j).val i
  refine ⟨d,Y,?_,pullback X Y (fun j => (e.symm j).property)⟩
  intro f hf hz
  choose g hg using hf
  obtain ⟨x,y,hxy⟩ := exists_pair_ne ι
  obtain ⟨r,⟨c,u,hu⟩,hne⟩ := h f ⟨g x,g y,by rwa [hg,hg]⟩
  let w : R := ⟨r ∘ g,c,u,fun i => by simp only [Function.comp_apply,hu,hg]⟩
  have agree (i) : Y (f i) (e w) = r i := by
    simp only [Y,Equiv.symm_apply_apply,w,Function.comp_apply]
    apply (algebraMap (ZMod p) K).injective
    rw [hu,hu,hg]
  exact hne (by simpa only [sum_apply,agree,Pi.zero_apply] using congrFun hz (e w))

assert_kernel_only quotient
end Zakharov.Transport
