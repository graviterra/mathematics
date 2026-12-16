import TetraStereo.Combinatorics.ThreeLayerSupport

/-! # Twenty coefficients determine any quadratic dependence

At 30 labels or fewer use the cubic dimension inequality. Above 30,
a nonzero quadratic vanishing on the labels would allow us to add
an affine frame of five more labels without introducing any cubic
dependence, exceeding the 35 available cubic tests.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {v : ι → Space p 4}

theorem layer_full_quadratic (hv : Hollow p v) (hp : 3 < p)
    (big : 30 < Fintype.card ι) {B : Finset ι}
    (rep : ∀ w : ι → ZMod p, ∃ u, SupportedOn B u ∧ Kills v (w-u) 3) : 15 ≤ B.card := by
  by_contra! small
  obtain ⟨c,zero,x,nx⟩ := Layer.missing (v:=v) hp small
  have all (i : ι) : Layer.eval c (v i) = 0 := by
    obtain ⟨u,su,ku⟩ := rep (fun j => if j=i then 1 else 0)
    have h := Layer.quad_kill ku c
    have no : ∑ j, u j * Layer.eval c (v j) = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ B
      · rw [zero j hj,mul_zero]
      · rw [su j hj,zero_mul]
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,no,sub_zero] at h
    simpa [ite_mul] using h
  obtain ⟨r,nr,ne⟩ := Layer.avoiding hp nx
  exact Layer.extra_frame hv big all x nx r nr ne

theorem three_quadratic_20 (hv : Hollow p v) (hp : 3 < p) :
    ∃ E : Finset ι, E.card ≤ 20 ∧
      ∀ w : ι → ZMod p, Kills v w 3 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0 := by
  by_cases small : Fintype.card ι ≤ 20
  · exact ⟨univ,by simpa,fun _ _ z i => z i (mem_univ i)⟩
  obtain ⟨A,B,sub,size,ia,ib,rep⟩ := layer_basis hv (by omega)
  have bound : Fintype.card ι - B.card ≤ 20 := by
    by_cases big : 30 < Fintype.card ι
    · have := layer_full_quadratic hv hp big rep
      have := layer_cap_35 hv
      omega
    · have := frame_rank hv (by omega) sub size ia rep
      omega
  exact ⟨Bᶜ,by rwa [card_compl],fun w kw z => ib w kw (fun i hi => z i (mem_compl.mpr hi))⟩

assert_kernel_only layer_full_quadratic
assert_kernel_only three_quadratic_20
#print axioms Zakharov.Lattice.three_quadratic_20
end Zakharov.Lattice
