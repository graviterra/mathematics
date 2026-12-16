import TetraStereo.Combinatorics.CubicThreeNormals

/-! # Bounding the size of a flat by its affine vanishing forms

The rank of the centered vertex rows is bounded over the rationals by
subtracting one more dimension for the constant form. It cannot increase
modulo a prime. Selecting independent centered rows over the prime field
then preserves hollowness without reducing any rational coefficients.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {d p : ℕ}

noncomputable def flatRead (X : Configuration ι 5) : Form5 →ₗ[ℚ] (ι → ℚ) :=
  LinearMap.pi fun i => valueAt (X i)

omit [Fintype ι] in
private theorem center_rank (X : Configuration ι 5) (o : ι)
    (hk : 5 ≤ d + Module.finrank ℚ (LinearMap.ker (flatRead X))) :
    ∃ L : Form5 →ₗ[ℚ] (ι → ℚ), Module.finrank ℚ (LinearMap.range L) ≤ d ∧
      ∀ j, (fun i => ((X i j - X o j : ℤ) : ℚ)) ∈ LinearMap.range L := by
  let L : Form5 →ₗ[ℚ] (ι → ℚ) := LinearMap.pi fun i => valueAt (X i) - valueAt (X o)
  have strict : LinearMap.ker (flatRead X) < LinearMap.ker L := by
    apply lt_of_le_not_ge
    · intro f hf
      have hz (i : ι) : valueAt (X i) f = 0 := congrFun (LinearMap.mem_ker.mp hf) i
      apply LinearMap.mem_ker.mpr
      funext i
      exact sub_eq_zero.mpr ((hz i).trans (hz o).symm)
    intro he
    let f : Form5 := fun j => j.elim 1 (fun _ => 0)
    have one (i : ι) : valueAt (X i) f = 1 := by simp [valueAt,f]
    have hf : f ∈ LinearMap.ker L := by
      apply LinearMap.mem_ker.mpr
      funext i
      exact sub_eq_zero.mpr ((one i).trans (one o).symm)
    have bad : valueAt (X o) f = 0 := congrFun (LinearMap.mem_ker.mp (he hf)) o
    exact one_ne_zero ((one o).symm.trans bad)
  refine ⟨L,?_,fun j => ?_⟩
  · have hl := Submodule.finrank_lt_finrank_of_lt strict
    have eq := L.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ Form5 = 6 by simp [Form5]] at eq
    omega
  refine ⟨fun k => k.elim 0 (Pi.single j 1),?_⟩
  funext i
  simp [L,valueAt,Pi.single_apply,ite_mul]

theorem flat_project [Fact p.Prime] (X : Configuration ι 5) (o : ι)
    (hk : 5 ≤ d + Module.finrank ℚ (LinearMap.ker (flatRead X)))
    (hv : Hollow p (reduce p X)) : ∃ v : ι → Space p d, Hollow p v := by
  obtain ⟨L,bound,rows⟩ := center_rank X o hk
  let D : Matrix (Fin 5) ι ℤ := Matrix.of (fun j i => X i j - X o j)
  let B := D.map (Int.castRingHom (ZMod p))
  obtain ⟨I,f,hf,hs,hi⟩ := exists_linearIndependent' (ZMod p) B.row
  letI : Fintype I := Fintype.ofInjective f hf
  have hind := ShortMinors.independent_of_mod (p:=p) (D.submatrix f id) hi
  have size : Fintype.card I ≤ d := by
    rw [← finrank_span_eq_card hind]
    refine (Submodule.finrank_mono ?_).trans bound
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact rows (f i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin d) by simpa)
  let z := Function.extend e (B.row ∘ f) (fun _ => 0)
  refine ⟨fun i j => z j i,?_⟩
  intro a ha
  apply hv a
  have hz (l : I) : ∑ i, (B.row ∘ f) l (a i) = 0 := by
    have eq : ∑ i, z (e l) (a i) = 0 := by simpa only [sum_apply,Pi.zero_apply] using congrFun ha (e l)
    simpa only [z,e.injective.extend_apply] using eq
  funext j
  have mem : B.row j ∈ Submodule.span (ZMod p) (Set.range (B.row ∘ f)) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp mem
  have eq : ∑ i, B.row j (a i) = 0 := by
    rw [← hu]
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum,hz,mul_zero,sum_const_zero]
  simpa [B,D,Matrix.row,sum_sub_distrib,nsmul_eq_mul,reduce,sum_apply] using eq

theorem flat_cap (X : Configuration ι 5) (hu : UnitConfig X)
    (hk : 5 ≤ d + Module.finrank ℚ (LinearMap.ker (flatRead X))) :
    Fintype.card ι ≤ Fintype.card (Tests d) + 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨o⟩ := h
    obtain ⟨M,hM⟩ := finite_eventual_reduction hu
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes M
    letI := Fact.mk pr
    obtain ⟨v,hv⟩ := flat_project X o hk (hM p hp pr)
    exact cap hv

assert_kernel_only flat_project
assert_kernel_only flat_cap
#print axioms Zakharov.Lattice.flat_cap
end Zakharov.Lattice
