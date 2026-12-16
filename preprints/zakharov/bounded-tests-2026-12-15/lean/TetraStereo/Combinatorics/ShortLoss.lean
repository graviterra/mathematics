import TetraStereo.Combinatorics.ShortDet

/-!
# A small witness to loss of an affine test

When an integral affine test fails after reduction, at most d+1 labelled
points already witness the failure. Their rational homogeneous rows are
independent, but their reduced rows become dependent. Every maximal minor
of this subfamily is divisible by p, and at least one is nonzero.
-/

namespace Zakharov.Short
open ShortDet

variable {ι : Type} {d m p : ℕ}

/-- Homogeneous point matrix before changing coefficients. -/
def integerBase (X : Configuration ι d) : Matrix ι (Option (Fin d)) ℤ :=
  Matrix.of fun i j => j.elim 1 (X i)

theorem map_integerBase (K : Type) [Field K] (X : Configuration ι d) :
    (integerBase X).map (Int.castRingHom K) = base (fun i j => (X i j : K)) := by
  ext i j
  cases j <;> simp [integerBase,base]

private def integerAug (X : Configuration ι d) (r : ι → ℤ) :
    Matrix ι (Option (Option (Fin d))) ℤ :=
  Matrix.of fun i j => j.elim (r i) ((integerBase X).row i)

private theorem map_integerAug (K : Type) [Field K] (X : Configuration ι d) (r : ι → ℤ) :
    (integerAug X r).map (Int.castRingHom K) = aug (fun i j => (X i j : K)) r := by
  ext i j
  rcases j with (_|(_|j)) <;> simp [integerAug,aug,Matrix.row,integerBase,base]

variable [Fact p.Prime]

/-- Adjoining the proposed test repairs independence on the very same
labels in the residue field. Thus the test fails even on this subfamily. -/
theorem affine_loss_witness [Fintype ι] (X : Configuration ι d) (r : ι → ℤ)
    (hq : affine (fun i j => (X i j : ℚ)) r) (hp : ¬ affine (reduce p X) r) :
    ∃ m ≤ d+1, ∃ f : Fin m ↪ ι,
      LinearIndependent ℚ ((base (fun i j => (X i j : ℚ))).row ∘ f) ∧
      ¬ LinearIndependent (ZMod p) ((base (reduce p X)).row ∘ f) ∧
      LinearIndependent (ZMod p) ((aug (reduce p X) r).row ∘ f) := by
  rw [affine_iff] at hp
  push_neg at hp
  obtain ⟨t,ht,f,hf,ha,hn⟩ := hp
  have hi : LinearIndependent ℚ ((aug (fun i j => (X i j : ℚ)) r).row ∘ f) := by
    rw [← map_integerAug]
    apply ShortMinors.independent_of_mod (p := p) ((integerAug X r).submatrix f id)
    change LinearIndependent (ZMod p) (((integerAug X r).map (Int.castRingHom (ZMod p))).row ∘ f)
    rw [map_integerAug]
    exact ha
  have hb := (affine_iff _ _).mp hq t ht f hf hi
  have hle : t ≤ d+1 := by
    have h : LinearIndependent ℚ (base (fun i j => (X (f i) j : ℚ))).row := hb
    simpa [h.rank_matrix] using (base (fun i j => (X (f i) j : ℚ))).rank_le_card_width
  exact ⟨t,hle,⟨f,hf⟩,hb,hn,ha⟩

theorem affine_loss [Fintype ι] (X : Configuration ι d) (r : ι → ℤ)
    (hq : affine (fun i j => (X i j : ℚ)) r) (hp : ¬ affine (reduce p X) r) :
    ∃ m ≤ d+1, ∃ f : Fin m ↪ ι,
      LinearIndependent ℚ ((base (fun i j => (X i j : ℚ))).row ∘ f) ∧
      ¬ LinearIndependent (ZMod p) ((base (reduce p X)).row ∘ f) := by
  obtain ⟨t,ht,f,hb,hn,_⟩ := affine_loss_witness X r hq hp
  exact ⟨t,ht,f,hb,hn⟩

/-- All square minors on the chosen rows vanish modulo p, even though
at least one is nonzero over the integers. -/
theorem loss_minor (X : Configuration ι d) (f : Fin m ↪ ι)
    (hq : LinearIndependent ℚ ((base (fun i j => (X i j : ℚ))).row ∘ f))
    (hp : ¬ LinearIndependent (ZMod p) ((base (reduce p X)).row ∘ f)) :
    (∃ g : Fin m ↪ Option (Fin d), ((integerBase X).submatrix f g).det ≠ 0) ∧
    (∀ g : Fin m → Option (Fin d), (p : ℤ) ∣ ((integerBase X).submatrix f g).det) := by
  let A := (integerBase X).submatrix f id
  have cast (K : Type) [Field K] (g : Fin m → Option (Fin d)) :
      (((integerBase X).submatrix f g).det : K) =
        ((A.map (Int.castRingHom K)).submatrix id g).det := (Int.castRingHom K).map_det _
  have hi : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row := by
    rw [← map_integerBase] at hq
    exact hq
  constructor
  · obtain ⟨g,hg,hne⟩ := ShortMinors.exists_minor _ hi
    rw [← cast] at hne
    refine ⟨⟨g,hg⟩, ?_⟩
    exact fun h => hne (congrArg (fun z : ℤ => (z : ℚ)) h |>.trans Int.cast_zero)
  · intro g
    apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
    rw [cast]
    by_contra hn
    apply hp
    unfold reduce
    rw [← map_integerBase]
    exact ShortMinors.independent_of_minor (A.map (Int.castRingHom (ZMod p))) g hn

assert_kernel_only map_integerBase
assert_kernel_only affine_loss_witness
assert_kernel_only affine_loss
assert_kernel_only loss_minor
#print axioms Zakharov.Short.affine_loss
#print axioms Zakharov.Short.loss_minor

end Zakharov.Short
