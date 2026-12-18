import TetraStereo.Combinatorics.WideLocal

/-! # Three levels on a line force an additional local bounded row -/
namespace Zakharov.Family
open Finset Filter
open scoped Classical
variable {n k d : ℕ}

noncomputable def subfamily (f : Family d n) {m : ℕ} (e : Fin m ↪ Fin n) : Family d m where
  p := f.p
  prime := f.prime
  grows := f.grows
  X j i := f.X j (e i)
  hollow j := by
    intro a ha i k
    exact e.injective (f.hollow j (fun l => e (a l)) ha i k)

/-- No independence premise is needed here. The entire patch must lie on a line
in the chosen coordinates, and its parameter must take at least three values. -/
theorem gain_line (f : Family d n) (b : Fin k → Row (Fin n))
    (I : Support (Fin n)) (x : Row (Fin n))
    (linear : ∀ l, ∃ a c : ℤ, ∀ i, I i → b l i = a * x i + c)
    (levels : ∃ i j t, I i ∧ I j ∧ I t ∧ x i < x j ∧ x j < x t) :
    ∃ r, f.data I r ∧ ¬ Generated (fun i l => b l i) I r := by
  obtain ⟨i,j,t,hi,hj,ht,hij,hjt⟩ := levels
  let m := Fintype.card (Subtype I)
  let e : Fin m ≃ Subtype I := (Fintype.equivFin _).symm
  let g : Fin m ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype I)
  let p := e.symm ⟨i,hi⟩
  let q := e.symm ⟨j,hj⟩
  let u' := e.symm ⟨t,ht⟩
  have h₁ : x (g p) < x (g q) := by simpa [g,p,q] using hij
  have h₂ : x (g q) < x (g u') := by simpa [g,q,u'] using hjt
  letI : Nontrivial (Fin m) := ⟨p,q,fun he => h₁.ne (by rw [he])⟩
  obtain ⟨s,hs,v,hv⟩ := (f.subfamily g).third_level (fun l => x (g l)) p q u' h₁ h₂
  let r (l : Fin n) := if h : I l then s (e.symm ⟨l,h⟩) else 0
  refine ⟨r,?_,?_⟩
  · apply (f.affine _ _).mpr
    refine (((f.subfamily g).affine _ _).mp hs).mono ?_
    rintro l ⟨c,a,ha⟩
    refine ⟨c,a,fun u hu => ?_⟩
    simpa [r,hu,subfamily,g] using ha (e.symm ⟨u,hu⟩) trivial
  · rintro ⟨D,c,hD,a,ha⟩
    choose w z hw using linear
    let A := ∑ l, a l * w l
    let C := c + ∑ l, a l * z l
    have eq (l : Fin m) : D*s l = A*x (g l) + C := by
      have he := ha (g l) (e l).property
      have hr : r (g l) = s l := by simp [r,g,(e l).property]
      rw [hr] at he
      rw [he]
      have hw' (j) := hw j (g l) (e l).property
      simp only [hw',A,C,mul_add,sum_add_distrib,sum_mul,mul_assoc]
      ring
    apply hv
    apply (mul_eq_zero.mp (show D * area (fun l => x (g l)) s q p v = 0 from ?_)).resolve_left hD
    unfold area
    linear_combination (x (g p)-x (g q)) * eq v + (x (g v)-x (g p)) * eq q -
      (x (g v)-x (g q)) * eq p

assert_kernel_only gain_line
end Zakharov.Family
