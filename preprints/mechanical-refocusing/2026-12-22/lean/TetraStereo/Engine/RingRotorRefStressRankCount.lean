import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStressRank
import TetraStereo.Engine.RingRotorRefStressForest

/-! # Counting chords from one root per forest component -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Refocus Module
open scoped InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y} {W : Submodule ℝ X}

namespace Incidence
variable {G : Incidence V J} {P : Rows Q J W} {active : Set ι} (B : G.Stars P active)

/-- One root per component suffices. The path relation uses only retained edges. -/
def Stars.Reaches (F : Finset ι) (R S : Finset V) : Prop :=
  ∀ v ∈ S, ∃ r ∈ R, Relation.ReflTransGen
    (fun x y => ∃ i ∈ F, (x = B.L i ∧ y = B.R i) ∨ (x = B.R i ∧ y = B.L i)) r v

/-- Record edge differences and values at the roots. Integrating along paths
recovers every vertex value. No acyclicity or nonempty hypothesis is needed. -/
theorem Stars.vertex_count (F : Finset ι) (R S : Finset V) (reach : B.Reaches F R S) :
    S.card ≤ F.card + R.card := by
  classical
  let f (x : S → ℝ) (v : V) := if h : v ∈ S then x ⟨v,h⟩ else 0
  have add (x y : S → ℝ) (v : V) : f (x+y) v = f x v + f y v := by
    unfold f; split <;> simp
  have smul (a : ℝ) (x : S → ℝ) (v : V) : f (a • x) v = a * f x v := by
    unfold f; split <;> simp
  let D : (S → ℝ) →ₗ[ℝ] (F → ℝ) × (R → ℝ) :=
    { toFun := fun x => (fun i => f x (B.L i) - f x (B.R i),fun r => f x r)
      map_add' := by
        intro x y
        apply Prod.ext <;> funext i <;> simp [add]
        ring
      map_smul' := by
        intro a x
        apply Prod.ext <;> funext i <;> simp [smul,mul_sub] }
  have inj : Function.Injective D := by
    intro x y eq
    funext v
    obtain ⟨r,hr,p⟩ := reach v v.property
    suffices hh : f x v = f y v by simpa [f] using hh
    have prop {z : V} (h : Relation.ReflTransGen
        (fun a b => ∃ i ∈ F, (a = B.L i ∧ b = B.R i) ∨ (a = B.R i ∧ b = B.L i)) r z) :
        f x z = f y z := by
      induction h with
      | refl => exact congrFun (congrArg Prod.snd eq) ⟨r,hr⟩
      | tail _ e ih =>
        obtain ⟨i,hi,he⟩ := e
        have d : f x (B.L i) - f x (B.R i) = f y (B.L i) - f y (B.R i) :=
          congrFun (congrArg Prod.fst eq) ⟨i,hi⟩
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [d,ih]
    exact prop p
  simpa only [finrank_prod,finrank_fintype_fun_eq_card,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

/-- D8 with explicit certificates. Take E all untouched edges, S all
untouched vertices, C omitted chords, and R one vertex from each tree.
This includes isolated vertices as singleton rooted trees. -/
theorem Stars.cycle_rank [DecidableEq ι] [Nontrivial Y] (E C : Finset ι) (S R : Finset V)
    (sub : C ⊆ E) (cuts : B.Cuts C) (reach : B.Reaches (E \ C) R S) :
    finrank ℝ (laplaceStress J W) ≤ E.card + R.card - S.card := by
  have a := B.laplace_rank C cuts
  have h := B.vertex_count _ _ _ reach
  rw [Finset.card_sdiff_of_subset sub] at h
  have e := Finset.card_le_card sub
  omega

assert_kernel_only Stars.vertex_count
assert_kernel_only Stars.cycle_rank
end Incidence

namespace Bipartite

theorem cycle_rank [DecidableEq ι] [Nontrivial Y] (G : Bipartite V J) (p : ι → Stretch)
    {T : Set ℝ} {t : ℝ} (ht : t ∈ T) (hn : t ≠ 0) (ha : ∃ a, 0 < (p a).rest)
    (E C : Finset ι) (S R : Finset V) (edges : ∀ i, i ∈ E ↔ G.untouched p i)
    (sub : C ⊆ E) (cuts : ∀ i ∈ E \ C, ∃ S : Finset V, (∑ v ∈ S, G.s v i) ≠ 0 ∧
      ∀ j ∈ E \ C, j ≠ i → (∑ v ∈ S, G.s v j) = 0)
    (reach : (G.stars p ht hn ha).Reaches (E \ C) R S) :
    finrank ℝ (laplaceStress J (quiet (Stretch.stiffness J p) (Stretch.test J p) T)) ≤
      E.card + R.card - S.card := by
  apply (G.stars p ht hn ha).cycle_rank E C S R sub _ reach
  intro i hi hc
  obtain ⟨u,hu,hj⟩ := cuts i (Finset.mem_sdiff.mpr ⟨(edges i).mpr hi,hc⟩)
  exact ⟨u,hu,fun j he hk => hj j (Finset.mem_sdiff.mpr ⟨(edges j).mpr he,hk⟩)⟩

assert_kernel_only cycle_rank
end Bipartite

end TetraStereo.Engine.RingSaddle.Passage
end
