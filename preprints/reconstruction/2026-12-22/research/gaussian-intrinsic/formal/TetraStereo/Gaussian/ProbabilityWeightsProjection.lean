import TetraStereo.Gaussian.ProbabilityWeightsMetric

/-!
# Graviterra — approximation by an arbitrary old total operator

The actual rank distance to an old total map depends only on its two
ordinary eigenspace ranks. The two formulas below separate the loss
from choosing the less frequent eigenvalue and the loss from the
complement of the sum of the eigenspaces.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear ScalarTable ScalarTerms
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} {a b c d : ℝ}
  {D : Old (Space (gaussian I u hu))} {X Y : AddMonoid.End (Space (gaussian I u hu))}

local notation "S" => gaussian I u hu
local notation "W" => Space S
local notation "𝟙" => AddMonoidHom.id W
local notation "𝟚" => Gaussian.Cycle.twice W
local notation "U₀" => shear I u hu
open Gaussian.Cycle (src dst equation_zero equations)

section
variable {R : Hat.System} (F Z : Space R →+ Space R)

theorem coincide_symm : coincide F Z = coincide Z F := Set.ext fun _ => eq_comm

theorem fixed_score :
    score (ranked R) (ScalarTerms.graph F) src dst src Z = rank (coincide F Z) :=
  congrArg rank (equations (X := F) (Y := Z))

theorem coincide_full (p : (ambient R).alg.has (coincide F Z)) :
    rank (coincide F Z) = 1 ↔ Z = F := by
  have full : rank (univ : Set (Unit → Space R)) = 1 := (ranks R).whole.trans (by simp)
  constructor
  · intro h
    have eq : coincide F Z = univ := by
      by_contra ne
      have lt : rank (coincide F Z) < rank (univ : Set (Unit → Space R)) :=
        (ranks R).strict p (ambient R).alg.full (subset_univ _) ne
      exact lt.ne (h.trans full.symm)
    apply AddMonoidHom.ext
    intro v
    exact (show F v = Z v from eq.symm.subset (mem_univ (fun _ : Unit => v))).symm
  intro h
  rw [h,show coincide F F = univ from eq_univ_of_forall (fun _ => rfl)]
  exact full

theorem distance_coincide (hf : (ambient R).alg.has (ScalarTerms.graph F))
    (hz : (ambient R).alg.has (ScalarTerms.graph Z)) :
    distance F Z = 1 - rank (coincide F Z) :=
  equalizer hf hz
end


variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s
include x

theorem Weighted.ordinary : distance 𝟙 X = 1-a ∧ distance 𝟚 X = 1-b := by
  obtain ⟨p,q⟩ := x.eigenranks s
  have hi : (ambient S).alg.has (ScalarTerms.graph 𝟙) := (ambient S).alg.diag
  have ht := s.ctx.inside (Gaussian.Cycle.twice_old s.linear)
  rw [distance_coincide _ _ hi x.graph,distance_coincide _ _ ht x.graph,p,q]
  exact ⟨rfl,rfl⟩

variable {F : AddMonoid.End W} (hf : D.has (ScalarTerms.graph F))
include hf

theorem Weighted.to_old :
    distance F X = 1 - (a * rank (coincide 𝟙 F) + b * rank (coincide 𝟚 F)) := by
  have h := x hf src dst src
  rw [equation_zero (selected_separation s hf),mul_zero,add_zero,
    fixed_score,fixed_score,fixed_score,coincide_symm F 𝟙,coincide_symm F 𝟚] at h
  rw [distance_coincide _ _ (s.ctx.inside hf) x.graph,h]

theorem Weighted.excess :
    let p := rank (coincide 𝟙 F)
    let q := rank (coincide 𝟚 F)
    (distance F X - (1-a) = (a-b)*(1-p) + b*(1-p-q)) ∧
    (distance F X - (1-b) = (b-a)*(1-q) + a*(1-p-q)) := by
  dsimp only
  rw [x.to_old s hf]
  constructor <;> ring

omit x in
theorem old_parts :
    (ambient S).alg.has (coincide 𝟙 F) ∧ (ambient S).alg.has (coincide 𝟚 F) ∧
      0 ≤ 1 - rank (coincide 𝟙 F) - rank (coincide 𝟚 F) := by
  have p : (ambient S).alg.has (coincide 𝟙 F) :=
    coincide_has (ambient S).alg.diag (s.ctx.inside hf)
  have q := coincide_has (s.ctx.inside (Gaussian.Cycle.twice_old s.linear)) (s.ctx.inside hf)
  have h : rank (plus (coincide 𝟙 F) (coincide 𝟚 F)) ≤ (Fintype.card Unit : ℝ) :=
    bound (ranks S) (plus_has (ranks S) p q)
  rw [eigen_sum p q,Fintype.card_unit,Nat.cast_one] at h
  exact ⟨p,q,by linarith only [h]⟩

theorem Weighted.stability :
    (a-b)*distance 𝟙 F ≤ distance F X - (1-a) ∧
    (b-a)*distance 𝟚 F ≤ distance F X - (1-b) := by
  have p := (old_parts s hf).2.2
  obtain ⟨h,k,_⟩ := x.triangle s
  obtain ⟨u,v⟩ := x.excess s hf
  have hi : (ambient S).alg.has (ScalarTerms.graph 𝟙) := (ambient S).alg.diag
  have ht := s.ctx.inside (Gaussian.Cycle.twice_old s.linear)
  rw [distance_coincide _ _ hi (s.ctx.inside hf),distance_coincide _ _ ht (s.ctx.inside hf),u,v]
  exact ⟨le_add_of_nonneg_right (mul_nonneg k p),le_add_of_nonneg_right (mul_nonneg h p)⟩

#print axioms fixed_score
#print axioms coincide_full
#print axioms distance_coincide
#print axioms Weighted.ordinary
#print axioms Weighted.to_old
#print axioms Weighted.excess
#print axioms old_parts
#print axioms Weighted.stability

end Graviterra.ProbabilityMask
