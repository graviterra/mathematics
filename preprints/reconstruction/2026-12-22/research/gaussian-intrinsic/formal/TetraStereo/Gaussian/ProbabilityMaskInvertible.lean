import TetraStereo.Gaussian.ProbabilityMaskMix

/-!
# Graviterra — the operator on a moving partition is invertible

Bijectivity of the three actions suffices. In each part both the
equation and its solutions restrict using the corresponding projection.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {A B C : Region}
  {X Y Z : AddMonoid.End (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "π₀" => proj I u hu

theorem projections (A B : Region) : Commute (π₀ A) (π₀ B) := by
  change π₀ A * π₀ B = π₀ B * π₀ A
  rw [proj,proj,operation_mul,operation_mul]
  congr 1
  funext n p
  by_cases a : p ∈ A n <;> by_cases b : p ∈ B n <;> simp [MatrixSlots.select,a,b]

theorem uniform.commutes (x : uniform X) (A : Region) : Commute X (π₀ A) := x _

private theorem combine {R : Type} [Ring R] {f g h p q r t : R}
    (x : Commute f t) (y : Commute g t) (z : Commute h t)
    (a : Commute p t) (b : Commute q t) (c : Commute r t) :
    Commute (f*p + g*q + h*r) t :=
  ((x.mul_left a).add_left (y.mul_left b)).add_left (z.mul_left c)

variable (x : uniform X) (y : uniform Y) (z : uniform Z)
include x y z

theorem diagonal (A B C : Region) : Commute (mix A B X Y Z) (π₀ C) :=
  @combine (AddMonoid.End (Space S)) _ X Y Z (π₀ A) (π₀ B) (π₀ (rest A B)) (π₀ C)
    (x.commutes C) (y.commutes C) (z.commutes C)
    (projections A C) (projections B C) (projections (rest A B) C)

variable (d : ∀ n, Disjoint (A n) (B n))
include d

omit x y z in
theorem recover (v : Space S) : π₀ A v + π₀ B v + π₀ (rest A B) v = v :=
  DFunLike.congr_fun (total I u hu d) v

local notation "M" => mix A B X Y Z

theorem bijective (hx : Bijective X) (hy : Bijective Y) (hz : Bijective Z) :
    Bijective (mix A B X Y Z) := by
  constructor
  · intro v w e
    have step {T : AddMonoid.End (Space S)} (h : Injective T) (C : Region)
        (c : M * π₀ C = T * π₀ C) : π₀ C v = π₀ C w := by
      apply h
      have f := (diagonal x y z A B C).eq.symm.trans c
      exact (DFunLike.congr_fun f v).symm.trans
        ((congrArg (π₀ C) e).trans (DFunLike.congr_fun f w))
    refine (recover d v).symm.trans (Eq.trans ?_ (recover d w))
    rw [step hx.1 A (restrict_left d X Y Z),step hy.1 B (restrict_middle d X Y Z),
      step hz.1 (rest A B) (restrict_right A B X Y Z)]
  intro v
  obtain ⟨r,hr⟩ := hx.2 v
  obtain ⟨s,hs⟩ := hy.2 v
  obtain ⟨t,ht⟩ := hz.2 v
  refine ⟨π₀ A r + π₀ B s + π₀ (rest A B) t,?_⟩
  have a := (restrict_left d X Y Z).trans (x.commutes A).eq
  have b := (restrict_middle d X Y Z).trans (y.commutes B).eq
  have c := (restrict_right A B X Y Z).trans (z.commutes (rest A B)).eq
  rw [map_add,map_add]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    ((DFunLike.congr_fun a r).trans (congrArg (π₀ A) hr))
    ((DFunLike.congr_fun b s).trans (congrArg (π₀ B) hs)))
    ((DFunLike.congr_fun c t).trans (congrArg (π₀ (rest A B)) ht))).trans (recover d v)

#print axioms projections
#print axioms uniform.commutes
#print axioms diagonal
#print axioms recover
#print axioms bijective

end Graviterra.ProbabilityMask
end
