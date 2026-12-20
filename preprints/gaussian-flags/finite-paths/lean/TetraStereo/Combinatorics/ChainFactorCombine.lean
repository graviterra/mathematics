import TetraStereo.Combinatorics.ChainFactorCommon
import TetraStereo.Combinatorics.ChainFactorReduced

/-! # Intrinsic monotone combinations of comonotone paths

For every pair of outcomes the first differing digit is the same across
the whole family. Every monotone function of the pair losses therefore
comes from a unique uniform path. This is an assertion about partitions
on the original alphabet. It uses no flag realization or metric premise.
-/
namespace Graviterra.ChainFactor
open CubeAdapt
noncomputable section
variable {α : Type} {I : Type*} {P Q : ℝ → Setoid α}

theorem combine [Finite α] [Nonempty α] [Nonempty I] (P : I → ℝ → Setoid α)
    (p : ∀ i, Path (P i)) (c : ∀ i j a b, P i a ≤ P j b ∨ P j b ≤ P i a)
    (F : (I → ℝ) → ℝ) (mono : Monotone F) :
    ∃! R : ℝ → Setoid α, Path R ∧
      ∀ x y, x ≠ y → loss R x y = F (fun j => loss (P j) x y) := by
  obtain ⟨m,d,e,t,_,r,_⟩ := common_family P p c
  let u := fun i => F (fun j => t j i)
  have a : Antitone u := fun _ _ h => mono (fun j => (r j).1 h)
  have eq (x y : α) (ne : x ≠ y) :
      loss (model e u) x y = F (fun j => loss (P j) x y) := by
    obtain ⟨i,b,v⟩ := first_diff ne e
    rw [(model_reads e u).first_time a i b v]
    exact congrArg F (funext fun j => ((r j).2.2.first_time (r j).1 i b v).symm)
  exact ⟨model e u,⟨(model_reads e u).path,eq⟩,fun _ z =>
    ext_loss z.1 (model_reads e u).path (fun x y ne => (z.2 x y ne).trans (eq x y ne).symm)⟩

def SumLaw (P Q R : ℝ → Setoid α) : Prop :=
  Path R ∧ ∀ x y, x ≠ y → loss R x y = loss P x y + loss Q x y

theorem add_chart {m : ℕ} {D : Fin m → Type} {e : α ≃ (∀ i, D i)} {x y : Fin m → ℝ}
    (sx : Antitone x) (sy : Antitone y) (a : Reads P x e) (b : Reads Q y e) :
    SumLaw P Q (model e (x + y)) := by
  have anti : Antitone (x + y) := fun _ _ h => add_le_add (sx h) (sy h)
  refine ⟨(model_reads e _).path,?_⟩
  intro u v ne
  obtain ⟨i,f,g⟩ := first_diff ne e
  rw [(model_reads e _).first_time anti i f g, a.first_time sx i f g,b.first_time sy i f g]
  rfl

theorem add_unique [Finite α] [Nonempty α] (p : Path P) (q : Path Q)
    (c : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    ∃! R : ℝ → Setoid α, SumLaw P Q R := by
  obtain ⟨_,_,e,x,y,_,sx,sy,a,b,_⟩ := common p q c
  have r := add_chart sx sy a b
  exact ⟨model e (x+y),r,fun _ w =>
    ext_loss w.1 r.1 (fun u v ne => (w.2 u v ne).trans (r.2 u v ne).symm)⟩

#print axioms combine
#print axioms add_chart
#print axioms add_unique
end
end Graviterra.ChainFactor
