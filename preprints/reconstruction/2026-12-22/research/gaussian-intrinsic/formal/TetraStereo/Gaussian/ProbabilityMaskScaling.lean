import TetraStereo.Gaussian.ProbabilityMaskContent
import TetraStereo.Gaussian.ProbabilityMaskBalance

/-!
# Graviterra — exact rank inside any predicate stable under prefix operations

The proportion depends only on the moving set of rows. Its value on
the whole unary space gives its value on every finite-arity predicate.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter ScalarTable
open scoped Topology

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → Space (gaussian I u hu))} {Q : Set (K → Space (gaussian I u hu))}
  {A : Region}
  (hp : (ambient (gaussian I u hu)).alg.has P) (s : stable I u hu P)
  (hq : (ambient (gaussian I u hu)).alg.has Q) (t : stable I u hu Q)
local notation "S" => gaussian I u hu
local notation "π₀" => proj I u hu

include hp s hq t in
theorem twice (h : ∀ᶠ n in u, (A n).card ≤ (A n)ᶜ.card) :
    ∃ B, content P B = 2 * content P A ∧ content Q B = 2 * content Q A := by
  let C : Region := fun n => if (A n).card ≤ (A n)ᶜ.card then A n else ∅
  have e : ∀ᶠ n in u, C n = A n := h.mono (fun n b => if_pos b)
  have d (n) : (C n).card ≤ (C n)ᶜ.card := by
    unfold C
    split
    · assumption
    simp
  choose F dis eq using fun n => duplicate (d n)
  refine ⟨fun n => C n ∪ F n,?_,?_⟩
  · rw [add hp s dis,← symmetric hp s eq,agree_content P e,two_mul]
  rw [add hq t dis,← symmetric hq t eq,agree_content Q e,two_mul]

include hp s hq t in
theorem normalize (one : rank Q = 1) (A : Region) : content P A = content Q A * rank P := by
  refine balance (nonneg (ranks _) hp) (bounded hp) (fun B => ?_) ?_ A
  · simpa only [one] using bounded hq B
  intro B
  have d : (∀ᶠ n in u, (B n).card ≤ (B n)ᶜ.card) ∨ (∀ᶠ n in u, (B n)ᶜ.card ≤ (B n).card) :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  rcases d with h|h
  · obtain ⟨C,a,b⟩ := twice hp s hq t h
    exact ⟨C,Or.inl ⟨a,b⟩⟩
  obtain ⟨C,a,b⟩ := twice hp s hq t (A := fun n => (B n)ᶜ) (by simpa using h)
  refine ⟨C,Or.inr ⟨?_,?_⟩⟩
  · rw [a,complement hp s]
    rfl
  rw [b,complement hq t,one]

theorem base (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (A : Region) :
    content (univ : Set (Unit → Space (gaussian I u hu))) A =
      weight (Set.range (proj I u hu A)) := by
  unfold content weight
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨v,_,rfl⟩
    exact ⟨v (),rfl⟩
  rintro v ⟨x,h⟩
  exact ⟨fun _ => x,mem_univ _,funext fun _ => h⟩

include hp s in
theorem scaled (A : Region) : content P A = weight (Set.range (π₀ A)) * rank P := by
  rw [← base]
  refine normalize hp s (ambient S).alg.full (fun _ _ _ => mem_univ _) ?_ A
  have a : rank (univ : Set (Unit → Space S)) = Fintype.card Unit := (ranks S).whole
  simpa using a

include hp s in
theorem limit {a : ℝ} (e : Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) (along S) (𝓝 a)) :
    content P A = a * rank P := by
  rw [scaled hp s]
  exact congrArg (· * rank P) (tendsto_nhds_unique (operation_rank I u hu A) e)

#print axioms twice
#print axioms normalize
#print axioms base
#print axioms scaled
#print axioms limit

end Graviterra.ProbabilityMask
end
