import TetraStereo.Gaussian.ProbabilityMaskInvertible
import TetraStereo.Gaussian.ScalarColumnScores

/-!
# Graviterra — restriction of experiment kernels to moving sets of rows
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms ScalarChain
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a b : ℝ} {A B C : Region}
  {X Y T : AddMonoid.End (Space (gaussian I u hu))}
  {J K : Type} [Fintype J] [Fintype K] {P : Set (J → Space (gaussian I u hu))}
  (i o : K → J)
local notation "S" => gaussian I u hu
local notation "π₀" => proj I u hu

omit [Fintype J] [Fintype K] in
theorem send (s : ∀ v ∈ P, T ∘ v ∈ P) (g : Y*T = T*X) :
    ∀ v ∈ part (residual i o X) P, T ∘ v ∈ part (residual i o Y) P := by
  intro v hv
  refine ⟨s _ hv.1,(res_zero _ _ _ _).mpr ?_⟩
  exact fun k => (congrArg T ((res_zero _ _ _ _).mp hv.2 k)).trans
    (DFunLike.congr_fun g _).symm

omit [Fintype J] [Fintype K] in
theorem invariant (s : stable I u hu P) (x : uniform X) :
    stable I u hu (part (residual i o X) P) :=
  fun f => send i o (s f) (x f).eq

omit [Fintype J] [Fintype K] in
theorem restrict (s : stable I u hu P) (g : Y*π₀ C = π₀ C*X) :
    cut (π₀ C) (part (residual i o X) P) ⊆ cut (π₀ C) (part (residual i o Y) P) := by
  rintro _ ⟨v,hv,rfl⟩
  have e := inside I u hu (A := C) (B := C) (fun _ => Finset.Subset.refl _)
  exact ⟨_,send i o (T := π₀ C) (s _) g _ hv,funext fun _ => DFunLike.congr_fun e _⟩

omit [Fintype J] [Fintype K] in
theorem replace (s : stable I u hu P) (g : X*π₀ C = Y*π₀ C)
    (x : Commute X (π₀ C)) (y : uniform Y) :
    content (part (residual i o X) P) C = content (part (residual i o Y) P) C :=
  congrArg rank (Subset.antisymm (restrict i o s (g.symm.trans x.eq))
    (restrict i o s (g.trans (y.commutes C).eq)))

theorem remaining (hp : (ambient S).alg.has P) (s : stable I u hu P)
    (d : Partition A B a b) : content P (rest A B) = (1-a-b) * rank P := by
  unfold rest
  rw [complement hp s,add hp s d.dis,d.first.scales hp s,d.second.scales hp s]
  ring

theorem split (hp : (ambient S).alg.has P)
    (s : ∀ C, ∀ v ∈ P, π₀ C ∘ v ∈ P) (d : ∀ n, Disjoint (A n) (B n)) :
    rank P = content P A + content P B + content P (rest A B) := by
  have h {C F : Region} (dis : ∀ n, Disjoint (C n) (F n)) :
      content P (fun n => C n ∪ F n) = content P C + content P F :=
    sum hp (has _ _ _ C) (has _ _ _ _) (s F) (plus _ _ _ dis)
      (inside _ _ _ (fun _ => Finset.subset_union_left))
      (over _ _ _ (fun _ => Finset.subset_union_right)) (outside _ _ _ dis)
  rw [← h d,← h (C := fun n => A n ∪ B n) (F := rest A B) (fun _ => disjoint_compl_right),
    show (fun n => A n ∪ B n ∪ rest A B n) = (fun _ => Finset.univ) from
      funext fun n => Finset.union_compl (A n ∪ B n),content,top,unit]

#print axioms send
#print axioms invariant
#print axioms restrict
#print axioms replace
#print axioms remaining
#print axioms split

end Graviterra.ProbabilityMask
end
