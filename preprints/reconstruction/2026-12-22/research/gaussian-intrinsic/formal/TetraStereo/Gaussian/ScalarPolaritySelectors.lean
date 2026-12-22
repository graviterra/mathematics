import TetraStereo.Gaussian.ScalarPolarityCuts
import TetraStereo.Gaussian.ScalarNegativeAdjoint

/-!
# Graviterra — polarity of all frame selectors

The transpose of a selector that repeats inputs need not be a selector.
Each nonzero entry transposes to a partial selector and their finite
sum is available by rational equations in the old language.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Set Shear Hat ScalarTerms ScalarWitness ScalarIteration.Negative

variable {I : Type}

open scoped Classical in
def piece (e : Selector I) (i : I) : Selector I :=
  fun j => if e i = some j then some i else none

variable [Fintype I] [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem piece_eq (e : Selector I) (n : ℕ) (x y : Alphabet I n) (i : I) :
    basic (depth n) (slots n) ((e i).elim 0 x) (y i) =
      alphabet I n x (frameStage u hu (piece e i) n y) := by
  classical
  change _ = ∑ j, basic (depth n) (slots n) (x j) ((piece e i j).elim 0 y)
  cases a : e i with
  | none => simp [piece,a]
  | some k =>
    rw [Finset.sum_eq_single k]
    · simp [piece,a]
    · intro j _ h
      simp [piece,a,h.symm]
    simp

theorem selector_adjoint (e : Selector I) (x y : V I u hu) :
    form I u hu (frame u hu e x) y = form I u hu x (∑ i, frame u hu (piece e i) y) := by
  obtain ⟨f,rfl⟩ := onto (model I u hu) x
  obtain ⟨g,rfl⟩ := onto (model I u hu) y
  rw [map_sum]
  unfold form frame
  simp only [liftEnd_apply,Grid.realize_apply]
  let r (i : I) := Grid.raw (stages I u hu) f
    (fun n a => frameStage u hu (piece e i) n (g n a))
  refine Eq.trans ?_ (map_sum (Grid.quotient _ _ _) r Finset.univ)
  apply congrArg
  funext n a b
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => piece_eq u hu e n (f n a) (g n b) i

theorem graph_polar (e : Selector I) (v : Bool → V I u hu) :
    v ∈ perp (form I u hu) (ScalarTerms.graph (frame u hu e)) ↔
      -(∑ i, frame u hu (piece e i) (v true)) = v false := by
  let z := ∑ i, frame u hu (piece e i) (v true)
  have t (w : Bool → V I u hu) (hw : w ∈ ScalarTerms.graph (frame u hu e)) :
      (∑ j, form I u hu (w j) (v j)) = form I u hu (w false) (z + v false) := by
    change frame u hu e (w false) = w true at hw
    rw [Fintype.sum_bool,← hw,selector_adjoint u hu e _ _,map_add]
  change _ ↔ -z = v false
  rw [neg_eq_iff_add_eq_zero]
  constructor
  · intro h
    apply separating (perfect I u hu)
    intro x
    let w := ScalarLift.pair x (frame u hu e x)
    exact (t w rfl).symm.trans (h w rfl)
  intro a w hw
  rw [t w hw,a,_root_.map_zero]

theorem old_negative_sum {J W : Type} [Fintype J] [AddCommGroup W] [Module ℚ W]
    {D : Old W} (l : WithLinear D ℚ) (C : J → W → W)
    (hc : ∀ i, D.has (ScalarTerms.graph (C i))) :
    D.has {v : Bool → W | -(∑ i, C i (v true)) = v false} := by
  let s (i : J) : Bool → Bool ⊕ J := ScalarLift.pair (.inl true) (.inr i)
  let r : Option J → Bool ⊕ J := plug Sum.inr (.inl false)
  have all := D.all (fun i : J => {v : Bool ⊕ J → W | C i (v (.inl true)) = v (.inr i)})
    (fun i => D.pull (s i) (hc i))
  have forms := D.pull r (ScalarMatrixRules.form_sum l (fun _ : J => (-1 : ℚ)) Finset.univ)
  have h := D.project (I := Bool) (J := J) (D.cap all forms)
  convert h using 1
  ext v
  change -(∑ i, C i (v true)) = v false ↔ ∃ z : J → W,
    (∀ i, C i (v true) = z i) ∧ (∑ i, (-1:ℚ) • z i) = v false
  simp only [neg_one_smul,Finset.sum_neg_distrib]
  constructor
  · exact fun a => ⟨_,fun _ => rfl,a⟩
  rintro ⟨z,hz,a⟩
  exact (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hz i)).trans a

theorem old_polar_frame [Module ℚ (V I u hu)] (e : Selector I) :
    (observed I u hu).has (perp (form I u hu) (ScalarTerms.graph (frame u hu e))) := by
  convert old_negative_sum (contains_observed I u hu).linear
    (fun i => frame u hu (piece e i)) (fun i => has_frame u hu (codes I) (piece e i)) using 1
  exact Set.ext (graph_polar u hu e)

#print axioms old_negative_sum
#print axioms piece_eq
#print axioms selector_adjoint
#print axioms graph_polar
#print axioms old_polar_frame

end Graviterra.Gaussian.Polarity
end
