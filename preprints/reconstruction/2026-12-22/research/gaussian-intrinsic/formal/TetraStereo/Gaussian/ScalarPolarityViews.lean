import TetraStereo.Gaussian.ScalarPolarityCurves
import TetraStereo.Gaussian.ScalarFrameTransfer

/-!
# Graviterra — polarity of the interval of intermediate diagrams

A uniform real test belongs to the countably generated shared diagram.
Its opposite is still uniform. Thus the annihilator sends the interval
between shared and full observations to itself, even when an intervening
diagram is not individually closed under the polarity.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Function Hat Shear ScalarTerms ScalarTable ScalarIteration ScalarIteration.Negative

variable {I : Type} [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)]

theorem shared_real (B : (n : ℕ) → Frame (depth n)) (p : ℕ → Shear.Test) :
    (Fold.shared u hu I).has (hat (testLabel (fun n (_ : I) => B n)
      (fun n _ => p n) Unit u hu)) := by
  let P := testLabel (fun n (_ : I) => B n) (fun n _ => p n) Unit u hu
  have h : (Fold.shared u hu I).has (hat (Fold.stageCopy P)) := by
    rw [Fold.hat_copy]
    exact Fold.reduce u hu (has_test u hu _ _)
  have a := (Fold.shared u hu I).pull Prod.fst h
  convert a using 1
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨fun n w j => f n w j.1,fun n w i j _ => hf n w j i,rfl⟩
  rintro ⟨f,hf,e⟩
  let i := Classical.arbitrary I
  exact ⟨fun n w j => f n w (j,i),fun n w j d => hf n w d j i,
    funext fun j => congrFun e (j,i)⟩

theorem shared_polar (a : Fold.Prototype) :
    (Fold.shared u hu I).has (perp (form I u hu)
      (hat (testLabel (Fold.sensorsB I a) (Fold.sensorsP I a) Unit u hu))) := by
  rw [polar_test]
  exact shared_real u hu (I := I)
    (fun n => dualFrame (Shear.liftFrame n a.1))
    (fun n => (reverse_frame (Shear.rational a.2) (Nat.succ_pos n) (slots n)).choose)

variable {u hu} {D : Old (V I u hu)} (s : Fold.View D)

abbrev oppositeView :=
  opposite s.arithmetic (perfect I u hu) (reverse_perfect I u hu) s.linear

theorem viewed : Fold.View (oppositeView s) := by
  have a := ScalarIteration.Negative.linear s.arithmetic (perfect I u hu)
    (reverse_perfect I u hu) s.linear
  have c : ScalarGenerated.Closed (ambient (model I u hu)) (oppositeView s) :=
    ScalarIteration.Negative.closed s.arithmetic (perfect I u hu)
      (reverse_perfect I u hu) s.linear s.closed
  refine ⟨⟨?_,a,c⟩,?_⟩
  · intro K _ P hp
    obtain ⟨Q,hq,rfl⟩ := ScalarIteration.Negative.witness hp
    exact observed_reflect I u hu (s.sub hq)
  intro K _ P hp
  refine (Fold.raw u hu I).minimal a c ?_ hp
  rintro _ ⟨d,rfl⟩
  have n : Named (hat (testLabel (Fold.sensorsB I d) (Fold.sensorsP I d) Unit u hu)) := ⟨_,rfl⟩
  change (oppositeView s).has (hat (testLabel (Fold.sensorsB I d) (Fold.sensorsP I d) Unit u hu))
  rw [← double (reverse_perfect I u hu) (perfect I u hu) n]
  apply forward s.arithmetic (perfect I u hu) (reverse_perfect I u hu) s.linear
  rw [polar]
  exact s.above (shared_polar u hu d)

theorem shared_reflect :
    Reflect (form I u hu) (Fold.shared u hu I) (Fold.shared u hu I) := by
  intro J _ P hp
  have t : Fold.View (Fold.shared u hu I) := Fold.shared_view
  rw [← polar]
  exact backward t.arithmetic (perfect I u hu) (reverse_perfect I u hu) t.linear
    ((viewed t).above hp)

variable {X Y : V I u hu →+ V I u hu}
  (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
  (keep : Preserves (observed I u hu) X)
  (hy : (ambient (model I u hu)).alg.has (ScalarTerms.graph Y))
  (h : Adjoint (form I u hu) X Y)

include keep h in
theorem kept_adjoint : Preserves (observed I u hu) Y := by
  refine ScalarIteration.Negative.preserve Fold.full_view.arithmetic
    (perfect I u hu) (reverse_perfect I u hu) ?_ h keep
  intro K _ P hp
  rw [polar]
  exact observed_reflect I u hu hp

include s hx keep hy h in
theorem view_law : rowCurve D X = History.curve D Y := by
  have k : Preserves (observed I u hu) Y := kept_adjoint keep h
  rw [row_eq_opposite s.arithmetic s.closed s.linear hx (s.keeps keep)
    (perfect I u hu) (reverse_perfect I u hu) hy h,s.curve_eq hy k]
  exact (viewed s).curve_eq hy k

#print axioms shared_real
#print axioms shared_polar
#print axioms viewed
#print axioms shared_reflect
#print axioms kept_adjoint
#print axioms view_law

end Graviterra.Gaussian.Polarity
end
