import TetraStereo.Gaussian.Indicator
import TetraStereo.Gaussian.Separator

/-! Comparable pairs on disjoint coordinates of energies c² and e². -/
noncomputable section
open MeasureTheory Set
namespace Gaussian.Indicator
variable {L : Type*} [Lattice L] {d : L → ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] [NoAtoms μ]
  {A U V H : ℝ → L} {c e : ℝ}

def Gram (d : L → ℝ) (μ : Measure ℝ) (A B : ℝ → L) (r s t : ℝ) : Prop :=
  ∀ x y, dot x x = r → dot y y = s → dot x y = t → Law d μ x y A B

structure Comparable (d : L → ℝ) (μ : Measure ℝ) (A U V H : ℝ → L) (c e : ℝ) : Prop where
  left : Gram d μ A H 1 (c^2 + e^2) c
  right : Gram d μ U H 1 (c^2 + e^2) e
  mixed : Gram d μ A V 1 1 0

theorem reverse_cut (g : Gram d μ U V 1 1 (-1)) (b : ℝ) :
    d (U b ⊓ V (-b)) = 0 := by
  have h := g (1,0) (-1,0) (by norm_num [dot]) (by norm_num [dot]) (by norm_num [dot])
  have evt : event (1,0) b ∩ event (-1,0) (-b) = ({b} : Set ℝ) ×ˢ univ := by
    ext z; simp [event,dot]; exact ⟨fun k => le_antisymm k.2 k.1,fun k => ⟨k.ge,k.le⟩⟩
  rw [h.both,evt,measureReal_prod_prod]
  simp [Measure.real]

theorem Comparable.frame (g : Comparable d μ A U V H c e)
    (hc : 0 < c) (he : 0 < e) (a b : ℝ) :
    Separator.Law d μ (A a) (U b) (V (-b)) := by
  have hw : dot (c,e) (c,e) = c^2 + e^2 := by simp [dot,sq]
  have l := g.left (1,0) (c,e) (by norm_num [dot]) hw (by simp [dot])
  have r := g.right (0,1) (c,e) (by norm_num [dot]) hw (by simp [dot])
  have m := g.mixed (1,0) (0,-1) (by norm_num [dot]) (by norm_num [dot]) (by norm_num [dot])
  have x : event (1,0) a = Separator.X a := by ext z; simp [event,dot,Separator.X]
  have y : event (0,1) b = Separator.Y b := by ext z; simp [event,dot,Separator.Y]
  have n : event (1,0) a ∩ event (0,-1) (-b) = Ici a ×ˢ Iic b := by
    ext z; simp [event,dot]
  refine ⟨H (c*a+e*b),a,b,c,e,hc,he,?_,?_,l.two _,?_,?_,?_⟩
  · rw [l.one,x,Separator.X,measureReal_prod_prod,probReal_univ,mul_one]
  · rw [r.one,y,Separator.Y,measureReal_prod_prod,probReal_univ,one_mul]
  · rw [l.both,x]; rfl
  · rw [r.both,y]; rfl
  · rw [m.both,n,measureReal_prod_prod,measureReal_prod_prod,compl_Ici,
      measureReal_congr (μ := μ) Iio_ae_eq_Iic]
#print axioms reverse_cut
#print axioms Comparable.frame
end Gaussian.Indicator
