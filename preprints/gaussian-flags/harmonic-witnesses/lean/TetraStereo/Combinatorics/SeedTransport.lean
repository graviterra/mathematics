import TetraStereo.Combinatorics.SeedMedian
import TetraStereo.Combinatorics.AlphabetPlacement

/-! Every placement in the signed program transports supported labels.
This includes negative pairings and uses preservation of the complement. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection AlphabetPlacement
noncomputable section
variable {s t : Finset ℕ} {g : Perm} {l : Label}

lemma sendsOf (a : ∀ x y, agrees s x y ↔ agrees t (g.val x) (g.val y))
    (b : ∀ x y, outside s x y ↔ outside t (g.val x) (g.val y)) :
    ∃ e : Cube s ≃ Cube t, Sends e g := by
  have eq (s : Finset ℕ) (x y : World) : agrees s x y ↔ restrict s x = restrict s y :=
    ⟨fun h => funext fun i => h i i.property,fun h i hi => congrFun h ⟨i,hi⟩⟩
  simp_rw [eq] at a
  let f := fun u : Cube s => restrict t (g.val (splice s u (fun _ => false)))
  have e (x : World) : restrict t (g.val x) = f (restrict s x) :=
    (a _ _).mp (restrict_splice _ _).symm
  have inj : Function.Injective f := by
    intro x y h
    simpa only [restrict_splice] using (a (splice s x (fun _ => false))
      (splice s y (fun _ => false))).mpr h
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := g.val.surjective (splice t y (fun _ => false))
    exact ⟨restrict s x,by rw [← e,hx,restrict_splice]⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,e,b⟩

lemma sendSupport (a : ∀ x y, agrees s x y ↔ agrees t (g.val x) (g.val y))
    (b : ∀ x y, outside s x y ↔ outside t (g.val x) (g.val y)) (h : Supported s l) :
    Supported t (rename g l) := by
  obtain ⟨e,he⟩ := sendsOf a b
  have c := Fintype.card_congr e
  simp only [Cube,Fintype.card_fun,Fintype.card_bool] at c
  exact he.supported (Fintype.equivOfCardEq (Nat.pow_right_injective (by decide : 2 ≤ 2) c)) h

variable {R : ℕ → Rules} {μ : Bool → MeasureTheory.Measure ℝ}
  [∀ s, MeasureTheory.IsProbabilityMeasure (μ s)]

lemma axisOrigin (l : Label) (g : Perm) :
    ∃ (k : Perm) (j : ℕ), (fun p => Term.gen (rename g (relevel l p))) = cut k j l.sign := by
  obtain ⟨i,u,hl⟩ := present l
  refine ⟨g*u,i,?_⟩
  funext p
  rw [cut,rename_mul,Equiv.Perm.mul_apply]
  have part := congrArg Label.partition hl
  have e : relevel l p = rename u (mark i l.sign p) :=
    Label.ext rfl rfl part
  rw [e]

def Rows.copies (h : Rows R μ) (P : Placement)
    (own : Supported (P.source (P.block l)) l) (i : ℕ) :
    Axes (R i) (rowLaw (μ l.sign) i) (P.axis l) where
  ind := h.boxes i
  supp j := P.target ⟨P.block l,j⟩
  dis := fun _ _ ne => P.fresh (fun e => ne (by simpa using e))
  owns := fun j p => sendSupport (P.input ⟨P.block l,j⟩) (P.rest _) (supported_axis own p)
  nest := by
    intro j
    obtain ⟨k,u,e⟩ := axisOrigin l (P.send ⟨P.block l,j⟩)
    rw [show P.axis l j = cut k u l.sign from e]
    exact h.nested i k u l.sign
  mass := by
    intro j
    obtain ⟨k,u,e⟩ := axisOrigin l (P.send ⟨P.block l,j⟩)
    rw [show P.axis l j = cut k u l.sign from e]
    exact h.marginal i k u l.sign

#print axioms sendSupport
#print axioms Rows.copies
end
end Graviterra.Seed
