import TetraStereo.Gaussian.ScalarMatrixRules
import TetraStereo.Gaussian.ScalarSeparation

/-!
# Graviterra — transposing a projected experiment

Project an old relation to its three named blocks and change the sign of
the input block. For the annihilator of this relation, imposing the adjoint
equation realizes the annihilator of the joint residual and readout.
This calculation needs no positivity, symmetry or reflexivity of the pairing.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function ScalarTerms ScalarTable
variable {V W G I J K : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup G]

abbrev Ports (J K : Type) := J ⊕ J ⊕ K

def entry (j : J) : Ports J K := .inl j
def exit (j : J) : Ports J K := .inr (.inl j)
def sensor (k : K) : Ports J K := .inr (.inr k)
def visible : J ⊕ K → Ports J K := Sum.elim entry sensor

def assemble (a b : J → V) (c : K → V) : Ports J K → V :=
  Sum.elim a (Sum.elim b c)

def pair (f : (I → V) → (J → V)) (g : (I → V) → (K → V)) (u : I → V) :=
  Sum.elim (f u) (g u)

variable [Fintype I] [Fintype J] [Fintype K] {D : Old V}

theorem pair_has {f : (I → V) → (J → V)} {g : (I → V) → (K → V)}
    (hf : D.has (plot f)) (hg : D.has (plot g)) : D.has (plot (pair f g)) := by
  let a : I ⊕ J → I ⊕ (J ⊕ K) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let b : I ⊕ K → I ⊕ (J ⊕ K) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  convert D.cap (D.pull a hf) (D.pull b hg) using 1
  ext v
  change v ∘ Sum.inr = pair f g (v ∘ Sum.inl) ↔
    v ∘ Sum.inr ∘ Sum.inl = f (v ∘ Sum.inl) ∧ v ∘ Sum.inr ∘ Sum.inr = g (v ∘ Sum.inl)
  constructor
  · exact fun h => ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩
  rintro ⟨x,y⟩
  funext j
  cases j with
  | inl j => exact congrFun x j
  | inr k => exact congrFun y k

variable (i o : J → I) (k : K → I)

def ports (u : I → V) := assemble (select o u) (-select i u) (select k u)

theorem ports_old [Module ℚ V] (l : WithLinear D ℚ) {P : Set (I → V)}
    (hp : D.has P) : D.has (ports i o k '' P) := by
  let F : V →+ V := -AddMonoidHom.id V
  have neg : D.has (ScalarTerms.graph F) := by
    convert l.scalar (-1) using 1
    ext v
    change -v false = v true ↔ (-1 : ℚ) • v false = v true
    rw [neg_one_smul]
  have h := pair_has (select_has D o) (pair_has (map_has neg i) (select_has D k))
  exact ScalarMatrixRules.map_image h hp

def perp (b : V →+ W →+ G) (P : Set (I → V)) : Set (I → W) :=
  {w | ∀ u ∈ P, ∑ j, b (u j) (w j) = 0}

def Adjoint (b : V →+ W →+ G) (X : V →+ V) (Y : W →+ W) :=
  ∀ u w, b (X u) w = b u (Y w)

def transpose (b : V →+ W →+ G) (P : Set (I → V)) :=
  perp b (ports i o k '' P)

variable {b : V →+ W →+ G} {X : V →+ V} {Y : W →+ W} {P : Set (I → V)}

omit [Fintype I] in
theorem vertical (z : J → W) (hz : z ∈ perp b (select i '' P)) :
    assemble 0 z 0 ∈ transpose i o k b P := by
  rintro _ ⟨u,hu,rfl⟩
  have h := hz _ ⟨u,hu,rfl⟩
  simp only [Fintype.sum_sum_type,ports,assemble,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    Pi.neg_apply,map_neg,AddMonoidHom.neg_apply,_root_.map_zero,Finset.sum_const_zero,Finset.sum_neg_distrib,
    h,neg_zero,add_zero]

omit [Fintype I] in
theorem evaluate (h : Adjoint b X Y) (u : I → V) (w : Ports J K → W)
    (eq : residual entry exit Y w = 0) :
    (∑ j, b (ports i o k u j) (w j)) =
    ∑ j, b (pair (residual i o X) (select k) u j) (select visible w j) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have e (j : J) : w (.inr (.inl j)) = Y (w (.inl j)) := (res_zero _ _ _ _).mp eq j
  change (∑ j, b (u (o j)) (w (.inl j))) +
      ((∑ j, b (-u (i j)) (w (.inr (.inl j)))) + ∑ j, b (u (k j)) (w (.inr (.inr j)))) =
    (∑ j, b (u (o j) - X (u (i j))) (w (.inl j))) + ∑ j, b (u (k j)) (w (.inr (.inr j)))
  unfold Adjoint at h
  simp only [e,map_neg,map_sub,AddMonoidHom.neg_apply,AddMonoidHom.sub_apply,h,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  rw [sub_eq_add_neg,add_assoc]

omit [Fintype I] in
theorem projected_pair (h : Adjoint b X Y) :
    select visible '' part (residual entry exit Y) (transpose i o k b P) =
    perp b (pair (residual i o X) (select k) '' P) := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨u,hu,rfl⟩
    exact (evaluate i o k h u w hw.2).symm.trans (hw.1 _ ⟨u,hu,rfl⟩)
  intro y hy
  let w := assemble (y ∘ Sum.inl) (Y ∘ y ∘ Sum.inl) (y ∘ Sum.inr)
  have eq : residual entry exit Y w = 0 := (res_zero _ _ _ _).mpr fun _ => rfl
  have r : select visible w = y := by funext j; cases j <;> rfl
  refine ⟨w,⟨?_,eq⟩,r⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [evaluate i o k h u w eq,r]
  exact hy _ ⟨u,hu,rfl⟩

omit [Fintype I] in
theorem projected_hidden (h : Adjoint b X Y) :
    select entry '' part (residual entry exit Y) (part (select sensor) (transpose i o k b P)) =
    perp b (residual i o X '' P) := by
  have test (u : I → V) (w : Ports J K → W)
      (eq : residual entry exit Y w = 0) (e : select sensor w = 0) :
      (∑ j, b (ports i o k u j) (w j)) = ∑ j, b (residual i o X u j) (select entry w j) := by
    rw [evaluate i o k h u w eq,Fintype.sum_sum_type]
    change (∑ j, b (residual i o X u j) (select entry w j)) +
      (∑ j, b (select k u j) (select sensor w j)) = _
    simp only [e,Pi.zero_apply,_root_.map_zero,Finset.sum_const_zero,add_zero]
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨u,hu,rfl⟩
    exact (test u w hw.2 hw.1.2).symm.trans (hw.1.1 _ ⟨u,hu,rfl⟩)
  intro y hy
  let w := assemble y (Y ∘ y) (0 : K → W)
  have eq : residual entry exit Y w = 0 := (res_zero _ _ _ _).mpr fun _ => rfl
  refine ⟨w,⟨⟨?_,rfl⟩,eq⟩,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [test u w eq rfl]
  exact hy _ ⟨u,hu,rfl⟩

omit [Fintype J] [Fintype K] in
theorem unique {w : Ports J K → W} (eq : residual entry exit Y w = 0)
    (entry_zero : select entry w = 0) (sensor_zero : select sensor w = 0) : w = 0 := by
  funext j
  rcases j with j|j|k
  · exact congrFun entry_zero j
  · exact ((res_zero _ _ _ _).mp eq j).trans
      ((congrArg Y (congrFun entry_zero j)).trans Y.map_zero)
  exact congrFun sensor_zero k

#print axioms pair_has
#print axioms ports_old
#print axioms vertical
#print axioms evaluate
#print axioms projected_pair
#print axioms projected_hidden
#print axioms unique

end Graviterra.ScalarIteration.Negative
end
