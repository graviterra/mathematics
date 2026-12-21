import TetraStereo.Combinatorics.ProductAny
import TetraStereo.Combinatorics.ProductPadding

/-! # Intrinsic disjoint addition and changes of finite support -/
namespace Graviterra.LossGrid
open CubeAdapt GridMetric Radix Fintype Passage RankForcing RankForcing.Table Join
noncomputable section
variable {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Clock) {T X B : Type} [Fintype T] [Nonempty T] [Fintype X] [Nonempty X]
    [Fintype B] [Nonempty B] (e : T ≃ X × B)
    (u : ∀ k, Fin (c.width k (card T)) ↪ ℕ)

def axes (X B : Type) : Bool → Type
  | false => X
  | true => B

instance axesFinite : ∀ i, Fintype (axes X B i)
  | false => inferInstanceAs (Fintype X)
  | true => inferInstanceAs (Fintype B)

instance axesInhabited : ∀ i, Nonempty (axes X B i)
  | false => inferInstanceAs (Nonempty X)
  | true => inferInstanceAs (Nonempty B)

def separatePair : T ≃ (∀ i, axes X B i) where
  toFun a := Bool.rec (motive := axes X B) (e a).1 (e a).2
  invFun x := e.symm (x false,x true)
  left_inv a := e.symm_apply_apply a
  right_inv x := by
    funext i
    dsimp only
    rw [Equiv.apply_symm_apply]
    cases i <;> rfl

abbrev naturalBits (c : Clock) (A : Type) [Fintype A] (k : ℕ) :
    Fin (c.width k (card A)) ↪ ℕ := Fin.valEmbedding

omit [Fintype T] [Nonempty T] [Fintype X] [Nonempty X] [Fintype B] [Nonempty B] in
theorem split_rule (P : ℝ → Setoid X) (Q : ℝ → Setoid B) (t : ℝ) (x y : T) :
    (productPath (both (axes X B) P Q) t).r (separatePair e x) (separatePair e y) ↔
      (P t).r (e x).1 (e y).1 ∧ (Q t).r (e x).2 (e y).2 := by
  exact ⟨fun a => ⟨a false,a true⟩,fun a i => by cases i; exact a.1; exact a.2⟩

local notation "Z" => realized (Series.target (Family.series (universeOf h)))

theorem disjoint_sum {P : ℝ → Setoid X} {Q : ℝ → Setoid B} {L R J : ℝ → Setoid T}
    (p : Path P) (q : Path Q) (l : Path L) (r : Path R) (j : Path J)
    (left : ∀ t x y, (L t).r x y ↔ (P t).r (e x).1 (e y).1 ∧ (t ≤ 0 → (e x).2 = (e y).2))
    (right : ∀ t x y, (R t).r x y ↔ (t ≤ 0 → (e x).1 = (e y).1) ∧ (Q t).r (e x).2 (e y).2)
    (joint : ∀ t x y, (J t).r x y ↔ (P t).r (e x).1 (e y).1 ∧ (Q t).r (e x).2 (e y).2) :
    reading h c u j = plus (Z) (reading h c u l) (reading h c u r) := by
  let v := naturalBits c (∀ i, axes X B i)
  obtain ⟨σ,m⟩ := equiv_any h c u v (separatePair e)
  apply cancel_act σ
  have el := m l (couple (axes X B) p (zero_path _)) (by
    intro t x y; rw [split_rule,zero_rel,left])
  have er := m r (couple (axes X B) (zero_path _) q) (by
    intro t x y; rw [split_rule,zero_rel,right])
  have ej := m j (couple (axes X B) p q) (by intro t x y; rw [split_rule,joint])
  rw [ej,act_add,el,er]
  exact disjoint_add h c (axes X B) v p q

theorem support_tests {κ : Type} {P : κ → ℝ → Setoid X} {L : κ → ℝ → Setoid T}
    (v : ∀ k, Fin (c.width k (card X)) ↪ ℕ)
    (p : ∀ i, Path (P i)) (l : ∀ i, Path (L i))
    (left : ∀ i t x y, (L i t).r x y ↔
      (P i t).r (e x).1 (e y).1 ∧ (t ≤ 0 → (e x).2 = (e y).2)) :
    Sample.AllTests (fun i => sample h c u (l i)) (fun i => sample h c v (p i)) := by
  let w := naturalBits c (∀ i, axes X B i)
  refine (equiv_any_tests h c u w (separatePair e) l
    (fun i => couple (axes X B) (p i) (zero_path _)) ?_).trans ?_
  · intro i t x y
    rw [split_rule,zero_rel,left]
  refine (pad_tests h c (axes X B) w p).trans ?_
  exact equiv_any_tests h c (row c (axes X B) w false) v (Equiv.refl X) p p
    (fun _ _ _ _ => Iff.rfl)

#print axioms split_rule
#print axioms disjoint_sum
#print axioms support_tests
end
end Graviterra.LossGrid
