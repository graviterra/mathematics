import TetraStereo.Combinatorics.TreeExtendOne
import TetraStereo.Combinatorics.AlphabetRectangle

/-! # Global completion of a partial tree isomorphism

Only the refinement order and matching fiber sizes are needed. Alphabets
may differ, the level family may be infinite, and the prescribed map can
be any partial injection. Equal powers of two play no role.
-/
namespace Graviterra.TreeExtend
open scoped Classical
noncomputable section
variable {A B I : Type*} [Finite A] [Finite B]
  {R : I → Setoid A} {S : I → Setoid B} {K : Finset A} {f : A ≃ B}

theorem Aligned.grow (h : Aligned R S) (m : Matches R S f K) (T : Finset A) :
    ∃ g : A ≃ B, (∀ z ∈ K, g z = f z) ∧ Matches R S g (T ∪ K) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.empty_union]; exact ⟨f,fun _ _ => rfl,m⟩
  | @insert x T _ ih =>
    obtain ⟨u,e,v⟩ := ih
    obtain ⟨g,p,q⟩ := h.insert v x
    rw [Finset.insert_union]
    exact ⟨g,fun z hz => (p z (Finset.mem_union_right _ hz)).trans (e z hz),q⟩

theorem Aligned.extend (h : Aligned R S) (m : Matches R S f K) :
    ∃ g : A ≃ B, (∀ z ∈ K, g z = f z) ∧
      ∀ i x y, (R i).r x y ↔ (S i).r (g x) (g y) := by
  letI := Fintype.ofFinite A
  obtain ⟨g,e,p⟩ := h.grow m Finset.univ
  have full (x : A) : x ∈ Finset.univ ∪ K := Finset.mem_union_left _ (Finset.mem_univ x)
  exact ⟨g,e,fun i x y => p i x (full x) y (full y)⟩

theorem chain {P : I → Setoid A} (ch : ∀ i j, P i ≤ P j ∨ P j ≤ P i)
    (u : ∀ i, CubeAdapt.Uniform (P i)) (f : Equiv.Perm A)
    (m : ∀ i x, x ∈ K → ∀ y, y ∈ K → ((P i).r x y ↔ (P i).r (f x) (f y))) :
    ∃ g : Equiv.Perm A, (∀ z ∈ K, g z = f z) ∧
      ∀ i x y, (P i).r x y ↔ (P i).r (g x) (g y) :=
  Aligned.extend (R := P) (S := P)
    ⟨rfl,fun i j => (ch i j).imp (fun e => ⟨e,e⟩) (fun e => ⟨e,e⟩),u⟩ (f := f) (K := K) m

theorem path {P : ℝ → Setoid A} (p : CubeAdapt.Path P) (f : Equiv.Perm A)
    (m : ∀ t x, x ∈ K → ∀ y, y ∈ K → ((P t).r x y ↔ (P t).r (f x) (f y))) :
    ∃ g : Equiv.Perm A, (∀ z ∈ K, g z = f z) ∧
      ∀ t x y, (P t).r x y ↔ (P t).r (g x) (g y) :=
  chain (fun a b => (le_total a b).imp (fun e => p.chain e) (fun e => p.chain e))
    p.uniform f m

theorem embedding {X Y : Type} [Finite X] [Finite Y]
    {P : I → Setoid X} {Q : I → Setoid Y} (h : Aligned P Q)
    {Z : Type} (a : Z ↪ X) (b : Z ↪ Y)
    (m : ∀ i x y, (P i).r (a x) (a y) ↔ (Q i).r (b x) (b y)) :
    ∃ g : X ≃ Y, (∀ z, g (a z) = b z) ∧
      ∀ i x y, (P i).r x y ↔ (Q i).r (g x) (g y) := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  letI := Fintype.ofInjective a a.injective
  obtain ⟨e,t⟩ := Alphabet.Rectangle.extend
    (by simpa only [Nat.card_eq_fintype_card] using h.size) a b
  have q : Matches P Q e (Finset.univ.map a) := by
    intro i x hx y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hy
    rw [t,t]
    exact m i x y
  obtain ⟨g,k,v⟩ := h.extend q
  exact ⟨g,fun z => (k _ (Finset.mem_map.mpr ⟨z,Finset.mem_univ _,rfl⟩)).trans (t z),v⟩

#print axioms Aligned.grow
#print axioms Aligned.extend
#print axioms chain
#print axioms path
#print axioms embedding
end
end Graviterra.TreeExtend
