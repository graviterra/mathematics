import TetraStereo.Combinatorics.GeoFaceChart

/-!
# A tetrahedral mass bound from line tests and unfiltered facet membership

The input consists only of four vertex, twelve directed-edge, and four
center weights, each from zero to four. For each naming of the four
vertices, the corresponding triangular facet must pass the three long
and three centered line tests and, if of size at least 19, be present in
the lift list. No further global plane caps are used.
-/
namespace Zakharov.Face.Chart
variable {X : Chart}

private theorem short {x y c : ℕ} (hx : x < 5) (hy : y < 5)
    (h : center x y c = true) :
    x+y+c ≤ 8 ∨ (x=1 ∧ c=4 ∧ y=4) ∨ (x=4 ∧ c=4 ∧ y=1) := by
  simp only [center,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  omega

private theorem col {x y z a b c : ℕ} (hx : x<5) (hy : y<5) (hz : z<5)
    (hu : a<5) (hv : b<5) (hw : c<5)
    (h1 : center y z a = true) (h2 : center x z b = true) (h3 : center x y c = true)
    (hc : 10 ≤ a+b+c) : 3*(x+y+z)+2*(a+b+c) ≤ 42 := by
  rcases short hy hz h1 with h|h|h <;> rcases short hx hz h2 with g|g|g <;>
    rcases short hx hy h3 with t|t|t <;> omega

private theorem mid (h : X.Valid) {i j k l : I} (hij : Distinct i j k l) :
    center (X.x i j) (X.x k j) (X.o l) = true := by
  have e := (h _ _ _ _ hij).1
  simp only [Facet.tests,Bool.and_eq_true] at e
  exact e.1.1.2

private theorem column (h : X.Valid) {i k l j : I} (hd : Distinct i k l j)
    (hc : 10 ≤ (X.o i).val + (X.o k).val + (X.o l).val) :
    3*((X.x i j).val+(X.x k j).val+(X.x l j).val) +
      2*((X.o i).val+(X.o k).val+(X.o l).val) ≤ 42 :=
  col (X.x i j).isLt (X.x k j).isLt (X.x l j).isLt
    (X.o i).isLt (X.o k).isLt (X.o l).isLt
    (mid h (by unfold Distinct at *;grind)) (mid h (by unfold Distinct at *;grind))
    (mid h (by unfold Distinct at *;grind)) hc

private theorem high_bound {n V O : ℕ} (hn : 43 ≤ n) (inc : 2*n+V ≤ 72+O) : 14 ≤ O := by omega

private theorem finish {n V O : ℕ} (hn : 43 ≤ n) (inc : 2*n+V ≤ 72+O)
    (eq : 3*n + 3*O ≤ 168 + 3*V) : False := by omega

private theorem triples {i j k l : Fin 5} (h : 14 ≤ i.val+j.val+k.val+l.val) :
    10 ≤ j.val+k.val+l.val ∧ 10 ≤ i.val+k.val+l.val ∧ 10 ≤ i.val+j.val+l.val ∧ 10 ≤ i.val+j.val+k.val := by
  omega

private theorem carry (a b : Fin 5) : (5*a.val+b.val)/5 = a.val ∧ (5*a.val+b.val)%5 = b.val := by omega

theorem need_large (h : X.Valid) {F : Facet} (hm : X.Maximal F) (hn : 43 ≤ X.size) :
    19 ≤ F.mass := by
  by_contra! hlt
  have lt : F.mass ≤ 18 := Nat.le_of_lt_succ hlt
  have d0 : Distinct 1 2 3 0 := by simp [Distinct]
  have d1 : Distinct 0 2 3 1 := by simp [Distinct]
  have d2 : Distinct 0 1 3 2 := by simp [Distinct]
  have d3 : Distinct 0 1 2 3 := by simp [Distinct]
  have h0 := (hm _ _ _ _ d0).trans lt
  have h1 := (hm _ _ _ _ d1).trans lt
  have h2 := (hm _ _ _ _ d2).trans lt
  have h3 := (hm _ _ _ _ d3).trans lt
  have tot := X.total d3
  simp only [face,Facet.mass,s] at h0 h1 h2 h3 tot
  simp only [fun a b => (carry a b).1,fun a b => (carry a b).2] at tot
  let V := (X.v 0).val+(X.v 1).val+(X.v 2).val+(X.v 3).val
  let O := (X.o 0).val+(X.o 1).val+(X.o 2).val+(X.o 3).val
  have inc : 2*X.size + V ≤ 72 + O := by
    rw [tot]
    have f := Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add h2 h3)
    have g := Nat.add_le_add_right f O
    unfold V O
    refine le_trans (le_of_eq ?_) g
    ring
  have high := @triples (X.o 0) (X.o 1) (X.o 2) (X.o 3) (high_bound hn inc)
  have r0 := column h d0 high.1
  have r1 := column h d1 high.2.1
  have r2 := column h d2 high.2.2.1
  have r3 := column h d3 high.2.2.2
  have eq : 3*X.size + 3*O ≤ 168 + 3*V := by
    rw [tot]
    have g := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add r0 r1) (Nat.add_le_add r2 r3)) (3*V)
    unfold V O
    refine le_trans (le_of_eq ?_) g
    ring
  exact finish hn inc eq

theorem to_layers (h : X.Valid) (hn : 43 ≤ X.size) :
    ∃ k, Anchor k ∧ Nonempty (Layers X.size (population k) k) := by
  obtain ⟨_,_,_,_,hd,hm⟩ := maximum h
  obtain ⟨_,_,_,hd',hm',hk⟩ := normalize hd hm (h _ _ _ _ hd) (need_large h hm hn)
  exact ⟨_,hk,layers hd' h hm'⟩

theorem bound (h : X.Valid) : X.size ≤ 42 := by
  by_contra! hn
  obtain ⟨_,hk,⟨f⟩⟩ := to_layers h hn
  exact hn.not_ge (layers_bound hk f)

assert_kernel_only need_large
assert_kernel_only to_layers
assert_kernel_only bound
end Zakharov.Face.Chart
