import TetraStereo.Combinatorics.FivePoints

/-!
# Only the four values 42 through 45 remain at risk

If the spatial classification holds, a failure is possible only at
these four values of L(5). No lift-table completeness is used here.
-/
namespace Zakharov
open Family Face Face.Chart
namespace Actual
variable {X : Face.Chart}

private theorem triples46 {i j k l : Fin 5} (h : 14 ≤ i.val+j.val+k.val+l.val) :
    10 ≤ j.val+k.val+l.val ∧ 10 ≤ i.val+k.val+l.val ∧ 10 ≤ i.val+j.val+l.val ∧ 10 ≤ i.val+j.val+k.val := by
  omega

private theorem carry46 (a b : Fin 5) : (5*a.val+b.val)/5 = a.val ∧ (5*a.val+b.val)%5 = b.val := by omega

private theorem high46 {n V O : ℕ} (big : 46 < n) (inc : 2*n + V ≤ 80 + O) :
    14 ≤ O := by omega

private theorem bound46 {s x y z a b c : ℕ} (e : excess s x y z a b c) : s ≤ 43 := by
  rcases e.1 with e|⟨e,_⟩ <;> omega

private theorem impossible46 {n V O a b c d : ℕ} (big : 46 < n) (inc : 2*n + V ≤ 80 + O)
    (eq : 3*n + 3*O = a+b+c+d + 3*V)
    (ha : a ≤ 43) (hb : b ≤ 43) (hc : c ≤ 43) (hd : d ≤ 43) : False := by omega

theorem at_most_46 (h : Lines X)
    (cap : ∀ a b c d, Distinct a b c d → (X.face a b c d).mass ≤ 20) :
    X.size ≤ 46 := by
  by_contra! big
  have d0 : Distinct 1 2 3 0 := by simp [Distinct]
  have d1 : Distinct 0 2 3 1 := by simp [Distinct]
  have d2 : Distinct 0 1 3 2 := by simp [Distinct]
  have d3 : Distinct 0 1 2 3 := by simp [Distinct]
  have h0 := cap _ _ _ _ d0
  have h1 := cap _ _ _ _ d1
  have h2 := cap _ _ _ _ d2
  have h3 := cap _ _ _ _ d3
  have tot := X.total d3
  simp only [face,Facet.mass,s] at h0 h1 h2 h3 tot
  simp only [fun a b => (carry46 a b).1,fun a b => (carry46 a b).2] at tot
  let V := (X.v 0).val+(X.v 1).val+(X.v 2).val+(X.v 3).val
  let O := (X.o 0).val+(X.o 1).val+(X.o 2).val+(X.o 3).val
  have inc : 2*X.size + V ≤ 80 + O := by
    rw [tot]
    have f := Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add h2 h3)
    have g := Nat.add_le_add_right f O
    unfold V O
    refine le_trans (le_of_eq ?_) g
    ring
  have high := @triples46 (X.o 0) (X.o 1) (X.o 2) (X.o 3) (high46 big inc)
  have r0 := column h d0 high.1
  have r1 := column h d1 high.2.1
  have r2 := column h d2 high.2.2.1
  have r3 := column h d3 high.2.2.2
  have eq : 3*X.size + 3*O =
      (score X 1 2 3 0 + score X 0 2 3 1 + score X 0 1 3 2 + score X 0 1 2 3) + 3*V := by
    rw [tot]
    unfold V O score
    ring
  exact impossible46 big inc eq (bound46 r0) (bound46 r1) (bound46 r2) (bound46 r3)

end Actual

theorem numerical_window (models : SolidClassification) (bad : ¬ Stabilizes 5) :
    42 ≤ L 5 ∧ L 5 ≤ 45 := by
  obtain ⟨g,B,_,_,_,_,P,hp,_⟩ := (five_gap bad).resolve_left (not_not.mpr models)
  have cap := (all_faces models B (Nat.lt_succ_self _) P hp).1
  have small := Actual.at_most_46 (P.lines models hp) (by
    intro a b c d hd
    rw [P.face_mass hd]
    exact cap d)
  rw [P.reassemble] at small
  exact ⟨edel,by omega⟩

theorem five_of_large (test : Slice.PointTest) (big : 46 ≤ L 5) : Stabilizes 5 := by
  by_contra bad
  have := (numerical_window (solid_of_points test) bad).2
  omega

assert_kernel_only Actual.at_most_46
assert_kernel_only numerical_window
assert_kernel_only five_of_large
end Zakharov
