import TetraStereo.Combinatorics.GeoActualColumn
namespace Zakharov.Actual
open Face Face.Chart
variable {X : Face.Chart}

private theorem score_lo {n V O s : ℕ} (hn : 43 ≤ n) (inc : 2*n+V ≤ 72+O)
    (eq : 3*n + 3*O = s + 3*V) : 171 ≤ s := by omega

private theorem high_bound {n V O : ℕ} (hn : 43 ≤ n) (inc : 2*n+V ≤ 72+O) : 14 ≤ O := by omega

private theorem triples {i j k l : Fin 5} (h : 14 ≤ i.val+j.val+k.val+l.val) :
    10 ≤ j.val+k.val+l.val ∧ 10 ≤ i.val+k.val+l.val ∧ 10 ≤ i.val+j.val+l.val ∧ 10 ≤ i.val+j.val+k.val := by
  omega

private theorem carry (a b : Fin 5) : (5*a.val+b.val)/5 = a.val ∧ (5*a.val+b.val)%5 = b.val := by omega

theorem need_large (h : Lines X) {F : Facet} (hm : X.Maximal F) (hn : 43 ≤ X.size) :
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
  have eq : 3*X.size + 3*O =
      (score X 1 2 3 0 + score X 0 2 3 1 + score X 0 1 3 2 + score X 0 1 2 3) + 3*V := by
    rw [tot]
    unfold V O score
    ring
  have big := @forced (X.o 0) (X.o 1) (X.o 2) (X.o 3) _ _ _ _ r0.1 r1.1 r2.1 r3.1
    (score_lo hn inc eq)
  rcases big with ⟨e,u,v,w⟩|⟨e,u,v,w⟩|⟨e,u,v,w⟩|⟨e,u,v,w⟩
  · have A := r1.2.1 u e
    have B := r2.2.1 v e
    have C := r3.2.1 w e
    clear * - e A B C h0
    omega
  · have A := r0.2.1 u e
    have B := r2.2.2.1 v e
    have C := r3.2.2.1 w e
    clear * - e A B C h1
    omega
  · have A := r0.2.2.1 u e
    have B := r1.2.2.1 v e
    have C := r3.2.2.2 w e
    clear * - e A B C h2
    omega
  · have A := r0.2.2.2 u e
    have B := r1.2.2.2 v e
    have C := r2.2.2.2 w e
    clear * - e A B C h3
    omega

theorem bound {X : Face.Chart} (h : Lines X)
    (hl : ∀ a b c d, Distinct a b c d → 19 ≤ (X.face a b c d).mass →
      (X.face a b c d).Listed) : X.size ≤ 42 := by
  have hh : All X := fun a b c d hd => ⟨simple h hd,hl a b c d hd⟩
  obtain ⟨a,b,c,d,ha,hm⟩ := Actual.maximum hh
  by_contra! hn
  obtain ⟨i,j,k,hd,hm',hk⟩ := Actual.normalize ha hm (hh a b c d ha) (need_large h hm hn)
  exact hn.not_ge (oriented hd hh hm' hk)

assert_kernel_only bound
end Zakharov.Actual
