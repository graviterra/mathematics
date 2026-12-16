import TetraStereo.Combinatorics.GeoActualColumn

/-!
# Rigidity of the forty-eight-label tetrahedron

A column consists of three edge sites with the same single index j.
Charge its edge masses three times and the three opposite centers twice.
The congruence at mass nine gives a sharp cap of 45 per column.
-/
namespace Zakharov.Last
open Face Face.Chart

private def tight (x y z a b c : ℕ) : Prop :=
  let s := 3*(x+y+z)+2*(a+b+c)
  s ≤ 45 ∧ (s = 45 → a+b+c = 9 ∧ x+y+z = 9 ∧
    (a = 3 → b = 3 → c = 3 → x = 3 ∧ y = 3 ∧ z = 3))

private instance (x y z a b c : ℕ) : Decidable (tight x y z a b c) := by
  unfold tight
  infer_instance

set_option maxHeartbeats 4000000 in
private theorem column_cap : ∀ x y z a b c : Fin 5,
    a.val ≤ Cover.limit y z → b.val ≤ Cover.limit x z → c.val ≤ Cover.limit x y →
    8 ≤ a.val+b.val+c.val → tight x y z a b c := by decide +kernel

variable {X : Face.Chart}

private theorem column (h : Actual.Lines X) {i k l j : I} (hd : Distinct i k l j)
    (hc : 8 ≤ (X.o i).val + (X.o k).val + (X.o l).val) :
    tight (X.x i j) (X.x k j) (X.x l j) (X.o i) (X.o k) (X.o l) :=
  column_cap _ _ _ _ _ _ (h _ _ _ _ (by unfold Distinct at *; grind))
    (h _ _ _ _ (by unfold Distinct at *; grind)) (h _ _ _ _ (by unfold Distinct at *; grind)) hc

theorem triangle_counts (hl : Actual.Lines X)
    (hf : ∀ i j k l, Distinct i j k l → (X.face i j k l).mass ≤ 21)
    (hm : X.size = 48) {a b c d : I} (hd : Distinct a b c d) :
    (X.v a).val = 0 ∧ (X.x a b).val = 3 ∧ (X.o a).val = 3 := by
  have h0 : Distinct b c d a := by unfold Distinct at *; grind
  have h1 : Distinct a c d b := by unfold Distinct at *; grind
  have h2 : Distinct a b d c := by unfold Distinct at *; grind
  have f0 := hf _ _ _ _ h0
  have f1 := hf _ _ _ _ h1
  have f2 := hf _ _ _ _ h2
  have f3 := hf _ _ _ _ hd
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := hd
  have h3 : Distinct a b c d := ⟨e1,e2,e3,e4,e5,e6⟩
  simp only [size,sum4 h3,e1,e2,e3,e4,e5,e6,Ne.symm e1,Ne.symm e2,Ne.symm e3,
    Ne.symm e4,Ne.symm e5,Ne.symm e6,if_true,if_false] at hm
  simp only [face,Facet.mass] at f0 f1 f2 f3
  have inc : 12 + ((X.v a).val+(X.v b).val+(X.v c).val+(X.v d).val) ≤
      (X.o a).val+(X.o b).val+(X.o c).val+(X.o d).val := by omega
  clear f0 f1 f2 f3
  have H0 := column hl h0 (by omega)
  have H1 := column hl h1 (by omega)
  have H2 := column hl h2 (by omega)
  have H3 := column hl h3 (by omega)
  simp only [tight] at H0 H1 H2 H3
  obtain ⟨u0,v0⟩ := H0
  obtain ⟨u1,v1⟩ := H1
  obtain ⟨u2,v2⟩ := H2
  obtain ⟨u3,v3⟩ := H3
  have a0 := (v0 (by omega)).1
  obtain ⟨a1,_,edges⟩ := v1 (by omega)
  have a2 := (v2 (by omega)).1
  have a3 := (v3 (by omega)).1
  exact ⟨by omega,(edges (by omega) (by omega) (by omega)).1, by omega⟩

assert_kernel_only triangle_counts
#print axioms Zakharov.Last.triangle_counts
end Zakharov.Last
