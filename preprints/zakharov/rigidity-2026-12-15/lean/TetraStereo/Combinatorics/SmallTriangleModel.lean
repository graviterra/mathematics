import TetraStereo.Combinatorics.SmallTriangleCounts
import TetraStereo.Combinatorics.SmallSpatialChart
import TetraStereo.Combinatorics.GeoActualFit
import TetraStereo.Combinatorics.GeoSmallTetra

/-!
# Recovering the rigid populations of a fitted tetrahedron

The finite chart need not be injective. Its populations are read from
the actual labels, and its point and face bounds follow from Flats.
Only the line condition still requires the local nine-point input.
-/
namespace Zakharov.Last
open Face Family Family.Tetra Ten Finset
open scoped Classical

variable {n : ℕ} {Y : Configuration (Fin n) 3} {b : Fin 3 → Row (Fin n)}
namespace TriangleModel

def incidence (p : Point) (q : Site) : ℕ := if p = tail q then 1 else 0

def onFace (p : Point) (a b c d : I) : ℕ :=
  incidence p (vertex a) + incidence p (along a b) + incidence p (along b a) +
  incidence p (vertex b) + incidence p (along a c) + incidence p (center d) +
  incidence p (along b c) + incidence p (along c a) + incidence p (along c b) +
  incidence p (vertex c)

set_option maxHeartbeats 4000000 in
private theorem sites : model7.all (fun p => decide
    ((∑ i, (incidence p (vertex i) + incidence p (center i) +
      ∑ j, if i=j then 0 else incidence p (along i j))) = 1)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem faces : ∀ a b c d : I, Distinct a b c d →
    model7.all (fun p => decide
      (onFace p a b c d = if Small.bary p d = 0 then 1 else 0)) = true := by
  decide +kernel

private theorem point_cap (hg : Flats b) (pull : ∀ j, Generated Y (fun _ => True) (b j))
    (p : Point) : Cover.pop Y p ≤ 4 := by
  rw [← L_two]
  apply hg (r:=0) (by decide) _ (fun _ _ => 0)
  intro j
  obtain ⟨m,c,hm,a,ha⟩ := pull j
  refine ⟨m,c + ∑ l, a l * p l,hm,0,fun i hi => ?_⟩
  rw [ha i trivial,(mem_filter.mp hi).2]
  simp

def weights (Y : Configuration (Fin n) 3) (hc : ∀ p, Cover.pop Y p ≤ 4) : Face.Chart where
  v i := ⟨_,Nat.lt_succ_of_le (hc (tail (vertex i)))⟩
  x i j := ⟨_,Nat.lt_succ_of_le (hc (tail (along i j)))⟩
  o i := ⟨_,Nat.lt_succ_of_le (hc (tail (center i)))⟩

private theorem pop_incidence (q : Site) :
    Cover.pop Y (tail q) = ∑ i, incidence (Y i) q := by
  simp [Cover.pop,incidence,sum_boole]

theorem size (hc : ∀ p, Cover.pop Y p ≤ 4) (mem : ∀ i, Y i ∈ model7) :
    (weights Y hc).size = n := by
  unfold Face.Chart.size
  simp only [weights,pop_incidence]
  have edge (i) : (∑ j, if i = j then 0 else ∑ t, incidence (Y t) (along i j)) =
      ∑ t, ∑ j, if i = j then 0 else incidence (Y t) (along i j) := by
    rw [sum_comm (s:=univ) (t:=univ) (f := fun t j =>
      if i = j then 0 else incidence (Y t) (along i j))]
    apply sum_congr rfl
    intro j _
    by_cases he : i = j <;> simp [he]
  simp only [edge,← sum_add_distrib]
  rw [sum_comm]
  simpa using sum_congr (s₁:=univ) rfl (fun t _ =>
    of_decide_eq_true (List.all_eq_true.mp sites _ (mem t)))

theorem face_cap (hg : Flats b) (pull : ∀ j, Generated Y (fun _ => True) (b j))
    (hc : ∀ p, Cover.pop Y p ≤ 4) (mem : ∀ i, Y i ∈ model7)
    {a e c d : I} (hd : Distinct a e c d) :
    ((weights Y hc).face a e c d).mass ≤ L 4 := by
  let S := univ.filter fun i => Small.bary (Y i) d = 0
  have eq : ((weights Y hc).face a e c d).mass = S.card := by
    have single (t : Fin n) : onFace (Y t) a e c d =
        if Small.bary (Y t) d = 0 then 1 else 0 :=
      of_decide_eq_true (List.all_eq_true.mp (faces a e c d hd) _ (mem t))
    simpa only [S,Face.Chart.face,Facet.mass,weights,onFace,← pop_incidence,
      sum_add_distrib,sum_boole,Nat.cast_id] using sum_congr (s₁:=univ) rfl (fun t _ => single t)
  rw [eq]
  apply hg (r:=2) le_rfl S ![fun i => Small.bary (Y i) a, fun i => Small.bary (Y i) e]
  intro j
  obtain ⟨m,r,hm,u,hu⟩ := pull j
  let U : I → ℤ := Fin.cons 0 u
  refine ⟨m,r+3*U c,hm,![U a-U c,U e-U c],fun i hi => ?_⟩
  have h0 := (mem_filter.mp hi).2
  have ht : Small.bary (Y i) a + Small.bary (Y i) e +
      Small.bary (Y i) c + Small.bary (Y i) d = 3 := by
    rw [← Small.order_sum hd,Fin.sum_univ_succ]
    simp [Small.bary]
  have he : (∑ l, u l * Y i l) = ∑ l, U l * Small.bary (Y i) l := by
    rw [Fin.sum_univ_succ (fun l => U l * Small.bary (Y i) l)]
    simp [U,Small.bary]
  have h1 : Small.bary (Y i) c = 3 - Small.bary (Y i) a - Small.bary (Y i) e := by omega
  rw [hu i trivial,he,Small.order_sum hd,h0,h1,Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

end TriangleModel

theorem triangle_model (hg : Flats b) (pull : ∀ j, Generated Y (fun _ => True) (b j))
    (mem : ∀ i, Y i ∈ Ten.model7) (hn : n = 48) (h4 : L 4 ≤ 21)
    (line : ∀ a m z : Ten.Point, (a ≠ m ∧ a ≠ z ∧ m ≠ z) →
      (∀ j, a j + z j = 2 * m j) → Cover.pop Y m ≤ Cover.limit (Cover.pop Y a) (Cover.pop Y z))
    {i j k l : Face.I} (hd : Face.Distinct i j k l) :
    Cover.pop Y (tail (vertex i)) = 0 ∧ Cover.pop Y (tail (along i j)) = 3 ∧
      Cover.pop Y (tail (center i)) = 3 := by
  have hc := TriangleModel.point_cap hg pull
  have hl : Actual.Lines (TriangleModel.weights Y hc) := by
    intro a e c d h
    obtain ⟨_,_,_,ne,mid⟩ := line_sites a e c d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    exact line _ _ _ ne mid
  exact triangle_counts hl (fun _ _ _ _ h => (TriangleModel.face_cap hg pull hc mem h).trans h4)
    ((TriangleModel.size hc mem).trans hn) hd

assert_kernel_only triangle_model
#print axioms Zakharov.Last.triangle_model
end Zakharov.Last
