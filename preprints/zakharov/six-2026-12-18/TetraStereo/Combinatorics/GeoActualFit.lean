import TetraStereo.Combinatorics.GeoActualBound
import TetraStereo.Combinatorics.GeoTetraFit

/-!
# The genuine simplex-chart obstruction

A rational affine fit in the integral tetrahedron recovers every base
row in coordinates of the chart. Nine-point congruences therefore
apply to the centered lines, with no independent long-edge hypothesis.
-/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3}

def Tetra.tail (q : Site) : Ten.Point := fun k => (q k.succ).val

def Tetra.coord (P : Tetra B) : Configuration (Fin n) 3 := fun i => tail (P.c i)

private def reconstruct (p : Ten.Point) : Fin 4 → ℤ :=
  Fin.cons (3 - ∑ j, p j) p

private theorem bary_ok (p : Ten.Point) (h : p ∈ Ten.model7) :
    ∀ j, 0 ≤ reconstruct p j ∧ reconstruct p j < 4 := by
  have cert : Ten.model7.all
      (fun p => decide (∀ j, 0 ≤ reconstruct p j ∧ reconstruct p j < 4)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert p h)

private theorem bary_gen (Y : Configuration (Fin n) 3) (j : Fin 4) :
    Generated Y (fun _ => True) (fun i => reconstruct (Y i) j) := by
  refine Fin.cases ?_ (fun l => ?_) j
  · exact ⟨1,3,by decide,fun _ => -1,fun i _ => by simp [reconstruct,sub_eq_add_neg]⟩
  · exact ⟨1,0,by decide,fun k => if k = l then 1 else 0,fun i _ => by simp [reconstruct]⟩

theorem Base.coordFit {f : Family 5 n} (B : Base f 3)
    (fit : Ten.Fits (fun i j => B.b j i) Ten.model7) : ∃ P : Tetra B, Cover.Pulls B P.coord := by
  obtain ⟨Y,hm,hg⟩ := fit
  let c : Fin n → Site := fun i j => ⟨(reconstruct (Y i) j).toNat,by
    have h := bary_ok (Y i) (hm i) j
    omega⟩
  have hc (i j) : ((c i j).val : ℤ) = reconstruct (Y i) j :=
    Int.toNat_of_nonneg (bary_ok (Y i) (hm i) j).1
  refine ⟨⟨c,?_,?_,?_⟩,?_⟩
  · intro i
    apply Int.ofNat_injective
    change ((∑ j, (c i j).val : ℕ) : ℤ) = (3 : ℤ)
    simp only [Nat.cast_sum,hc]
    rw [Fin.sum_univ_succ]
    simp [reconstruct]
  · intro j
    simp only [hc]
    exact B.free.reverse_generated (Y:=Y) hg (bary_gen Y j)
  · intro i j eq l
    have e : Y i = Y j := by
      funext t
      have ht := congrArg (fun p : Site => ((p t.succ).val : ℤ)) eq
      simpa only [hc,reconstruct,Fin.cons_succ] using ht
    obtain ⟨m,c₀,hm₀,a,ha⟩ := hg l
    apply mul_left_cancel₀ hm₀
    change m * (fun i => B.b l i) i = m * (fun i => B.b l i) j
    rw [ha i trivial,ha j trivial,e]

  · have e : (fun i => Tetra.tail (c i)) = Y := by
      funext i t
      simp [Tetra.tail,hc,reconstruct]
    change Cover.Pulls B (fun i => Tetra.tail (c i))
    rw [e]
    exact hg

namespace Tetra

theorem weight_eq (P : Tetra B) (q : Site) (ht : ∑ j, (q j).val = 3) :
    (P.weight q).val = Cover.pop P.coord (tail q) := by
  have eq (i) : P.c i = q ↔ P.coord i = tail q := by
    refine ⟨fun h => congrArg tail h, fun h => ?_⟩
    have e (k : Fin 3) : ((P.c i k.succ).val : ℤ) = (q k.succ).val := congrFun h k
    have hg (k : Fin 3) : (P.c i k.succ).val = (q k.succ).val := by exact_mod_cast e k
    funext j
    refine Fin.cases ?_ (fun k => Fin.ext (hg k)) j
    have hq := P.total i
    rw [Fin.sum_univ_succ] at ht hq
    simp only [hg] at hq
    apply Fin.ext
    omega
  change #(P.labels q) = _
  unfold labels Cover.pop
  apply congrArg Finset.card
  ext i
  simp [eq]

theorem line_sites : ∀ i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    (∑ t, (along i j t).val) = 3 ∧ (∑ t, (along k j t).val) = 3 ∧
    (∑ t, (center l t).val) = 3 ∧
    (tail (along i j) ≠ tail (center l) ∧ tail (along i j) ≠ tail (along k j) ∧
    tail (center l) ≠ tail (along k j)) ∧
    ∀ t, tail (along i j) t + tail (along k j) t = 2 * tail (center l) t := by
  decide +kernel

theorem lines (P : Tetra B) (h : SolidClassification) (hp : Cover.Pulls B P.coord) :
    Actual.Lines P.counts := by
  intro i j k l hd
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  obtain ⟨hi,hk,hm,ne,mid⟩ := line_sites i j k l h1 h2 h3 h4 h5 h6
  simp only [counts,P.weight_eq _ hi,P.weight_eq _ hk,P.weight_eq _ hm]
  exact Cover.line hp h _ _ _ ne mid

end Tetra

theorem Base.unlisted (B : Base f 3) (h : SolidClassification) (hn : 43 ≤ n)
    (fit : Ten.Fits (fun i j => B.b j i) Ten.model7) :
    ∃ P : Tetra B, Cover.Pulls B P.coord ∧ ∃ a b c d, Face.Distinct a b c d ∧
      19 ≤ (P.counts.face a b c d).mass ∧ ¬ (P.counts.face a b c d).Listed := by
  obtain ⟨P,hp⟩ := B.coordFit fit
  refine ⟨P,hp,?_⟩
  by_contra! neg
  have hi := Actual.bound (P.lines h hp) neg
  rw [P.reassemble] at hi
  omega

assert_kernel_only Base.coordFit
assert_kernel_only Tetra.lines
assert_kernel_only Base.unlisted
end Zakharov.Family
