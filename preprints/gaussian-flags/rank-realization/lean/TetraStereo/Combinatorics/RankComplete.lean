import TetraStereo.Combinatorics.RankSequence
import Mathlib.Analysis.SpecificLimits.Basic

/-! Diagonal completeness and order limits. -/
namespace Graviterra.RankForcing.Table
open RationalPoints Filter Topology
noncomputable section
open Classical
variable {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Table U W) {n m : ℕ}

lemma transfer {x y : ℕ → U n} (hx : T.Stable x)
    (e : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, T.d (x i) (y i) < ε) :
    T.Stable y := by
  intro ε h
  have pos : 0 < ε/3 := by positivity
  obtain ⟨l,hl⟩ := hx _ pos
  obtain ⟨k,hk⟩ := e _ pos
  refine ⟨max l k, fun i hi j hj => ?_⟩
  have a := hl i (by omega) j (by omega)
  have b := hk i (by omega)
  have c := hk j (by omega)
  linarith only [a,b,c,T.dTri (y i) (x i) (y j),T.dTri (x i) (x j) (y j),T.dSym (y i) (x i)]

theorem complete (x : ℕ → T.Seq n) (hx : T.seqTable.Stable x) :
    ∃ a, T.seqTable.Approaches x a := by
  have close (i : ℕ) : ∃ y : U n, T.seqTable.d (x i) (T.const y) < 1 / ((i : ℝ)+1) := by
    obtain ⟨k,hk⟩ := T.dense (x i) (1/((i : ℝ)+1)) (by positivity)
    refine ⟨(x i).val k, ?_⟩
    rw [T.seqTable.dSym]
    exact hk k le_rfl
  choose y hy using close
  have small : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, T.seqTable.d (x i) (T.const (y i)) < ε := by
    intro ε h
    obtain ⟨k,hk⟩ := eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds h))
    exact ⟨k, fun i hi => (hy i).trans (hk i hi)⟩
  have hs := T.seqTable.transfer (y := fun i => T.const (y i)) hx small
  have sy : T.Stable y := by simpa only [Stable,T.constD] using hs
  let a : T.Seq n := ⟨y,sy⟩
  refine ⟨a,?_⟩
  intro ε h
  obtain ⟨k,hk⟩ := small _ (half_pos h)
  obtain ⟨l,hl⟩ := T.dense a _ (half_pos h)
  refine ⟨max k l, fun i hi => (T.seqTable.dTri _ (T.const (y i)) _).trans_lt ?_⟩
  exact (add_lt_add (hk i (by omega)) (hl i (by omega))).trans_eq (add_halves _)

lemma converges {x : ℕ → U n} {a : U n} (h : T.Approaches x a) :
    Tendsto (fun i => T.r (x i)) atTop (𝓝 (T.r a)) := by
  refine Metric.tendsto_atTop.mpr fun ε he => ?_
  obtain ⟨k,hk⟩ := h ε he
  refine ⟨k,fun i hi => ?_⟩
  rw [Real.dist_eq]
  exact (T.rBound _ _).trans_lt (hk i hi)

lemma orderClosed {x y : ℕ → U n} {a b : U n} (h : T.Approaches x a) (k : T.Approaches y b)
    (le : ∀ᶠ i in atTop, T.representation.rel (x i) ≤ T.representation.rel (y i)) :
    T.representation.rel a ≤ T.representation.rel b := by
  apply (T.representation.inc a b).mpr
  change T.loss a b = 0
  by_contra e
  have pos := half_pos (lt_of_le_of_ne (T.lossLo a b) (Ne.symm e))
  obtain ⟨i,hi⟩ := h _ pos
  obtain ⟨j,hj⟩ := k _ pos
  obtain ⟨m,hm,im,jm⟩ := (le.and ((eventually_ge_atTop i).and (eventually_ge_atTop j))).exists
  have z : T.loss (x m) (y m) = 0 := (T.representation.inc _ _).mp hm
  have l := hi m im
  have r := hj m jm
  unfold d at l r
  linarith only [z,l,r,T.lossLo (x m) a,T.lossLo b (y m),T.lossTri a (x m) b,
    T.lossTri (x m) (y m) b]

lemma fixed (a : U n) : T.Approaches (fun _ => a) a :=
  fun _ h => ⟨0,fun _ _ => (T.dSelf a).trans_lt h⟩

lemma nested {a b : U n} (h : T.representation.rel a ≤ T.representation.rel b) :
    T.d a b = T.r b - T.r a := by
  have eq : T.r (T.meet b a) = T.r a :=
    T.representation.rankEq _ _ (by rw [T.representation.inf,inf_eq_right.mpr h])
  have e : T.loss a b = 0 := (T.representation.inc _ _).mp h
  rw [d,e,zero_add,loss,eq]

#print axioms complete
#print axioms orderClosed
end
end Graviterra.RankForcing.Table
