import TetraStereo.Combinatorics.UniversalMolJointFiber
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Open comparisons on arbitrary poses have algebraic replays

A pose satisfying any list of the geometric constraints is a limit of
valid replays having algebraic Cartesian coordinates. Hence simultaneous
strict inequalities on continuous readings of a pair of valid poses can
be witnessed on exact replays. This need not hold at equality.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Archive
open Universal Universal.Cell HexagonStrip HexagonCage Moment Lens.Transport Filter Set
open scoped Topology

variable {n : ℕ} {cs : List (Constraint (Fin n))} {p : Fin n → V}

def Exact (cs : List (Constraint (Fin n))) (p : Fin n → V) :=
  Replays cs p ∧ ∀ i j, IsAlgebraic ℚ (p i j)

theorem Exact.fit (h : Exact cs p) : Realizes cs p := ((replays_iff _ _).mp h.1).1

theorem approximate (fit : Realizes cs p) {ε : ℝ} (pos : 0 < ε) :
    ∃ q, Exact cs q ∧ ∀ i j, |q i j - p i j| < ε := by
  choose l hl using fun k => exists_rat_btwn (sub_lt_self (encode p k) pos)
  choose u hu using fun k => exists_rat_btwn (lt_add_of_pos_right (encode p k) pos)
  let box : Formula (Coord (Fin n)) := Formula.all (coordinates (List.finRange n)) fun k =>
    (Formula.lt (.rat (l k)) (.var k)).and (.lt (.var k) (.rat (u k)))
  have b : box.Holds (encode p) := by
    rw [Formula.holds_all]
    exact fun k _ => ⟨(hl k).2,(hu k).1⟩
  obtain ⟨q,rep,bq,alg⟩ := replay_refine fit b
  refine ⟨q,⟨rep,alg⟩,fun i j => ?_⟩
  obtain ⟨lo,hi⟩ := (Formula.holds_all _ _ _).mp bq (i,j)
    (covers_coordinates _ List.mem_finRange _)
  have vl : encode p (i,j) - ε < encode q (i,j) := (hl (i,j)).1.trans lo
  have vu : encode q (i,j) < encode p (i,j) + ε := lt_trans hi (hu (i,j)).2
  change |encode q (i,j) - encode p (i,j)| < ε
  rw [abs_lt]
  constructor <;> linarith

theorem sequence (fit : Realizes cs p) :
    ∃ q : ℕ → (Fin n → V), (∀ k, Exact cs (q k)) ∧
      Tendsto q atTop (𝓝[Realizes cs] p) := by
  choose q good close using fun k : ℕ => approximate fit
    (show 0 < 1/((k:ℝ)+1) by positivity)
  refine ⟨q,good,tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun k => (good k).fit⟩⟩
  refine tendsto_pi_nhds.mpr (fun i => ?_)
  have t : Tendsto (fun k j => q k i j) atTop (𝓝 (fun j => p i j)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds pos)] with k hk
    rw [Real.dist_eq]
    exact (close k i j).trans hk
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp t

theorem open_pairs {X : Type*} [TopologicalSpace X]
    {f : ((Fin n → V) × (Fin n → V)) → X}
    (cont : ContinuousOn f (Set.prod (Realizes cs) (Realizes cs))) {U : Set X} (op : IsOpen U) :
    (∃ p q, Realizes cs p ∧ Realizes cs q ∧ f (p,q) ∈ U) ↔
      ∃ p q, Exact cs p ∧ Exact cs q ∧ f (p,q) ∈ U := by
  constructor
  · rintro ⟨p,q,hp,hq,h⟩
    obtain ⟨a,ok,t⟩ := sequence hp
    obtain ⟨b,m,u⟩ := sequence hq
    have s : Tendsto (fun k => (a k,b k)) atTop (𝓝[Set.prod (Realizes cs) (Realizes cs)] (p,q)) := by
      exact tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_nhdsWithin_iff.mp t).1.prodMk_nhds (tendsto_nhdsWithin_iff.mp u).1,
          Eventually.of_forall fun k => ⟨(ok k).fit,(m k).fit⟩⟩
    obtain ⟨k,e⟩ := (((cont (p,q) ⟨hp,hq⟩).tendsto.comp s).eventually (op.mem_nhds h)).exists
    exact ⟨_,_,ok k,m k,e⟩
  rintro ⟨p,q,hp,hq,h⟩
  exact ⟨p,q,hp.fit,hq.fit,h⟩

theorem close_far {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : (Fin n → V) → X} {g : (Fin n → V) → Y}
    (cf : ContinuousOn f (Realizes cs)) (cg : ContinuousOn g (Realizes cs)) (d r : ℝ) :
    (∃ p q, Realizes cs p ∧ Realizes cs q ∧ dist (f p) (f q) < d ∧ r < dist (g p) (g q)) ↔
      ∃ p q, Exact cs p ∧ Exact cs q ∧ dist (f p) (f q) < d ∧ r < dist (g p) (g q) := by
  let pair (p : (Fin n → V) × (Fin n → V)) := (dist (f p.1) (f p.2),dist (g p.1) (g p.2))
  have fst : MapsTo Prod.fst (Set.prod (Realizes cs) (Realizes cs)) (Realizes cs) :=
    fun _ h => h.1
  have snd : MapsTo Prod.snd (Set.prod (Realizes cs) (Realizes cs)) (Realizes cs) :=
    fun _ h => h.2
  have h : ContinuousOn pair (Set.prod (Realizes cs) (Realizes cs)) :=
    (continuous_dist.comp_continuousOn ((cf.comp continuous_fst.continuousOn fst).prodMk
      (cf.comp continuous_snd.continuousOn snd))).prodMk
    (continuous_dist.comp_continuousOn ((cg.comp continuous_fst.continuousOn fst).prodMk
      (cg.comp continuous_snd.continuousOn snd)))
  exact open_pairs h (isOpen_Iio.prod isOpen_Ioi : IsOpen (Iio d ×ˢ Ioi r))

assert_kernel_only approximate
assert_kernel_only sequence
assert_kernel_only open_pairs
assert_kernel_only close_far

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Archive
