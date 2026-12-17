import TetraStereo.Combinatorics.UniversalMolJointPoseField
import TetraStereo.Combinatorics.UniversalMolJointRoot

/-!
# Exact completions of partial measurements

Hold any chosen squared distances and signed determinants fixed. An exact
polynomial-root replay exists precisely when each retained value is
algebraic, provided the measured pose satisfies the request.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonStrip HexagonCage Moment Lens.Transport

variable {n : ℕ} {cs : List (Constraint (Fin n))} {p : Fin n → V}

theorem replay_features (h : Replays cs p) (j : Feature n) :
    IsAlgebraic ℚ (values p j) := by
  have alg := ((replays_iff _ _).mp h).2
  rcases j with ⟨i,j⟩|⟨⟨o,i⟩,j,k⟩
  · exact alg i j
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [values,sq]
  exact mem_algebraicClosure_iff.mp (Axis.volume_product_mem (p := p)
    (fun a b => mem_algebraicClosure_iff.mpr (alg a b)) o i j k o i j k)

theorem replay_refine (fit : Realizes cs p) {g : Formula (Coord (Fin n))}
    (hit : g.Holds (encode p)) :
    ∃ q, Replays cs q ∧ g.Holds (encode q) ∧ ∀ i j, IsAlgebraic ℚ (q i j) := by
  have sat : ((query cs).and g).Sat := ⟨encode p,encoded cs fit,hit⟩
  obtain ⟨_,_,⟨ρ,hρ,_⟩,good⟩ := (Choice.extract_exact
    (covers_coordinates (List.finRange n) List.mem_finRange) _).mp sat
  obtain ⟨⟨ok,keep⟩,alg⟩ := good ρ hρ
  have h (i j) : IsAlgebraic ℚ (decode ρ i j) := alg (i,j)
  exact ⟨decode ρ,(replays_iff _ _).mpr
    ⟨(compile_iff _ _ _ List.mem_finRange).mp ok,alg_table h⟩,keep,h⟩

def agrees (js : List (Feature n)) (p q : Fin n → V) :=
  ∀ j ∈ js, values p j = values q j

private theorem guards {js : List (Feature n)} (alg : ∀ j ∈ js, IsAlgebraic ℚ (values p j)) :
    ∃ g : Formula (Coord (Fin n)), ∀ q, g.Holds (encode q) ↔ agrees js p q := by
  induction js with
  | nil => exact ⟨.top,by simp [agrees]⟩
  | cons j js ih =>
    obtain ⟨g,h⟩ := ih fun k m => alg k (List.mem_cons_of_mem _ m)
    obtain ⟨a,b⟩ := Hinge.alg_exact (feature j) (alg j List.mem_cons_self)
    refine ⟨a.and g,fun q => ?_⟩
    rw [Formula.Holds,h,b,feature_eval,decode_encode,eq_comm]
    simp [agrees]

theorem replay_fiber (fit : Realizes cs p) (js : List (Feature n)) :
    (∃ q, Replays cs q ∧ agrees js p q) ↔ ∀ j ∈ js, IsAlgebraic ℚ (values p j) := by
  constructor
  · rintro ⟨q,h,e⟩ j hj
    rw [e j hj]
    exact replay_features h j
  intro a
  obtain ⟨g,h⟩ := guards a
  obtain ⟨q,rep,s,_⟩ := replay_refine fit ((h p).mpr fun _ _ => rfl)
  exact ⟨q,rep,(h q).mp s⟩

theorem replay_dense_fiber (fit : Realizes cs p) {js : List (Feature n)}
    (a : ∀ j ∈ js, IsAlgebraic ℚ (values p j)) {ε : ℝ} (pos : 0 < ε) :
    ∃ q, Replays cs q ∧ agrees js p q ∧ ∀ i j, |q i j - p i j| < ε := by
  obtain ⟨g,h⟩ := guards a
  choose l hl using fun k => exists_rat_btwn (sub_lt_self (encode p k) pos)
  choose u hu using fun k => exists_rat_btwn (lt_add_of_pos_right (encode p k) pos)
  let box : Formula (Coord (Fin n)) := Formula.all (coordinates (List.finRange n)) fun k =>
    (Formula.lt (.rat (l k)) (.var k)).and (.lt (.var k) (.rat (u k)))
  have b : box.Holds (encode p) := by
    rw [Formula.holds_all]
    exact fun k _ => ⟨(hl k).2,(hu k).1⟩
  obtain ⟨q,rep,⟨eq,bq⟩,_⟩ := replay_refine fit (g := g.and box)
    ⟨(h p).mpr (fun _ _ => rfl),b⟩
  refine ⟨q,rep,(h q).mp eq,fun i j => ?_⟩
  obtain ⟨lo,hi⟩ := (Formula.holds_all _ _ _).mp bq (i,j)
    (covers_coordinates _ List.mem_finRange _)
  have vl : encode p (i,j) - ε < encode q (i,j) := (hl (i,j)).1.trans lo
  have vu : encode q (i,j) < encode p (i,j) + ε := lt_trans hi (hu (i,j)).2
  change |encode q (i,j) - encode p (i,j)| < ε
  rw [abs_lt]
  constructor <;> linarith

assert_kernel_only replay_features
assert_kernel_only replay_refine
assert_kernel_only replay_fiber
assert_kernel_only replay_dense_fiber
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
