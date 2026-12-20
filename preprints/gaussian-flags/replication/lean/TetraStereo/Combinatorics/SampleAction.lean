import TetraStereo.Combinatorics.MoveAction
import TetraStereo.Combinatorics.PassageAll
import TetraStereo.Combinatorics.GridStandard

/-! # A moving relabeling acts on the entire bounded sample space

The finite permutations can vary without any convergence condition.
Apply them to raw samples first. Radial correction occurs afterwards,
so the arbitrary fallback direction at a zero radius causes no problem.
-/
namespace Graviterra.Passage.Sample
open Filter Topology RankForcing RankForcing.Table GridMetric Replication SignedOrbit
noncomputable section
variable {S : SignedSelection.Rules} (h : SignedSelection.Output S)
local notation "E" => realized S
local notation "X" => universeOf h
local notation "Y" => Family.series (universeOf h)

theorem stage_ext {a b : Sample h} (e : ∀ k, a.atStage k = b.atStage k) : a = b := by
  cases a; cases b
  congr 1
  exact funext e

def turn (g : ℕ → Perm) (a : Sample h) : Sample h where
  atStage k := relabel h (g k) (a.atStage k)
  member k := hullRelabel (a.member k) _
  bounded := by
    obtain ⟨C,u⟩ := a.bounded
    refine ⟨C,u.mono fun k le => ?_⟩
    let σ : Term.rankPermutations S := ⟨rename (g k),h.action _⟩
    have e := (rigid σ).iso (a.atStage k) (origin (E))
    rw [show act σ (origin (E)) = origin (E) from (rigid σ).zero] at e
    exact (congrArg Real.sqrt e).trans_le le

theorem turn_one (a : Sample h) : turn h 1 a = a := by
  apply stage_ext
  intro k
  change act (R := S) ⟨rename 1,h.action 1⟩ _ = _
  rw [show (⟨rename 1,h.action 1⟩ : Term.rankPermutations S) = 1 from
    Subtype.ext rename_one,act_one]

theorem turn_mul (g f : ℕ → Perm) (a : Sample h) :
    turn h (g*f) a = turn h g (turn h f a) :=
  stage_ext h fun k => relabel_mul h (g k) (f k) (a.atStage k)

def rotate (g : ℕ → Perm) : Equiv.Perm (Sample h) where
  toFun := turn h g
  invFun := turn h g⁻¹
  left_inv a := by rw [← turn_mul,inv_mul_cancel,turn_one]
  right_inv a := by rw [← turn_mul,mul_inv_cancel,turn_one]

theorem admitted (g : ℕ → Perm) : rotate h g ∈ (Y).movesGroup along := by
  let σ : ℕ → Term.rankPermutations S := fun k => ⟨rename (g k),h.action _⟩
  apply Series.global_move _ _ _ σ
  intro a
  let b := turn h g a
  have z : Tendsto (fun k => sq (E) (b.atStage k) (act (σ k) (a.atStage k))) along (𝓝 0) := by
    change Tendsto (fun k => sq (E) (b.atStage k) (b.atStage k)) along _
    simp only [sq_same]
    exact tendsto_const_nhds
  refine sq_perturb (E) le_rfl z ?_ ?_
  · exact ((X).almost b).congr' (Eventually.of_forall fun k => sq_symm _ _ _)
  exact ((X).almost a).congr' (Eventually.of_forall fun k =>
    (sq_symm _ _ _).trans ((rigid (σ k)).iso (a.atStage k) ((X).fixed k a)).symm)

def rotations : (ℕ → Perm) →* (Y).movesGroup along where
  toFun g := ⟨rotate h g,admitted h g⟩
  map_one' := Subtype.ext (Equiv.ext (turn_one h))
  map_mul' g f := Subtype.ext (Equiv.ext (turn_mul h g f))

def action : (ℕ → Perm) →* Term.rankPermutations (Y).target :=
  (Y).rankMove.comp (rotations h)

theorem action_read (g : ℕ → Perm) (a : Sample h) :
    act (action h g) ((Y).reading a) = (Y).reading (turn h g a) :=
  (Y).move_reading (rotations h g) _

#print axioms turn
#print axioms admitted
#print axioms action
#print axioms action_read
end
end Graviterra.Passage.Sample
