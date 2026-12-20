import TetraStereo.Combinatorics.LossMotionExact

/-! # Independent simultaneous alphabet relabelings on disjoint placements

A relabeling fixes every located flag on a disjoint support. Two
alphabet actions on disjoint placements therefore combine into a
single action implementing both sets of schedules, even if the two
alphabets and the two clocks have different sizes.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix FrameRoute GridMetric SignedSelection
  RankForcing RankForcing.Table SignedOrbit
noncomputable section
variable {S : Rules} (h : Output S)
local notation "E" => realized S

theorem fixed_off {s t : Finset ℕ} {R : GridMetric.Flag (termRank S)}
    (r : Located h t R) {f : Perm} (w : Within s f.val) (d : Disjoint t s) :
    relabel h f R = R := by
  let σ : Term.rankPermutations S := ⟨rename f,h.action _⟩
  induction r with
  | zero => exact (rigid σ).zero
  | basic p =>
    unfold GridMetric.relabel
    rw [primitiveAct,supported_fixed p w d]
  | @scaled A c _ pc ih =>
    rw [show relabel h f (scale (E) c A) = scale (E) c (relabel h f A) from
      (rigid σ).scale _ pc _,ih]
  | add _ _ ih jh =>
    unfold GridMetric.relabel at ih jh ⊢
    rw [act_add,ih,jh]

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (c d : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
    (v : ∀ k, Fin (d.width k (card B)) ↪ ℕ)
    (f : Equiv.Perm A) (g : Equiv.Perm B)

theorem joint_motion (k : ℕ) (dis : Disjoint (Finset.univ.map (u k)) (Finset.univ.map (v k))) :
    let z := motion c u f k * motion d v g k
    (∀ {P : ℝ → Setoid A} (p : Path P), (recode h c u f p).atStage k =
      relabel h z ((sample h c u p).atStage k)) ∧
    (∀ {Q : ℝ → Setoid B} (q : Path Q), (recode h d v g q).atStage k =
      relabel h z ((sample h d v q).atStage k)) := by
  dsimp only
  constructor
  · intro P p
    rw [recode_stage,relabel_mul]
    have l : Located h (Finset.univ.map (u k)) ((sample h c u p).atStage k) :=
      ((Classical.choice (exists_code p)).package c u).located h (fun _ => 1) k
    rw [fixed_off h l (motion_scope d v g k) dis]
  intro Q q
  rw [relabel_mul,← recode_stage,fixed_off h (recode_located h d v g q k) (motion_scope c u f k)
    dis.symm]

#print axioms fixed_off
#print axioms joint_motion
end
end Graviterra.LossGrid
