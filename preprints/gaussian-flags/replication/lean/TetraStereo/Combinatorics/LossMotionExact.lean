import TetraStereo.Combinatorics.LossMotionChart

/-! # Exact stage schedules, including repeated changes of numbering

All statements before the final readout hold on the full binary cube.
The same support and action apply to arbitrary paths and source codes.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix FrameRoute GridMetric SignedSelection
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A] {P : ℝ → Setoid A}
    {S : Rules} (h : Output S) (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
    (f : Equiv.Perm A)

namespace Code
variable (B : Code P)

def moved : Passage.Sample h := (B.package c u).sample h (fun k => (c.code A k).act f)

theorem chain_stage (g : Equiv.Perm A) (k : ℕ) :
    (B.moved h c u (f*g)).atStage k =
      relabel h (motion c u f k) ((B.moved h c u g).atStage k) := by
  let X := B.package c u
  change schedule h (u k) ((c.code A k).act (f*g) * X.base k) (X.rows.x k) =
    relabel h (motion c u f k)
      (schedule h (u k) ((c.code A k).act g * X.base k) (X.rows.x k))
  rw [map_mul,mul_assoc]
  unfold schedule mixed motion
  rw [lifted_mul,relabel_mul]

theorem motion_stage (k : ℕ) :
    (B.moved h c u f).atStage k = relabel h (motion c u f k)
      (((B.package c u).sample h (fun _ => 1)).atStage k) := by
  have w := B.chain_stage h c u f 1 k
  rw [mul_one] at w
  simpa only [moved,map_one] using w

theorem renumber_schedule (k : ℕ) :
    (B.moved h c u f).atStage k = schedule h (u k) (B.recodedChart c f k).symm
      ((B.renumber f).scores c k) := by
  rw [B.motion_stage,B.exact_stage,B.chart_exact]
  unfold schedule mixed motion
  rw [lifted_mul,relabel_mul]
  rfl

theorem renumber_value :
    (Passage.universeOf h).series.reading (B.moved h c u f) = (B.renumber f).value c h u := by
  refine B.transport (B.renumber f) c h u f ?_ (fun _ => 1)
  intro t x y
  change (P t).r x y ↔ (P t).r (f.symm (f x)) (f.symm (f y))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

#print axioms chain_stage
#print axioms motion_stage
#print axioms renumber_schedule
#print axioms renumber_value
end Code

theorem recode_chart (p : Path P) (k : ℕ) :
    let B := Classical.choice (exists_code p)
    (recode h c u f p).atStage k =
      schedule h (u k) (B.recodedChart c f k).symm ((B.renumber f).scores c k) :=
  (Classical.choice (exists_code p)).renumber_schedule h c u f k

theorem recode_located (p : Path P) (k : ℕ) :
    Located h (Finset.univ.map (u k)) ((recode h c u f p).atStage k) :=
  ((Classical.choice (exists_code p)).package c u).located h (fun l => (c.code A l).act f) k

#print axioms recode_chart
#print axioms recode_located
end
end Graviterra.LossGrid
