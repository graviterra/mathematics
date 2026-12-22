import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassLag

/-!
# Only countably many periods of moving points in a separable isometric flow

A moving point excludes nearby points whose periods are incommensurate
with its own. A countable subcover then suffices. Neither ergodicity nor
a Fourier decomposition is needed.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Metric TopologicalSpace

variable {A ι : Type*} [MetricSpace A] {x : ι → ℝ → A}

/-- The distance to a point with an incommensurate period stays constant.
In particular, the other point must lie at least half the displacement away. -/
theorem separation
    (hc : ∀ i j, Continuous (fun t => dist (x i t) (x j 0)))
    (hi : ∀ i j t s, dist (x i (t+s)) (x j s) = dist (x i t) (x j 0))
    {i j : ι} {h k : ℝ} (hp : Function.Periodic (x i) h)
    (hq : Function.Periodic (x j) k) (hk : Irrational (k/h)) (t : ℝ) :
    dist (x i t) (x i 0) / 2 ≤ dist (x j 0) (x i 0) := by
  have hd : dist (x i t) (x j 0) = dist (x i 0) (x j 0) := by
    refine frozen (hc i j) (pair.mpr hk) ?_ t
    intro u r hr
    rcases mem_insert_iff.mp hr with rfl | hr
    · have hz : x j r = x j 0 := by simpa using hq 0
      simpa only [hz] using hi i j u r
    · rw [mem_singleton_iff.mp hr,hp]
  linarith only [dist_triangle (x i t) (x j 0) (x i 0),hd,dist_comm (x j 0) (x i 0)]

/-- All the possible periods, even allowing a different moving point for
each period. The value zero is included whenever there is any motion. -/
theorem countable_periods [SecondCountableTopology A]
    (hc : ∀ i j, Continuous (fun t => dist (x i t) (x j 0)))
    (hi : ∀ i j t s, dist (x i (t+s)) (x j s) = dist (x i t) (x j 0)) :
    {h : ℝ | ∃ i, Function.Periodic (x i) h ∧ ∃ t, x i t ≠ x i 0}.Countable := by
  let D := {h : ℝ | h ≠ 0 ∧ ∃ i, Function.Periodic (x i) h ∧ ∃ t, x i t ≠ x i 0}
  suffices hd : D.Countable by
    refine (hd.insert 0).mono fun h hh => ?_
    exact (eq_or_ne h 0).imp_right fun hn => ⟨hn,hh⟩
  choose i hp hv using fun h : D => h.property.2
  choose t ht using hv
  let B := fun h : D => ball (x (i h) 0) (dist (x (i h) (t h)) (x (i h) 0) / 2)
  obtain ⟨S,hs,he⟩ := isOpen_iUnion_countable B (fun _ => isOpen_ball)
  refine (hs.biUnion fun h _ => countable_range fun q : ℚ => (q : ℝ) * (h : ℝ)).mono ?_
  intro a ha
  let k : D := ⟨a,ha⟩
  have hb : x (i k) 0 ∈ ⋃ h ∈ S, B h := by
    rw [he]
    exact mem_iUnion.mpr ⟨k,mem_ball_self (half_pos (dist_pos.mpr (ht k)))⟩
  obtain ⟨h,hs',hr⟩ := mem_iUnion₂.mp hb
  have hn : ¬ Irrational ((k : ℝ)/(h : ℝ)) := fun irr =>
    (separation hc hi (hp h) (hp k) irr (t h)).not_gt (mem_ball.mp hr)
  obtain ⟨q,hq⟩ := not_not.mp hn
  exact mem_iUnion₂.mpr ⟨h,hs',q,(eq_div_iff h.property.1).mp hq⟩

assert_kernel_only separation
assert_kernel_only countable_periods

end TetraStereo.Engine.RingSaddle.Passage.Census
end
