import TetraStereo.Gaussian.Mix
import TetraStereo.Gaussian.Thin
import TetraStereo.Gaussian.Cluster
import TetraStereo.Gaussian.Schedule

/-! A single list attaining all subsequential limits, simultaneously
for every exponent in the open interval. -/
noncomputable section
open Filter Topology Real
namespace Gaussian.Fragment
open Tail Asymptotic
variable {L : Type*} [Lattice L] [OrderBot L] (D : Fragment L)

theorem spectrum (af : ∀ i, Antitone (D.A i)) (ag : ∀ i, Antitone (D.bit i)) :
    ∃ F : ℕ → ℝ → L, (∀ i, Antitone (F i)) ∧
      (∀ i a, D.d (F i a) = upper a) ∧
      (∀ i j, i ≠ j → ∀ a b, D.d (F i a ⊓ F j b) = upper a * upper b) ∧
      ∀ α : ℝ, 1 < α → α < √2 → ∀ x ∈ Set.Icc (0:ℝ) 1,
        ∃ u : ℕ → ℕ, StrictMono u ∧
          Tendsto (fun n => D.d (span F (u n) (level α (u n)))) atTop (𝓝 x) := by
  obtain ⟨b,long⟩ := Schedule.runs
  have anti (i : ℕ) : Antitone (D.mix b i) := by
    unfold mix
    split
    · exact ag i
    · exact af i
  refine ⟨D.mix b,anti,D.mix_unit b,fun _ _ h => D.mix_pair b h,?_⟩
  intro α ha hb x hx
  have ht : Tendsto (fun n : ℕ => n^4) atTop atTop := tendsto_pow_atTop (by norm_num)
  obtain ⟨lf,lg⟩ := D.limits ha hb
  have low := (lf.comp ht).add (Thin.thin ha)
  have high := (lg.comp ht).sub (Thin.thin ha)
  rw [add_zero] at low
  rw [sub_zero] at high
  refine Cluster.fill (r := fun n => D.d (span (D.mix b) n (level α n))) (Thin.vanish ha) (D.jump _ anti (D.mix_unit b) ha)
    ?_ ?_ (fun _ => ⟨D.nonneg _,D.mass _⟩) x hx
  · intro ε he m
    obtain ⟨k,hk⟩ := eventually_atTop.1 (low.eventually (gt_mem_nhds he))
    obtain ⟨n,hn,_,run⟩ := long false (max k m)
    refine ⟨n^4,(le_max_right k m).trans (hn.trans (Nat.le_self_pow (by decide) _)),?_⟩
    have same : ∀ i, n ≤ i → i < n^4 → D.mix b i = D.A i :=
      fun i hi hj => by simp [mix,run i hi hj]
    exact lt_of_le_of_lt (D.cost (D.mix b) D.A (level α (n^4)) (fun i => D.mix_unit b i _) same)
      (hk n ((le_max_left _ _).trans hn))
  · intro ε he m
    obtain ⟨k,hk⟩ := eventually_atTop.1
      (high.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) he)))
    obtain ⟨n,hn,_,run⟩ := long true (max k m)
    refine ⟨n^4,(le_max_right k m).trans (hn.trans (Nat.le_self_pow (by decide) _)),?_⟩
    have same : ∀ i, n ≤ i → i < n^4 → D.bit i = D.mix b i :=
      fun i hi hj => by simp [mix,run i hi hj]
    exact lt_of_lt_of_le (hk n ((le_max_left _ _).trans hn))
      (sub_le_iff_le_add.mpr (D.cost D.bit (D.mix b) (level α (n^4)) (fun i => D.bitLaw i _) same))

#print axioms spectrum
end Gaussian.Fragment
