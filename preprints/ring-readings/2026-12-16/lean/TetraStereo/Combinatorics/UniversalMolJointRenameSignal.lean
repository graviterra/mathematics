import TetraStereo.Combinatorics.UniversalMolJointRenameSweep

/-!
# A continuous orbit reading with one base for every finite system

Take a minimum over every permitted relabelling, including those
that change the truth of a labelled measurement. All the algebraic
features remain algebraic under such a move. The same reading can
therefore compare valid poses from different requests with the same
site indexing and permitted permutations.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage
open Moment

namespace Sweep
noncomputable section

variable {n : ℕ} (G : Scheme n) (t : ℝ) (p q : Fin n → V)

def curve (p : Fin n → V) := read t (values p) (labels n)

theorem nonempty : G.moves.toFinset.Nonempty :=
  ⟨id,List.mem_toFinset.mpr G.identity⟩

def signal (p : Fin n → V) :=
  G.moves.toFinset.inf' (nonempty G) fun g => curve t (p ∘ g)

theorem attained : ∃ g ∈ G.moves, signal G t p = curve t (p ∘ g) := by
  obtain ⟨g,h,e⟩ := Finset.exists_mem_eq_inf' (nonempty G)
    (fun g => curve t (p ∘ g))
  exact ⟨g,List.mem_toFinset.mp h,e⟩

theorem signal_le {g : Fin n → Fin n} (h : g ∈ G.moves) :
    signal G t p ≤ curve t (p ∘ g) :=
  Finset.inf'_le (fun g => curve t (p ∘ g)) (List.mem_toFinset.mpr h)

theorem features_continuous (j : Feature n) :
    Continuous (fun p : Fin n → V => values p j) := by
  rcases j with ⟨i,j⟩|⟨⟨a,b⟩,c,d⟩
  · simp only [values]
    fun_prop
  simp only [values,volumeAt,det]
  fun_prop

theorem continuous_curve : Continuous (curve (n := n) t) := by
  suffices ∀ js, Continuous (fun p : Fin n → V => read t (values p) js) from this (labels n)
  intro js
  induction js with
  | nil => exact continuous_const
  | cons j js ih => exact (features_continuous j).add (continuous_const.mul ih)

theorem continuous_signal : Continuous (signal G t) := by
  apply Continuous.finset_inf'_apply (nonempty G) (f := fun g p => curve t (p ∘ g))
  intro g _
  exact (continuous_curve t).comp (continuous_pi fun i => continuous_apply (g i))

theorem invariant (h : Related G p q) : signal G t p = signal G t q := by
  have le (p q : Fin n → V) (h : Related G p q) : signal G t q ≤ signal G t p := by
    obtain ⟨g,hg,pr⟩ := h
    obtain ⟨k,hk,e⟩ := attained G t p
    rw [e,curve,(values_iff _ _).mpr (proper_comp pr k)]
    exact signal_le G t q (G.comp hg hk)
  exact le_antisymm (le q p h.symm) (le p q h)

theorem reindex (hp : AlgebraicVector (values p)) (g : Fin n → Fin n) :
    AlgebraicVector (values (p ∘ g)) := by
  intro j
  rw [← act_values]
  exact hp _

theorem shifted {g : Fin n → Fin n} (hg : g ∈ G.moves) : Related G (p ∘ g) p :=
  ⟨g,hg,(values_iff _ _).mp rfl⟩

theorem exact_algebraic (ht : Transcendental ℚ t)
    (hp : AlgebraicVector (values p)) (hq : AlgebraicVector (values q)) :
    signal G t p = signal G t q ↔ Related G p q := by
  refine ⟨?_,invariant G t p q⟩
  intro eq
  obtain ⟨g,hg,a⟩ := attained G t p
  obtain ⟨k,hk,b⟩ := attained G t q
  rw [a,b] at eq
  have same := read_injective ht (reindex p hp g) (reindex q hq k) _ (labels_full n) eq
  exact (shifted G p hg).symm.trans
    ((of_proper G ((values_iff _ _).mp same)).trans (shifted G q hk))

theorem exact_replays (ht : Transcendental ℚ t)
    {cs ds : List (Constraint (Fin n))} (hp : Replays cs p) (hq : Replays ds q) :
    signal G t p = signal G t q ↔ Related G p q :=
  exact_algebraic G t p q ht (replay_features hp) (replay_features hq)

theorem exact_finite (ht : Transcendental ℚ t)
    {cs ds : List (Constraint (Fin n))} (fc : FinitePoses cs) (fd : FinitePoses ds)
    (hp : Realizes cs p) (hq : Realizes ds q) :
    signal G t p = signal G t q ↔ Related G p q :=
  exact_replays G t p q ht ((all_replay_iff cs).mpr fc p hp) ((all_replay_iff ds).mpr fd q hq)

end
assert_kernel_only attained
assert_kernel_only signal_le
assert_kernel_only features_continuous
assert_kernel_only continuous_curve
assert_kernel_only continuous_signal
assert_kernel_only invariant
assert_kernel_only exact_algebraic
assert_kernel_only exact_replays
assert_kernel_only exact_finite
end Sweep
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
