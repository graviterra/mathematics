import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityRealize

/-! # One-edge physical witnesses and coupling invariance -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Transport

variable {R B m ε : ℝ} {Q : Type} [Fintype Q] {q : Q → Row P} {d : ℕ}

theorem cost_congr {a b u v : Atoms R} (ha : a.s = u.s) (hb : b.s = v.s)
    (fa : ∀ g, a.val g = u.val g) (fb : ∀ g, b.val g = v.val g) (n : ℕ) :
    Wpow a b n = Wpow u v n := by
  have eq (l : List Move) : Match a b l ↔ Match u v l := by
    constructor
    · intro p
      exact ⟨fun t ht => by simpa only [ha,hb] using p.legal t ht,
        fun g => (p.src g).trans (fa g),fun g => (p.dst g).trans (fb g)⟩
    · intro p
      exact ⟨fun t ht => by simpa only [ha,hb] using p.legal t ht,
        fun g => (p.src g).trans (fa g).symm,fun g => (p.dst g).trans (fb g).symm⟩
  simp only [Wpow,eq]

structure Witness (a : System P J R) (i : ι) (u : Atoms R) : Prop where
  base : a.base = P
  nodes : a.nodes i = u.s
  val : ∀ g, (a.atoms i).val g = u.val g
  rest : ∀ j, j ≠ i → a.nodes j = ∅

theorem witness (hp : P.toLinearMap.IsSymmetric) (J : ι → X →L[ℝ] Y) (i : ι)
    (u : Atoms R) (hu : ∀ x ∈ u.s, 0 < x) : ∃ a : System P J R, Witness a i u := by
  classical
  let zero : Atoms R := ⟨∅,fun _ => 0,by simp,by simp⟩
  let m := fun j => if j = i then u else zero
  have pos (j : ι) (x : ℝ) (hx : x ∈ (m j).s) : 0 < x := by
    by_cases h : j = i
    · exact hu _ (by simpa [m,h] using hx)
    · simp [m,h,zero] at hx
  obtain ⟨a,h,s,v⟩ := Realization.realize hp J m pos
  exact ⟨a,h,by simpa [m] using s i,fun g => by simpa [m] using v i g,
    fun j hj => by simpa [m,hj,zero] using s j⟩

namespace Witness
variable {a b : System P J R} {i : ι} {u v : Atoms R}

theorem bounded (w : Witness a i u) (hu : u.mass = 1) : a.Bounded 1 := by
  intro j
  by_cases h : j = i
  · subst j
    exact ((w.val _).trans hu).le
  · exact ((a.atoms j).zero (w.rest j h) _).trans_le zero_le_one

theorem gap_other (w : Witness a i u) (z : Witness b i v) (j : ι) (hj : j ≠ i) (k : ℕ) :
    gap (a.atoms j) (b.atoms j) k = 0 := by
  rw [gap,(a.atoms j).zero (w.rest j hj),(b.atoms j).zero (z.rest j hj),sub_self]

theorem gap_self (w : Witness a i u) (z : Witness b i v) (k : ℕ) :
    gap (a.atoms i) (b.atoms i) k = gap u v k := by rw [gap,z.val,w.val,gap]

end Witness

assert_kernel_only cost_congr
assert_kernel_only witness
assert_kernel_only Witness.bounded
assert_kernel_only Witness.gap_other
assert_kernel_only Witness.gap_self
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
