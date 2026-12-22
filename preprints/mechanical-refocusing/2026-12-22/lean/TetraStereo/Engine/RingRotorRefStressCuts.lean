import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStress

/-! # Invisible stresses as circulations on the untouched subgraph -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Filter Set Refocus
open scoped Topology InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
  {W : Submodule ℝ X} {g f : ι → Y → Y} {x : X}

namespace Incidence
variable (G : Incidence V J) (P : Rows Q J W)

def Stress (c : ι → ℝ) := ∀ v q, ∑ i, P.d q i * G.s v i * c i = 0

/-- An edge can be read across any cut where all other currents vanish.
Here vertex weights also allow for non-unit physical coordinates. -/
theorem cut {c : ι → ℝ} (h : G.Stress P c) (q : Q) (S : Finset V) (b : V → ℝ) :
    ∑ i, (P.d q i * c i) * (∑ v ∈ S, b v * G.s v i) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  calc
    _ = b v * ∑ i, P.d q i * G.s v i * c i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h v q,mul_zero]

theorem bridge {c : ι → ℝ} (h : G.Stress P c) {i : ι}
    (seen : ∃ q, P.d q i ≠ 0) (S : Finset V)
    (cross : ∑ v ∈ S, G.s v i ≠ 0)
    (only : ∀ j, c j ≠ 0 → j ≠ i → ∑ v ∈ S, G.s v j = 0) :
    c i = 0 := by
  classical
  obtain ⟨q,hq⟩ := seen
  have e := G.cut P h q S (fun _ => 1)
  simp only [one_mul] at e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right cross)).resolve_left hq
  · intro j _ hji
    by_cases hj : c j = 0
    · simp [hj]
    rw [only j hj hji,mul_zero]

theorem single {c : ι → ℝ} (h : G.Stress P c) {i : ι} {v : V} {q : Q}
    (hd : P.d q i ≠ 0) (hs : G.s v i ≠ 0)
    (only : ∀ j, j ≠ i → G.s v j ≠ 0 → P.d q j ≠ 0 → c j = 0) : c i = 0 := by
  classical
  have e := h v q
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hd hs)
  · intro j _ hj
    by_cases hv : G.s v j = 0
    · simp [hv]
    by_cases hq : P.d q j = 0
    · simp [hq]
    rw [only j hj hv hq,mul_zero]

/-- Each active pair supplies a row nonzero exactly on its two stars.
For a simple bipartite graph the far end of another edge meeting the
pair sees just that one member of the stars. -/
structure Stars (active : Set ι) where
  L : ι → V
  R : ι → V
  apart : ∀ i j, L i ≠ R j
  inj : ∀ i j, L i = L j → R i = R j → i = j
  left : ∀ i, G.s (L i) i = 1
  right : ∀ i, G.s (R i) i = -1
  ends : ∀ v i, G.s v i ≠ 0 → v = L i ∨ v = R i
  star : ∀ a ∈ active, ∃ q, ∀ i, P.d q i ≠ 0 ↔ L i = L a ∨ R i = R a
  seen : ∀ i, ∃ q, P.d q i ≠ 0

variable {G P} {active : Set ι} (B : G.Stars P active)

def Stars.untouched (B : G.Stars P active) (i : ι) :=
  ∀ a ∈ active, B.L i ≠ B.L a ∧ B.R i ≠ B.R a

theorem Stars.away {c : ι → ℝ} (h : G.Stress P c) {i : ι} (hc : c i ≠ 0) :
    B.untouched i := by
  intro a ha
  obtain ⟨q,hq⟩ := B.star a ha
  have other (e : ι) (hne : e ≠ a) (he : P.d q e ≠ 0) : c e = 0 := by
    rcases (hq e).mp he with he'|he'
    · apply G.single P h he (v := B.R e) (by simp [B.right])
      intro j hj hs hd
      have eq := (B.ends _ _ hs).resolve_left (B.apart _ _).symm
      rcases (hq j).mp hd with l|r
      · exact (hj (B.inj _ _ (l.trans he'.symm) eq.symm)).elim
      exact (hne (B.inj _ _ he' (eq.trans r))).elim
    · apply G.single P h he (v := B.L e) (by simp [B.left])
      intro j hj hs hd
      have eq := (B.ends _ _ hs).resolve_right (B.apart _ _)
      rcases (hq j).mp hd with l|r
      · exact (hne (B.inj _ _ (eq.trans l) he')).elim
      exact (hj (B.inj _ _ eq.symm (r.trans he'.symm))).elim
  have ne : i ≠ a := by
    rintro rfl
    exact hc (G.single P h ((hq _).mpr (Or.inl rfl)) (v := B.L i) (by simp [B.left])
      (fun j hj _ hd => other j hj hd))
  exact ⟨fun l => hc (other i ne ((hq _).mpr (Or.inl l))),
    fun r => hc (other i ne ((hq _).mpr (Or.inr r)))⟩

/-- Specifying a stress on the chords fixes the stress everywhere. No
spectral simplicity, uniform masses or genericity assumption is needed. -/
theorem Stars.chords (C : Set ι)
    (forest : ∀ i, B.untouched i → i ∉ C → ∃ S : Finset V, (∑ v ∈ S, G.s v i) ≠ 0 ∧
      ∀ j, B.untouched j → j ∉ C → j ≠ i → (∑ v ∈ S, G.s v j) = 0)
    {c e : ι → ℝ} (h : G.Stress P c) (k : G.Stress P e)
    (same : ∀ j ∈ C, c j = e j) : c = e := by
  have sub : G.Stress P (fun j => c j - e j) := by
    intro v q
    simp only [mul_sub,Finset.sum_sub_distrib,h v q,k v q,sub_self]
  have cut (i : ι) (hne : c i - e i ≠ 0) : i ∉ C := fun hi => hne (sub_eq_zero.mpr (same i hi))
  funext i
  apply sub_eq_zero.mp
  by_contra hi
  obtain ⟨S,hS,hj⟩ := forest i (B.away sub hi) (cut i hi)
  exact hi (G.bridge P sub (B.seen i) S hS (fun j hc => hj j (B.away sub hc) (cut j hc)))

include B in
theorem Stars.forest
    (cuts : ∀ i, B.untouched i → ∃ S : Finset V, (∑ v ∈ S, G.s v i) ≠ 0 ∧
      ∀ j, B.untouched j → j ≠ i → (∑ v ∈ S, G.s v j) = 0) : G.Free P := by
  intro c h i
  by_contra hi
  obtain ⟨S,hS,hj⟩ := cuts i (B.away h hi)
  exact hi (G.bridge P h (B.seen i) S hS (fun j hc => hj j (B.away h hc)))

theorem Stars.one_side (hs : (∀ i j, B.untouched i → B.untouched j → B.L i = B.L j) ∨
    (∀ i j, B.untouched i → B.untouched j → B.R i = B.R j)) : G.Free P := by
  apply B.forest
  intro i hi
  rcases hs with l|r
  · refine ⟨{B.R i},by simp [B.right],fun j hj ne => ?_⟩
    rw [Finset.sum_singleton]
    by_contra h
    exact ne (B.inj _ _ (l j i hj hi) ((B.ends _ _ h).resolve_left (B.apart _ _).symm).symm)
  · refine ⟨{B.L i},by simp [B.left],fun j hj ne => ?_⟩
    rw [Finset.sum_singleton]
    by_contra h
    exact ne (B.inj _ _ ((B.ends _ _ h).resolve_right (B.apart _ _)).symm (r j i hj hi))

assert_kernel_only Stars.away
assert_kernel_only Stars.chords
assert_kernel_only Stars.forest
assert_kernel_only Stars.one_side
end Incidence
end TetraStereo.Engine.RingSaddle.Passage
end
