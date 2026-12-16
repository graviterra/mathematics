import TetraStereo.Combinatorics.UniversalPoseBasic
import TetraStereo.Combinatorics.UniversalPoseSkewAxis

/-! # Three-pose tests through a fixed pair of nonparallel axes

Each triple containing the chosen pair has the same oriented normal.
In particular the criterion works at zero margin when strict positivity
is still required and does not depend on transverse compactness.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip Twist
open scoped InnerProductSpace

variable {P : Type} {a : P → V} {r : P → Fin 4 → V} {t : ℝ} {p q : P}

theorem Fits.norm {b : V} {s : Fin 4 → V} {m : V} (h : Fits b s t m) :
    ‖m‖ = 1 := by
  nlinarith only [h.2.2.1,norm_nonneg m]

theorem skew_unique {m n : V} (ne : cp (a p) (a q) ≠ 0)
    (mp : Fits (a p) (r p) t m) (mq : Fits (a q) (r q) t m)
    (np : Fits (a p) (r p) t n) (nq : Fits (a q) (r q) t n) : m = n :=
  skew_oriented ne mp.2.1 mq.2.1 mp.norm (mp.2.2.2 0).1
    np.2.1 nq.2.1 np.norm (np.2.2.2 0).1

theorem skew_through (ne : cp (a p) (a q) ≠ 0) :
    Common a r t ↔ ∀ u, ∃ m, Fits (a p) (r p) t m ∧
      Fits (a q) (r q) t m ∧ Fits (a u) (r u) t m := by
  constructor
  · rintro ⟨m,h⟩ u
    exact ⟨m,h p,h q,h u⟩
  intro h
  obtain ⟨m,mp,mq,_⟩ := h p
  refine ⟨m,fun u => ?_⟩
  obtain ⟨n,np,nq,nu⟩ := h u
  rw [skew_unique ne mp mq np nq]
  exact nu

theorem skew (ne : cp (a p) (a q) ≠ 0) (h : TripleFit a r t) : Common a r t :=
  (skew_through ne).mpr (h p q)

assert_kernel_only Fits.norm
assert_kernel_only skew_unique
assert_kernel_only skew_through
assert_kernel_only skew
end TetraStereo.Combinatorics.Universal.Pose
