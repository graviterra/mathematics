import TetraStereo.Combinatorics.UniversalMolJointRename

/-!
# A finite census with interchangeable labels
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage

variable {n : ℕ} (G : Scheme n)

def Representatives (k : ℕ) (P : (Fin n → V) → Prop) :=
  ∃ p : Fin k → (Fin n → V), (∀ i, P (p i)) ∧
    (∀ i j, Related G (p i) (p j) → i = j) ∧
    ∀ q, P q → ∃ i, Related G q (p i)

def Covered (P : (Fin n → V) → Prop) :=
  ∃ reps : Finset (Fin n → V), (∀ q ∈ reps, P q) ∧
    ∀ p, P p → ∃ q ∈ reps, Related G p q

theorem Representatives.covered {k : ℕ} {P : (Fin n → V) → Prop}
    (h : Representatives G k P) : Covered G P := by
  classical
  obtain ⟨p,hp,_,all⟩ := h
  refine ⟨Finset.univ.image p,?_,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact hp i
  intro q hq
  obtain ⟨i,h⟩ := all q hq
  exact ⟨_,Finset.mem_image_of_mem p (Finset.mem_univ i),h⟩

assert_kernel_only Representatives.covered
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
