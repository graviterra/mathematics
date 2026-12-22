import TetraStereo.Gaussian.MatrixSlotsLeading

/-!
# Graviterra — the invariant array of a bivariate relation

Rows track the orbit generator, columns track the proposed new field
element. A single coefficient equation modulo Q closes the array.
Zero initial rows force the entire last row to vanish modulo Q.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat Function ScalarTable ScalarTerms
open Residual

variable {S : Hat.System} {J L : Type} [Field L] {D : Old (Space S)}
  {R : Set (J ⊕ J → Space S)} {k d : ℕ}
  {g : L →+* AddMonoid.End (Space S)}
  {Q : Set (J → Space S)} {x : L}
  {c : Fin (d+1) → Fin (k+1) → L}

abbrev Grid (d k : ℕ) (J : Type) := Rows d (Rows k J)

def combine (g : L →+* AddMonoid.End (Space S))
    (c : Fin (d+1) → Fin (k+1) → L) :
    (Grid d k J → Space S) →+ (J → Space S) :=
  ∑ i, weighted (g ∘ c i) (fun a j => (i,a,j))

lemma combination (w : Grid d k J → Space S) :
    combine g c w = ∑ i, evaluate g (c i) (row i w) := by
  rw [combine,Shear.OrbitTest.sum_eval]
  refine Finset.sum_congr rfl fun i _ => ?_
  funext j
  rw [weighted_at,evaluate,weighted_at]
  rfl

def arrays (R : Set (J ⊕ J → Space S)) (g : L →+* AddMonoid.End (Space S))
    (D : Old (Space S)) (Q : Set (J → Space S))
    (c : Fin (d+1) → Fin (k+1) → L) (x : L) :=
  allRows (path (span D (solution R (g x))) R k) d ∩ (combine g c ⁻¹' Q)

variable (A : Acts D g) (r : Relation D Q R)
  (hc : ∀ i j, Central (ambient S) (g (c i j)))

include r hc in
theorem invariant_arrays [Fintype J] : Guard D (arrays R g D Q c x) := by
  have m : Map D (combine g c : (Grid d k J → Space S) →+ (J → Space S)) :=
    Map.sum _ (fun i => central_row (T := g ∘ c i) (hc i)
      (fun a j => (i,a,j))) Finset.univ
  exact (all_guard (r.paths (guarded _ _) k) d).cap (m.preimage r.bottom)

include A r in
lemma initial (w : Grid d k J → Space S) (hw : ∀ i, row i w ∈ allRows Q k) :
    w ∈ arrays R g D Q c x := by
  refine ⟨fun i => r.path_base (fun _ h => into (A.bottom r h)) (hw i),?_⟩
  change combine g c w ∈ Q
  rw [combination]
  exact r.bottom.sum _ (fun i => A.bottom_row r.bottom (c i) (hw i)) _

include A r hc in
lemma final_row [Fintype J] (ne : value (c (Fin.last d)) x ≠ 0)
    (w : Grid d k J → Space S) (hw : w ∈ arrays R g D Q c x)
    (z : ∀ i : Fin d, row i.castSucc w = 0) : row (Fin.last d) w ∈ allRows Q k := by
  apply A.leading r (hc (Fin.last d)) ne (hw.1 (Fin.last d))
  have h : combine g c w ∈ Q := hw.2
  rw [combination,Fin.sum_univ_castSucc] at h
  simpa only [z,_root_.map_zero,Finset.sum_const_zero,zero_add] using h

#print axioms combination
#print axioms invariant_arrays
#print axioms initial
#print axioms final_row

end Graviterra.MatrixSlots.Fixed
