import TetraStereo.Combinatorics.GeoClassMatrix
import TetraStereo.Combinatorics.GeoClassSpan

/-!
# Gluing finitely many prescribed frames, in all dimensions

For each possible support choose a frame of integer rows. The rows may
include zeros. Every frame is required to contain the relevant separating
rows in its rational span. A fixed linear combination of shared heights and
base rows with an invertible modular transition to each frame suffices.
There is no need to choose polynomial witnesses over infinite fields.
-/

namespace Zakharov
open Finset Filter Specialize
open scoped Classical

variable {ι κ γ : Type} [Fintype κ] {d e n : ℕ}

theorem Comparison.frame {w : Comparison ι} (A : Matrix κ κ ℤ) (hA : A.det ≠ 0)
    (R : κ → ι → ℤ) (h : ∀ a, w.agrees (fun i => ∑ b, A a b * R b i)) :
    ∀ b, w.agrees (R b) := by
  intro b
  have hu := Comparison.sum_rows univ
    (fun a i => A.adjugate b a * ∑ t, A a t * R t i)
    (fun a => (h a).scale _)
  apply Comparison.agrees.cancel hA
  apply hu.congr
  intro i
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  have he (t : κ) : (∑ a, A.adjugate b a * A a t) = (A.adjugate * A) b t := Matrix.mul_apply.symm
  simp_rw [← sum_mul,he,Matrix.adjugate_mul]
  simp [Matrix.one_apply]

theorem Comparison.span {w : Comparison ι} {R : κ → ι → ℤ} {r : ι → ℤ}
    (h : ∀ b, w.agrees (R b)) (g : Span R w.imageSupport r) : w.agrees r := by
  obtain ⟨k,hk,a,ha⟩ := g
  apply Comparison.agrees.cancel hk
  apply (Comparison.sum_rows univ (fun j i => a j * R j i) (fun j => (h j).scale _)).congr
  exact fun i => (ha _ ⟨i,rfl⟩).symm

/-- A shared integer height system induces all frame constraints on every
comparison supported in the corresponding region. -/
theorem Specialize.Plan.recovers {P : Plan ι (Fin e) κ γ} {c : ℤ}
    {x : Fin e → ι → ℤ} {A : γ → Matrix κ κ ℤ} (hs : P.Solved c x A)
    {w : Comparison ι} (g : γ) (hw : w.On (P.region g))
    (hb : ∀ a, w.agrees (P.B g a)) (hx : ∀ j, w.agrees (x j)) :
    ∀ a, w.agrees (P.R g a) := by
  apply Comparison.frame (A g) (hs.2.1 g)
  intro a
  apply (((hb a).scale c).plus
    (Comparison.sum_rows univ (fun j i => P.N g a j * x j i) (fun j => (hx j).scale _))).congr
  intro i
  exact hs.2.2 g a _ (hw i)

namespace Family
variable [Fintype γ]

def joinRows (b : Configuration ι d) (x : Fin e → ι → ℤ) : Configuration ι (d+e) :=
  fun i j => Sum.elim (b i) (fun t => x t i) (finSumFinEquiv.symm j)

/-- The patch criterion allows any number of prescribed directions if their
normalized representatives are independent of the prime. -/
theorem patches (f : Family (d+e) n) (b : Configuration (Fin n) d)
    (P : Plan (Fin n) (Fin e) κ γ)
    (base : ∀ g a, Generated b (P.region g) (P.B g a))
    (cover : ∀ w : Comparison (Fin n), (∀ j, w.agrees (fun i => b i j)) →
      ∃ g : γ, w.On (P.region g) ∧
        ∀ r, f.data w.imageSupport r → Span (P.R g) w.imageSupport r)
    (modular : ∀ᶠ j in (u : Filter ℕ), P.Modular (f.p j)) :
    ∃ x : Fin e → Fin n → ℤ, UnitConfig (joinRows b x) := by
  have many (M : ℕ) : ∃ p, M < p ∧ Nat.Prime p ∧ P.Modular p := by
    have large : ∀ᶠ j in (u : Filter ℕ), M < j :=
      (eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)
    obtain ⟨j,hj,h⟩ := (large.and modular).exists
    exact ⟨f.p j,hj.trans_le (f.grows j),f.prime j,h⟩
  obtain ⟨_,x,_,hs⟩ := P.specialize many
  refine ⟨x, fun w he => ?_⟩
  have hb (j : Fin d) : w.agrees (fun i => b i j) := by
    simpa only [joinRows,Equiv.symm_apply_apply,Sum.elim_inl] using he (finSumFinEquiv (.inl j))
  have hx (k : Fin e) : w.agrees (x k) := by
    simpa only [joinRows,Equiv.symm_apply_apply,Sum.elim_inr] using he (finSumFinEquiv (.inr k))
  obtain ⟨g,hw,hr⟩ := cover w hb
  have h := P.recovers hs g hw (fun a => (base g a).agrees hw hb) hx
  apply f.obstruction w
  intro r hD
  exact (Comparison.span h (hr r hD)).integral

end Family

assert_kernel_only Comparison.frame
assert_kernel_only Family.patches
end Zakharov
