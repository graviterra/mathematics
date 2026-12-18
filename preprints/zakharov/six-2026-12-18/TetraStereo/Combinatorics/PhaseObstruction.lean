import TetraStereo.Combinatorics.PhaseMean
import TetraStereo.Combinatorics.PhaseLift
import TetraStereo.Combinatorics.PhaseCompare
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Bounded separating rows for hollow configurations

The separating frequency can be chosen from a fixed finite box, independent
of p, d and X. This proves the obstruction on every patch of a family along
an ultrafilter, without assuming convergence of Haar measures.
-/
namespace Zakharov.Phase
open scoped Classical
open PhaseLift EmptySimplexPacking Filter Finset

variable {ι : Type} [Fintype ι]

def diff {L : ℕ} (a b : ι → Fin (L+1)) (i : ι) : ℤ := (a i).val - ((b i).val : ℤ)

theorem explicitMode {L : ℕ} (x : ι → ℂ) (hx : ∀ i, x i ≠ 0) (a b : ι → Fin (L+1)) :
    mode x (fun i => a i) (fun i => b i) = ∏ i, x i ^ diff a b i := by
  simp only [diff, zpow_sub₀ (hx _), zpow_natCast, div_eq_mul_inv, mode,
    prod_mul_distrib, inv_pow, prod_inv_distrib]

def NullRow {p d : ℕ} (X : ι → Fin d → ZMod p) (r : ι → ℤ) :=
  ∀ g : H X, ∑ i, (r i : ZMod p) * g.val i = 0

theorem finite_box [Nontrivial ι] {θ : ι → ℝ}
    (pos : ∀ i, 0 < θ i) (total : ∑ i, θ i = 1) :
    ∃ L : ℕ, ∀ {p d : ℕ} [NeZero p] {X : ι → Fin d → ZMod p}, Hollow p X →
      ∃ a b : ι → Fin (L+1), NullRow X (diff a b) ∧
        Complex.exp (2 * Real.pi * Complex.I * ∑ i, (θ i : ℂ) * (diff a b i : ℂ)) ≠ 1 := by
  let z := fun i => Complex.exp (2 * Real.pi * Complex.I * (θ i : ℂ))
  have hz (i : ι) : ‖z i‖ = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ i)
    push_cast at h
    unfold z
    convert h using 3
    ring
  obtain ⟨δ,hd,haway⟩ := avoids_phase pos total
  obtain ⟨L,hL⟩ := separate z hz hd
  refine ⟨L, ?_⟩
  intro p d _ X hX
  letI : Fintype (H X) := Fintype.ofFinite _
  obtain ⟨a,b,ann,non⟩ := hL (phase X) (phase_add X) (phase_norm X)
    (fun g => haway hX g.val (H_const X g) (H_coord X g))
  refine ⟨a,b,?_,?_⟩
  · intro g
    apply (phase_relation X _ g).mp
    rw [← explicitMode (phase X g) (fun i => Complex.exp_ne_zero _)]
    exact ann g
  · rw [explicitMode _ (fun i => Complex.exp_ne_zero _)] at non
    apply ne_of_eq_of_ne _ non
    simp only [← Complex.exp_int_mul, ← Complex.exp_sum, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

variable {α : Type} {p : α → ℕ} {d : ℕ}

/-- D on each support is the set of integer rows killing every modular
relation on that support, eventually along the specified ultrafilter. -/
def rows (u : Ultrafilter α) (X : ∀ j, ι → Fin d → ZMod (p j)) : BoundedRows ι :=
  fun I r => ∀ᶠ j in (u : Filter α),
    NullRow (fun i : Subtype I => X j i.val) (fun i => r i.val)

theorem obstruction (u : Ultrafilter α) (X : ∀ j, ι → Fin d → ZMod (p j))
    (hp : ∀ j, p j ≠ 0) (h : ∀ j, Hollow (p j) (X j)) :
    HaarObstruction (rows u X) := by
  intro w hw
  let I := w.imageSupport
  letI : Nontrivial (Subtype I) := w.nontrivial_support
  obtain ⟨θ,hpθ,h1,hθ⟩ := w.phase_weights_iff
  obtain ⟨L,hL⟩ := finite_box hpθ h1
  let Y (j : α) (i : Subtype I) := X j i.val
  have hy (j : α) : Hollow (p j) (Y j) := by
    intro f hf i k
    exact Subtype.ext (h j (fun s => (f s).val) hf i k)
  have pick : ∀ᶠ j in (u : Filter α), ∃ a b : Subtype I → Fin (L+1),
      NullRow (Y j) (diff a b) ∧
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (θ i : ℂ) * (diff a b i : ℂ)) ≠ 1 := by
    refine Eventually.of_forall fun j => ?_
    letI : NeZero (p j) := ⟨hp j⟩
    exact hL (hy j)
  obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp pick
  obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp ha
  let r (i : ι) := if t : I i then diff a b ⟨i,t⟩ else 0
  have er (i : Subtype I) : r i.val = diff a b i := dif_pos i.property
  have hr : rows u X I r := by
    change ∀ᶠ j in (u : Filter α), NullRow (Y j) (fun i => r i.val)
    simp_rw [er]
    exact hb.mono fun _ hh => hh.1
  have he := (hθ r).mpr (hw r hr)
  obtain ⟨_,_,bad⟩ := hb.exists
  apply bad
  simpa only [er] using he

assert_kernel_only finite_box
assert_kernel_only obstruction
end Zakharov.Phase
