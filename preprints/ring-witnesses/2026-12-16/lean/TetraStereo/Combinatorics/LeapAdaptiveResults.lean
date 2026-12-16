import TetraStereo.Combinatorics.LeapAdaptiveLower
import TetraStereo.Combinatorics.LeapAdaptiveCertificates
import TetraStereo.Combinatorics.UniversalRecoverSchedules

/-! # The exact adaptive advantage for four prime periods -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Finset

/-- The pattern is given by an arbitrary mixed repeating prime block.
No phase, minority count or distinguished site is supplied to the strategy. -/
def Reads (t : Tree) (e : ℕ) :=
  ∀ (p : ℕ) (x : ℕ → Bool), PrimeWord 210 p x →
    ∀ k q, Path x t k q → k ≤ e → q = p

def blocks (p : ℕ) (x : ℕ → Bool) := List.ofFn (fun i : Fin p => x i.val)

theorem signal_blocks {p : ℕ} {x : ℕ → Bool} (h : Word p x) :
    signal p (blocks p x) = x := by
  funext i
  have hp := h.large
  have a : i % p < (blocks p x).length := by
    simpa [blocks] using Nat.mod_lt i (by omega : 0 < p)
  rw [signal,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a]
  simpa [blocks] using (h.1 i).symm

theorem as_readings {t : Tree} {e : ℕ} (h : solves t e) : Reads t e := by
  intro p x hp
  have w := hp.2.2
  have a : true ∈ blocks p x := by
    obtain ⟨i,hi⟩ := card_pos.mp w.2.1
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact List.mem_ofFn.mpr ⟨⟨i,mem_range.mp hi⟩,he⟩
  have b : false ∈ blocks p x := by
    by_contra no
    have same (i) (hi : i ∈ range p) : x i = true := by
      cases u : x i
      · exact False.elim (no (List.mem_ofFn.mpr ⟨⟨i,mem_range.mp hi⟩,u⟩))
      · rfl
    have z : weight p x = p := by rw [weight,filter_true_of_mem same,card_range]
    exact w.2.2.ne z
  simpa only [signal_blocks w] using
    h p (prime_210 hp.1 hp.2.1) (blocks p x) (by simp [blocks]) a b

theorem spike_word {p r : ℕ} (hp : 1 < p) (hr : r < p) :
    Word p (signal p (treeSpike p r)) := by
  have pos : 0 < p := by omega
  have a : (range p).filter (fun i => signal p (treeSpike p r) i = true) = {r} := by
    ext i
    simp only [mem_filter,mem_range,mem_singleton,spike_signal pos,decide_eq_true_eq]
    exact ⟨fun ⟨hi,e⟩ => (Nat.mod_eq_of_lt hi).symm.trans e,
      fun e => by subst i; exact ⟨hr,Nat.mod_eq_of_lt hr⟩⟩
  exact ⟨fun i => by simp [signal],by simpa [weight,a] using hp⟩

theorem lower_readings {t : Tree} {e : ℕ} (h : Reads t e) :
    5 * (e+1) ≤ depth t := by
  by_contra! lt
  obtain ⟨r,hr,lr⟩ := sparse (by decide : 0 < 5) lt
  obtain ⟨s,hs,ls⟩ := sparse (by decide : 0 < 7) (by omega : depth t < 7 * (e+1))
  have f := h 5 _ ⟨by decide,by decide,spike_word (by decide) hr⟩ _ _ (zero_path (by decide) r t) lr
  have g := h 7 _ ⟨by decide,by decide,spike_word (by decide) hs⟩ _ _ (zero_path (by decide) s t) ls
  omega

def costs (e : ℕ) := {m | ∃ t, legal 210 [] t = true ∧ Reads t e ∧ depth t = m}

theorem least_clean : IsLeast (costs 0) 5 := by
  refine ⟨⟨clean, clean_size.2, as_readings clean_solves, clean_size.1⟩, ?_⟩
  rintro m ⟨t,_,h,rfl⟩
  exact lower_readings h

theorem least_tolerant : IsLeast (costs 1) 10 := by
  refine ⟨⟨tolerant, tolerant_size.2, as_readings tolerant_solves, tolerant_size.1⟩, ?_⟩
  rintro m ⟨t,_,h,rfl⟩
  exact lower_readings h

/-- Fixed schedules use distance 2e+1. Adaptive trees are tested against
every transcript with at most e adversarial substitutions. -/
theorem advantage :
    (IsLeast (costs 0) 5 ∧ IsLeast {m | ∃ L : Fin m → ℕ, Reading.Design 210 1 L} 7) ∧
    (IsLeast (costs 1) 10 ∧ IsLeast {m | ∃ L : Fin m → ℕ, Reading.Design 210 3 L} 15) :=
  ⟨⟨least_clean, Reading.least_seven⟩,least_tolerant,Reading.least_fifteen⟩

assert_kernel_only as_readings
assert_kernel_only lower_readings
assert_kernel_only least_clean
assert_kernel_only least_tolerant
assert_kernel_only advantage
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
