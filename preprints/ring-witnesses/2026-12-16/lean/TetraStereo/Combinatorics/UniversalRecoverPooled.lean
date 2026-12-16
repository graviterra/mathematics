import TetraStereo.Combinatorics.UniversalRecoverNormalize
import TetraStereo.Combinatorics.UniversalRecoverFourTimes
import TetraStereo.Combinatorics.UniversalRecoverMomentGrid
import TetraStereo.Combinatorics.UniversalRecoverMomentBounds
import TetraStereo.Combinatorics.UniversalRecoverNoise

/-! # Four exact pooled observations retain the full prime-label correction radius -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

variable {p q : ℕ} {x : ℕ → Bool} {u : ZMod 210 → Bool}

/-- Test the lower energy bound at each feasible block weight. -/
def passes (b : ℕ → ℕ) (p : ℕ) : Bool :=
  decide (∃ k ∈ List.range p, 0 < k ∧ momentTest p k (total b) (seen b p))

def classify (b : ℕ → ℕ) : ℕ :=
  if passes b 2 then 2 else if passes b 3 then 3 else if passes b 5 then 5 else 7

theorem true_test (src : PrimeWord 210 p x) (loss : Close x u 29) (le : p ≤ 5) :
    passes (traffic u) p = true := by
  obtain ⟨pr,pn,hx⟩ := src
  obtain ⟨y,v,hy,hv,eq,hw⟩ := normalize hx loss
  have bound : upCount v ≤ 105 := by omega
  have hs := prime_210 pr pn
  have small : p ∈ ([2,3,5] : List ℕ) := by simp at hs ⊢; omega
  rw [← eq,passes,decide_eq_true_eq,total_eq v bound,seen_eq v bound p small]
  obtain ⟨f,h,_⟩ := constraints pn hy hv
  refine ⟨weight p y,List.mem_range.mpr hy.2.2,hy.2.1,f,?_⟩
  have side := side_num pr pn le hy.2.1 hy.2.2 f bound
  have z := moment_lower_mono (counts v p) (ups p y) h
  rw [ups_card,sum_counts v pn] at z
  exact z side

theorem false_test (src : PrimeWord 210 q x) (loss : Close x u 29) (lt : p < q)
    (pr : p.Prime) (pn : p ∣ 210) : passes (traffic u) p = false := by
  obtain ⟨qr,qn,hx⟩ := src
  obtain ⟨y,v,hy,hv,eq,hw⟩ := normalize hx loss
  have bound : upCount v ≤ 105 := by omega
  have hs := prime_210 pr pn
  have hq := prime_210 qr qn
  have small : p ∈ ([2,3,5] : List ℕ) := by simp at hs hq ⊢; omega
  rw [← eq,passes,decide_eq_false_iff_not,total_eq v bound,seen_eq v bound p small]
  rintro ⟨k,hk,pos,test⟩
  obtain ⟨f,_,cap⟩ := constraints qn hy hv
  apply fails pr qr pn qn lt pos (List.mem_range.mp hk) hy.2.1 hy.2.2 bound f cap _ test
  have z := moment_upper (counts v p) (counts (added (Defect.register 210 y) v) p)
    (r := 210/(p*q)*weight q y) (by
      intro i
      have a := extra (Defect.register 210 y) v i
      rwa [counts_cross pr qr pn qn lt.ne hy] at a)
  rwa [sum_counts _ pn,sum_counts _ pn] at z

theorem classify_exact (src : PrimeWord 210 p x) (loss : Close x u 29) :
    classify (traffic u) = p := by
  have h := prime_210 src.1 src.2.1
  simp at h
  unfold classify
  rcases h with rfl|rfl|rfl|rfl
  · simp [true_test src loss (by decide)]
  · simp [false_test (p := 2) src loss (by decide) (by decide) (by decide),
      true_test src loss (by decide)]
  · simp [false_test (p := 2) src loss (by decide) (by decide) (by decide),
      false_test (p := 3) src loss (by decide) (by decide) (by decide),true_test src loss (by decide)]
  · simp [false_test (p := 2) src loss (by decide) (by decide) (by decide),
      false_test (p := 3) src loss (by decide) (by decide) (by decide),
      false_test (p := 5) src loss (by decide) (by decide) (by decide)]

def four (one two three five : ℕ) : ℕ :=
  classify (fun t => if t = 1 then one else if t = 2 then two else if t = 3 then three else five)

theorem four_exact (src : PrimeWord 210 p x) (loss : Close x u 29) :
    four (traffic u 1) (traffic u 2) (traffic u 3) (traffic u 5) = p := by
  let b := fun t : ℕ => if t = 1 then traffic u 1 else if t = 2 then traffic u 2 else
    if t = 3 then traffic u 3 else traffic u 5
  have h := four_congr (b := b) (c := traffic u) rfl rfl rfl rfl
  change classify b = p
  have e : passes b = passes (traffic u) := by
    funext r
    simp only [passes,h.1,h.2]
  rw [classify,e,← classify,classify_exact src loss]

/-- Even seeing the entire damaged state cannot improve the worst case. -/
theorem impossible_30 :
    ¬ ∃ F : (ZMod 210 → Bool) → ℕ, ∀ p x w, PrimeWord 210 p x → Close x w 30 → F w = p := by
  rintro ⟨F,h⟩
  obtain ⟨x,y,w,hx,hy,c,d⟩ := overlap_30
  have a := h _ _ _ hx c
  have b := h _ _ _ hy d
  omega

assert_kernel_only true_test
assert_kernel_only false_test
assert_kernel_only classify_exact
assert_kernel_only four_exact
assert_kernel_only impossible_30
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
