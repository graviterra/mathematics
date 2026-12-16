import TetraStereo.Combinatorics.LeapClockDensity

/-! # The unrestricted cost from the ordinary prime counting law

Doubling all periods makes the ordinary prime number theorem a finite
density limit. The prefix argument then applies to the full prime list. -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

namespace Clocks
variable {ι : Type} (C : Clocks ι)

def doubled : Clocks ι where
  time i := 2 * C.time i
  lower i := by linarith only [C.lower i]
  seen x := C.seen (x/2)
  mem i x := by rw [C.mem]; constructor <;> intro h <;> linarith

theorem doubled_plain (x : ℝ) :
    C.doubled.plain x = (4 * exp (x/2) / exp x) * C.plain (x/2) := by
  simp only [Clocks.plain,doubled,show 2*x/2=x by ring,show 2*(x/2)=x by ring]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

theorem doubled_envelope {a : ℕ → ℝ} (h : Envelope C.plain a) :
    Envelope C.doubled.plain (fun m => 2*a m) := by
  have eq (m : ℕ) (x : ℝ) : ridge (fun m => 2*a m) m x =
      (4 * exp (x/2) / exp x) * ridge a m (x/2) := by
    rw [ridge,ridge]
    field_simp
    ring
  refine ⟨fun m => mul_nonneg (by norm_num) (h.pos m),?_,?_,?_⟩
  · intro m x p
    rw [eq,C.doubled_plain]
    exact mul_le_mul_of_nonneg_left (h.lower m _ (by positivity)) (by positivity)
  · obtain ⟨M,t,e⟩ := h.active
    refine ⟨fun x => M (x/2),t.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)),?_⟩
    filter_upwards [(half_eventually _).mpr e] with x hx
    rw [eq,C.doubled_plain,hx]
  obtain ⟨X,t,e⟩ := h.touch
  refine ⟨fun m => 2*X m,t.const_mul_atTop (by norm_num),?_⟩
  filter_upwards [e] with m hm
  rw [eq,C.doubled_plain,show 2*X m/2=X m by ring,hm]

theorem doubled_density (h : Tendsto (fun x => C.count x * x / exp x) atTop (𝓝 1)) :
    Tendsto C.doubled.density atTop (𝓝 (4*(1/2))) := by
  have e := (h.comp (tendsto_id.atTop_div_const (show (0:ℝ)<2 by norm_num))).const_mul 2
  rw [show (2:ℝ)*1=4*(1/2) by norm_num] at e
  apply e.congr'
  filter_upwards with x
  change 2 * (C.count (x/2) * (x/2) / exp (x/2)) = C.count (x/2) * x / exp (x/2)
  ring

end Clocks

def PrimeCountLaw :=
  Tendsto (fun x => (primes univ).count x * x / exp x) atTop (𝓝 1)

variable {p C : ℕ → ℕ} (inc : StrictMono p) (range : Set.range p = {q : ℕ | q.Prime})
  (cost : ∀ᶠ m in atTop, C m = ∏ i ∈ Finset.range m, p i)
include inc range cost

theorem primorial_of_plain
    (h : Tendsto (primes univ).doubled.plain atTop (𝓝 (1/2))) : PrimorialLaw C := by
  have r : Set.range p = {q : ℕ | q.Prime ∧ q ∈ (univ : Set ℕ)} := by simpa
  have env := (primes univ).doubled_envelope (prefix_envelope inc r)
  have lim := (env.bounds.limit _).mp h
  have inv := (lim.const_mul (2:ℝ)).inv₀ (by norm_num)
  rw [show ((2:ℝ)*(1/2))⁻¹ = 1 by norm_num] at inv
  apply inv.congr'
  filter_upwards [cost] with m he
  have eq : log (C m : ℝ) / m = 2 * avg p m := by
    rw [he,Nat.cast_prod,Real.log_prod,avg]
    · simp only [div_eq_mul_inv,← Finset.sum_mul]
      ring
    intro i _
    have q : (p i).Prime := (show p i ∈ {q : ℕ | q.Prime} from range ▸ Set.mem_range_self i)
    exact_mod_cast q.ne_zero
  rw [eq,scale]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem primorial_of_count (h : PrimeCountLaw) : PrimorialLaw C :=
  primorial_of_plain inc range cost
    ((primes univ).doubled.plain_of_density ((primes univ).doubled_density h))

end
assert_kernel_only Clocks.doubled_plain
assert_kernel_only Clocks.doubled_envelope
assert_kernel_only Clocks.doubled_density
assert_kernel_only primorial_of_plain
assert_kernel_only primorial_of_count
end TetraStereo.Combinatorics.Universal.Erasure
