import TetraStereo.Combinatorics.RatioFive
import TetraStereo.Combinatorics.InteriorCoordinates
import TetraStereo.Combinatorics.InteriorReduce
import TetraStereo.Combinatorics.ShortRational

/-! # Ratio identities over the reals from arbitrarily large primes -/
namespace Zakharov.Interior
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {ι : Type} [Fintype ι]

variable {X : Configuration ι 4} {q : Fin 4 → ℤ} {H B : ι → ℤ} {D N : ℕ}

def Good (X : Configuration ι 4) (q : Fin 4 → ℤ)
    (H B : ι → ℤ) (D N : ℕ) : Prop :=
  ∀ p > N, ∀ [Fact p.Prime], Hollow p (reduce p X) ∧
    (∀ i, reduce p X i ≠ fun j => (q j : ZMod p)) ∧
    Kills (reduce p X) (fun i => (H i : ZMod p)) 4 ∧
    (fun i => (H i : ZMod p)) ≠ 0 ∧ (D : ZMod p) ≠ 0 ∧
    Ratio.Eval (reduce p X) (fun j => (q j : ZMod p)) (fun i => (D : ZMod p)⁻¹ * B i)

noncomputable def ratios (H B : ι → ℤ) (i : ι) : ℝ := (B i : ℝ) / (H i : ℝ)

theorem Good.full (g : Good X q H B D N) (i : ι) : (H i : ℝ) ≠ 0 := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N+1)
  letI := Fact.mk pr
  obtain ⟨hv,_,kill,ne,_⟩ := g p hp
  intro z
  apply Ratio.full_support hv kill ne i
  rw [Int.cast_eq_zero.mp z,Int.cast_zero]

theorem Good.distinct (g : Good X q H B D N) : Function.Injective (ratios H B) := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N+1)
  letI := Fact.mk pr
  obtain ⟨hv,fresh,kill,ne,_,hw⟩ := g p hp
  have full := Ratio.full_support hv kill ne
  intro i j e
  have eq : B i * H j = B j * H i := by
    exact_mod_cast (div_eq_div_iff (g.full i) (g.full j)).mp e
  apply hw.ratio_injective hv fresh kill ne
  apply (div_eq_div_iff (full i) (full j)).mpr
  rw [mul_assoc,mul_assoc,←Int.cast_mul,←Int.cast_mul,eq]

theorem Good.action (g : Good X q H B D N) :
    Action (fun i => column (X i)) (column q) (ratios H B) := by
  intro k
  cases k with
  | none => exact ⟨0,fun i => by simp [column]⟩
  | some k =>
    let Y (s : Option (Fin 4)) (i : ι) := H i * s.elim 1 (X i)
    let R (i : ι) := B i * (X i k - q k)
    have lift : ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ ∃ a : Option (Fin 4) → ZMod p,
        ∀ i, (R i : ZMod p) = ∑ j, a j * (Y j i : ZMod p) := by
      intro M
      obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (M+N+1)
      letI := Fact.mk pr
      obtain ⟨hv,_,kill,ne,nz,hw⟩ := g p (by omega)
      obtain ⟨c,u,hu⟩ := hw.action hv kill (Ratio.full_support hv kill ne)
        (fun j => if j = k then 1 else 0)
      refine ⟨p,by omega,fun j => (D : ZMod p) * j.elim c u,fun i => ?_⟩
      have aux : (H i : ZMod p) * (c + ∑ j, u j * (X i j : ZMod p)) =
          ((D : ZMod p)⁻¹ * B i) * ((X i k : ZMod p) - (q k : ZMod p)) := by
        simpa [Ratio.read,reduce] using hu i
      rw [Fintype.sum_option]
      simp only [Y,R,Option.elim_none,Option.elim_some,Int.cast_mul,Int.cast_sub,mul_one]
      calc
        _ = (D : ZMod p) * ((H i : ZMod p) * (c + ∑ j, u j * (X i j : ZMod p))) := by
          rw [aux,←mul_assoc,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
        _ = _ := by
          rw [mul_add,mul_add,mul_sum,mul_sum]
          congr 1
          · ring
          exact sum_congr rfl fun j _ => by ring
    obtain ⟨a,ha⟩ := rational_span_of_unbounded Y R lift
    refine ⟨fun j => (a j : ℝ),fun i => ?_⟩
    have e : (B i : ℝ) * ((X i k : ℝ) - (q k : ℝ)) =
        ∑ j, (a j : ℝ) * ((H i : ℝ) * column (X i) j) := by
      simpa [R,Y,column] using congrArg (fun x : ℚ => (x : ℝ)) (ha i)
    change (B i : ℝ) / (H i : ℝ) * ((X i k : ℝ) - (q k : ℝ)) = _
    rw [div_mul_eq_mul_div,div_eq_iff (g.full i),e,sum_mul]
    exact sum_congr rfl fun _ _ => by ring

assert_kernel_only Good.distinct
assert_kernel_only Good.action
#print axioms Zakharov.Interior.Good.action
end Zakharov.Interior
