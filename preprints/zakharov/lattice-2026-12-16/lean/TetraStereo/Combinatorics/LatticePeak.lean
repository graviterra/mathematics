import TetraStereo.Combinatorics.LatticeFlat
import TetraStereo.Combinatorics.LatticeRank
import TetraStereo.Combinatorics.SmallPlane

/-! # Producing an extra site with at least three labels

Normalize in a basis of the integral rows, so that the entire labelled
configuration has no strictly positive integral average. The maximal
supports of integral averages cover all labels and have distinct parities.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {S : Finset (Fin n)} {z : Fin 5 → ℤ}

theorem normalize {X : Configuration (Fin n) 5} (h : UnitConfig X) (hn : 36 < n) :
    ∃ b : Fin 5 → Row (Fin n), HollowImage b ∧ UnitConfig (fun i j => b j i) := by
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨f,hf⟩ := Last.family_of_integral h
  obtain ⟨k,⟨B⟩⟩ := f.integral_base ⟨0,by omega⟩
  have hu : UnitConfig (fun i j => B.b j i) := by
    intro w hw
    apply h w
    intro j
    have g : f.Global (fun i => X i j) :=
      hf _ ⟨0,fun t => if t = j then 1 else 0,fun i => by simp⟩
    obtain ⟨c,a,ha⟩ := B.span _ g
    have gen : Generated (fun i j => B.b j i) (fun _ => True) (fun i => X i j) :=
      ⟨1,c,one_ne_zero,a,fun i _ => by rw [one_mul]; exact ha i⟩
    exact gen.agrees (fun _ => trivial) hw
  have le := B.free.dim_le B.mem
  have hk : k = 5 := by
    by_contra ne
    obtain ⟨M,hM⟩ := eventual_reduction hu
    obtain ⟨p,ph,pr⟩ := Nat.exists_infinite_primes M
    letI := Fact.mk pr
    have size := small_cap (hM p ph pr) (by omega)
    rw [Fintype.card_fin] at size
    omega
  subst k
  exact ⟨B.b,B.hollow,hu⟩

theorem large_peak (b : Fin 5 → Row (Fin n)) (hn : 64 < n) :
    ∃ S, Peak b S ∧ 2 < S.card := by
  by_contra! bad
  have cover : (univ : Finset (Fin n)) ⊆ (peaks b).biUnion id := by
    intro i _
    exact mem_biUnion.mpr (label_peak b i)
  have bound : n ≤ 32 * 2 := calc
    _ = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ I ∈ peaks b, I.card := card_biUnion_le
    _ ≤ ∑ _I ∈ peaks b, 2 := sum_le_sum fun I hi => bad I (mem_peaks.mp hi)
    _ ≤ 32 * 2 := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (peak_bound b)
  omega

theorem on_support {α : Type} [AddCommMonoid α] (S : Finset (Fin n))
    (f : Fin n → α) (hf : ∀ i, i ∉ S → f i = 0) :
    ∑ i : ↥S, f i.val = ∑ i, f i :=
  (sum_attach S f).trans (sum_subset (subset_univ S) (fun i _ hi => hf i hi))

theorem fresh (h : UnitConfig (fun i j => b j i)) (rep : Represents b S z)
    (hs : 2 < S.card) (t : ↥S) : (fun j => b j t.val) ≠ z := by
  intro e
  obtain ⟨θ,nn,mem,tot,eq⟩ := rep
  letI : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let X : Configuration ↥S 5 := fun i j => b j i.val
  have hu : UnitConfig X := unit_reindex h (Function.Embedding.subtype (· ∈ S))
  obtain ⟨_,_,A,_,hf,ht⟩ := Short.rational_test hu le_rfl
  have zero (i) (hi : i ∉ S) : θ i = 0 :=
    le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (nn i)
  have mass : ∑ i : ↥S, θ i.val = 1 := (on_support _ θ zero).trans tot
  have bal (l) : ∑ i : ↥S, θ i.val * (X i l : ℝ) = (X t l : ℝ) := by
    refine (on_support S (fun i => θ i * (b l i : ℝ)) (fun i hi => by simp [zero i hi])).trans ?_
    rw [eq, ← e]
  apply ht
  refine ⟨fun i => θ i.val,fun i => (mem i.val).mp i.property,mass,?_⟩
  intro r hr
  obtain ⟨c,u,he⟩ := ShortTarget.affine_span (A.map (Int.castRingHom ℚ))
    (fun i j => (X i j : ℚ)) hf _ hr
  have real_eq (i) : (r i : ℝ) = (c : ℝ) + ∑ j, (u j : ℝ) * X i j := by
    simpa using congrArg (fun v : ℚ => (v : ℝ)) (he i)
  refine ⟨r t,?_⟩
  simp only [real_eq, mul_add,sum_add_distrib,←sum_mul,mass,one_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (θ _),←mul_sum,bal]

assert_kernel_only normalize
assert_kernel_only large_peak
assert_kernel_only fresh
end Zakharov.Lattice
