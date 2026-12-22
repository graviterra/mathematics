import TetraStereo.Gaussian.Fragment
import TetraStereo.Gaussian.Asymptotic
import TetraStereo.Gaussian.Amplification

/-! Two fixed lists with every cross-pair. No hypothesis about
the joint law of a list or the growth of its span is needed. -/
noncomputable section
open Filter Topology Real
namespace Gaussian
open Tail Asymptotic Blocks
namespace Fragment
variable {L : Type*} [Lattice L] [OrderBot L] (D : Fragment L)

def span (F : ℕ → ℝ → L) (n : ℕ) (a : ℝ) :=
  (Finset.range n).sup fun i => F i a

def space (n : ℕ) (h : ℝ) := span D.full (block n + 1) h

theorem span_le (F : ℕ → ℝ → L) (a q : ℝ)
    (u : ∀ i, D.d (F i a) ≤ q) (n : ℕ) : D.d (span F n a) ≤ (n : ℝ)*q := by
  induction n with
  | zero => simp [span,D.zero]
  | succ n ih =>
    have e : span F (n+1) a = F n a ⊔ span F n a := by
      simp only [span, Finset.range_add_one, Finset.sup_insert]
    rw [e, Nat.cast_succ]
    linarith [D.modular (F n a) (span F n a), D.nonneg (F n a ⊓ span F n a), u n]

theorem cover (n : ℕ) (a h : ℝ) :
    D.d (span D.A n a) ≤ ((block n : ℝ)+1) * common h + (n : ℝ) * common (a-h) := by
  have small : D.d (D.space n h) ≤ ((block n : ℝ)+1) * common h := by
    simpa only [space, Nat.cast_add, Nat.cast_one] using
      D.span_le D.full h (common h) (fun k => ((D.o2 k).full h).le) (block n + 1)
  let U : ℕ → L := fun i => if i < n then D.A i a else ⊥
  have hs : (Finset.range n).sup U = span D.A n a := by
    apply Finset.sup_congr rfl
    intro i hi
    exact if_pos (Finset.mem_range.mp hi)
  have bound (i : ℕ) : D.d (U i) - D.d (D.space n h ⊓ U i) ≤ common (a-h) := by
    by_cases hi : i < n
    · have inc : D.full (block i) h ≤ D.space n h :=
        Finset.le_sup (f := fun j => D.full j h) (Finset.mem_range.mpr (Blocks.prefix hi))
      simp only [U, if_pos hi, inf_comm (D.space n h)]
      exact (sub_le_sub_left (D.mono (inf_le_inf (le_refl (D.A i a)) inc)) _).trans
        ((D.law i).escape a h)
    · simpa [U,hi] using Normal.common_nonneg (a-h)
  have b := Amplification.cover D.d D.mono D.modular (D.space n h) U (common (a-h)) bound
    (Finset.range n)
  rw [hs, Finset.card_range] at b
  exact b.trans (add_le_add small le_rfl)

theorem bit_prefix (n : ℕ) (a : ℝ) :
    D.con (Finset.range (3*n)) (span D.bit n a) ∧
    D.d (span D.bit n a) = 1 - (1 - upper a)^n := by
  induction n with
  | zero => simp [span,D.zero,D.nil]
  | succ n ih =>
    have e : span D.bit (n+1) a = D.bit n a ⊔ span D.bit n a := by
      simp only [span, Finset.range_add_one, Finset.sup_insert]
    rw [e]
    have dis : Disjoint ({3*n+2} : Finset ℕ) (Finset.range (3*n)) := by simp
    constructor
    · refine D.join (D.enlarge ?_ (D.incl (D.bitCut n a))) (D.enlarge (Finset.range_mono (by omega)) ih.1)
      simp only [Finset.singleton_subset_iff, Finset.mem_range]; omega
    · have m := D.modular (D.bit n a) (span D.bit n a)
      rw [D.fresh dis (D.bitCut n a) ih.1, D.bitLaw, ih.2] at m
      rw [pow_succ]
      linarith

theorem limits {α : ℝ} (ha : 1 < α) (hb : α < √2) :
    Tendsto (fun n => D.d (span D.A n (level α n))) atTop (𝓝 0) ∧
    Tendsto (fun n => D.d (span D.bit n (level α n))) atTop (𝓝 1) := by
  constructor
  · let γ := (α-1)/2
    have hγ : 0 < γ := by dsimp [γ]; linarith
    have he : 0 < α-γ := by dsimp [γ]; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (upper_rate ha)
      (Eventually.of_forall (fun n => D.nonneg _)) ?_
    filter_upwards [(level_tendsto hγ).eventually_ge_atTop 1,
        (level_tendsto he).eventually_ge_atTop 1] with n hn hn'
    have hd : 1 ≤ level α n - level γ n := by
      simpa only [level,sub_mul] using hn'
    apply (D.cover n (level α n) (level γ n)).trans
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Normal.common_upper hd) (Nat.cast_nonneg n))
    exact (mul_le_mul_of_nonneg_left (Normal.common_upper hn) (by positivity :
      0 ≤ (block n : ℝ)+1)).trans (mul_le_mul_of_nonneg_right (log_bound n) (exp_pos _).le)
  · have bd (n : ℕ) : upper (level α n) ≤ 1 := by
      rw [← D.bitLaw 0]
      exact D.mass _
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * upper (level α n)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) (lower_rate ha hb Normal.c_pos)
      exact mul_le_mul_of_nonneg_left (Normal.upper_lower
        (level_nonneg (show 0 ≤ α by linarith) n)) (Nat.cast_nonneg _)
    have h := (miss_rate bd ht).const_sub 1
    rw [sub_zero] at h
    exact h.congr' (Eventually.of_forall fun n => (D.bit_prefix n _).2.symm)

#print axioms cover
#print axioms bit_prefix
#print axioms limits

/-- One pair of fixed infinite lists. All thresholds and every real α
in the open interval work on the same two lists in the same object. -/
theorem infinite_lists :
    ∃ F G : ℕ → ℝ → L,
      (∀ i a, D.d (F i a) = upper a ∧ D.d (G i a) = upper a) ∧
      (∀ i j, i ≠ j → ∀ a b, D.d (F i a ⊓ F j b) = upper a * upper b ∧
        D.d (G i a ⊓ G j b) = upper a * upper b) ∧
      (∀ i j a b, D.d (F i a ⊓ G j b) = upper a * upper b) ∧
      ∀ α : ℝ, 1 < α → α < √2 →
        Tendsto (fun n => D.d (span F n (level α n))) atTop (𝓝 0) ∧
        Tendsto (fun n => D.d (span G n (level α n))) atTop (𝓝 1) :=
  ⟨D.A, D.bit, fun i a => ⟨(D.law i).unit a,D.bitLaw i a⟩,
    fun _ _ h a b => ⟨D.pair_A h a b,D.pair_bit h a b⟩, D.cross, fun _ => D.limits⟩

#print axioms infinite_lists
end Fragment
end Gaussian
