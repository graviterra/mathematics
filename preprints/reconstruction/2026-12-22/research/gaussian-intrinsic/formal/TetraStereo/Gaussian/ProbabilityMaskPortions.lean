import TetraStereo.Gaussian.ProbabilityMaskScaling

/-!
# Graviterra — simultaneous choice of two arbitrary real proportions

At depth N reserve floor(2^N a) and floor(2^N b) different rows.
The same moving partition gives the indicated proportions in every
finite arity for every free ultrafilter on the stages.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter
open scoped Topology

variable {a b : ℝ} {A B : Region}

def share (A : Region) (r : ℝ) :=
  Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) atTop (𝓝 r)

def count (r : ℝ) (n : ℕ) := ⌊(2:ℝ)^(depth n) * r⌋₊

structure Partition (A B : Region) (a b : ℝ) : Prop where
  dis : ∀ n, Disjoint (A n) (B n)
  first : share A a
  second : share B b
  a_pos : 0 ≤ a
  b_pos : 0 ≤ b
  rest : 0 ≤ 1-a-b

theorem fits (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) (n : ℕ) :
    count a n + count b n ≤ Fintype.card (Bits (depth n)) := by
  rw [bits_card]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  refine (add_le_add (Nat.floor_le (mul_nonneg (by positivity) ha))
    (Nat.floor_le (mul_nonneg (by positivity) hb))).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right (by positivity) h

theorem portion (ha : 0 ≤ a) (e : ∀ n, (A n).card = count a n) : share A a := by
  have t : Tendsto (fun n => 1 / (2:ℝ)^(depth n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp
        (tendsto_add_atTop_nat 1))
  have l := (tendsto_const_nhds (x := a)).sub t
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    rw [e,count,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),mul_comm]
    exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  intro n
  dsimp only
  rw [e,count,div_le_iff₀ (by positivity),mul_comm a]
  exact Nat.floor_le (mul_nonneg (by positivity) ha)

theorem realize (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) : ∃ A B, Partition A B a b := by
  have f := fits ha hb h
  have d (n : ℕ) : count a n ≤ (Finset.univ : Finset (Bits (depth n))).card := by
    rw [Finset.card_univ]
    exact le_trans (Nat.le_add_right _ _) (f n)
  choose A _ e using fun n => Finset.exists_subset_card_eq (d n)
  have g (n) : count b n ≤ (A n)ᶜ.card := by
    rw [Finset.card_compl,e]
    exact Nat.le_sub_of_add_le (by rw [add_comm]; exact f n)
  choose B k t using fun n => Finset.exists_subset_card_eq (g n)
  exact ⟨A,B,fun n => Finset.disjoint_left.mpr fun _ i j => Finset.mem_compl.mp (k n j) i,
    portion ha e,portion hb t,ha,hb,by linarith only [h]⟩

theorem share.scales (q : share A a) {I J : Type} [Fintype I] [Nonempty I]
    {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ atTop} [Fintype J]
    {P : Set (J → Space (gaussian I u hu))}
    (hp : (ambient (gaussian I u hu)).alg.has P) (s : stable I u hu P) :
    content P A = a * rank P :=
  limit hp s (q.mono_left hu)

#print axioms fits
#print axioms portion
#print axioms realize
#print axioms share.scales

end Graviterra.ProbabilityMask
end
