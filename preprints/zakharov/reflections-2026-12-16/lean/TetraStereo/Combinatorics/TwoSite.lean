import TetraStereo.Combinatorics.LatticeBound

/-! # Marks with a unique maximal carrier

A mark may be represented on a proper subset of its carrier. Uniqueness
is sufficient to keep every viable enlargement inside that carrier.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A : Finset (Fin n)}
  {q r : Fin 5 → ℤ}

structure Site (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n)) (q : Fin 5 → ℤ) : Prop where
  peak : Peak b F
  private_support : ∃ A, Represents b A q ∧ 1 < A.card ∧
    ∀ T, Peak b T → A ⊆ T → T = F

theorem full_site (hf : Peak b F) (hq : Represents b F q) (hs : 1 < F.card) :
    Site b F q :=
  ⟨hf,F,hq,hs,fun T ht h => hf.2 T h ht.1⟩

theorem Site.source (h : Site b F q) :
    ∃ A, Represents b A q ∧ 1 < A.card ∧ A ⊆ F ∧
      ∀ T, Viable b T → A ⊆ T → T ⊆ F := by
  obtain ⟨S,rep,large,uniq⟩ := h.private_support
  have inc (T) (vt : Viable b T) (st : S ⊆ T) : T ⊆ F := by
    obtain ⟨U,hu,sub⟩ := vt.extend
    rwa [← uniq U (mem_peaks.mp hu) (st.trans sub)]
  exact ⟨S,rep,large,inc S ⟨q,rep⟩ Subset.rfl,inc⟩

theorem Site.size (h : Site b F q) : 1 < F.card := by
  obtain ⟨_,_,hs,sub,_⟩ := h.source
  exact lt_of_lt_of_le hs (card_le_card sub)

abbrev point (p : ℕ) (q : Fin 5 → ℤ) : Space p 5 := fun j => (q j : ZMod p)
abbrev cloud (p : ℕ) (b : Fin 5 → Row (Fin n)) := reduce p (fun i j => b j i)

theorem fresh_pair (h : UnitConfig (fun i j => b j i)) (rep : Represents b A q)
    (hs : 1 < A.card) (t : ↥A) : (fun j => b j t.val) ≠ q := by
  intro e
  obtain ⟨θ,nn,mem,tot,eq⟩ := rep
  letI : Nontrivial ↥A := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let X : Configuration ↥A 5 := fun i j => b j i.val
  have hu : UnitConfig X := unit_reindex h (Function.Embedding.subtype (· ∈ A))
  obtain ⟨_,_,M,_,hf,ht⟩ := Short.rational_test hu le_rfl
  have zero (i) (hi : i ∉ A) : θ i = 0 :=
    le_antisymm (le_of_not_gt (mt (mem i).mpr hi)) (nn i)
  have mass : ∑ i : ↥A, θ i.val = 1 := (on_support _ θ zero).trans tot
  have bal (l) : ∑ i : ↥A, θ i.val * (X i l : ℝ) = (X t l : ℝ) := by
    refine (on_support A (fun i => θ i * (b l i : ℝ)) (fun i hi => by simp [zero i hi])).trans ?_
    rw [eq, ← e]
  apply ht
  refine ⟨fun i => θ i.val,fun i => (mem i.val).mp i.property,mass,?_⟩
  intro r hr
  obtain ⟨c,u,he⟩ := ShortTarget.affine_span (M.map (Int.castRingHom ℚ))
    (fun i j => (X i j : ℚ)) hf _ hr
  have real_eq (i) : (r i : ℝ) = (c : ℝ) + ∑ j, (u j : ℝ) * X i j := by
    simpa using congrArg (fun v : ℚ => (v : ℝ)) (he i)
  refine ⟨r t,?_⟩
  simp only [real_eq, mul_add,sum_add_distrib,←sum_mul,mass,one_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (θ _),←mul_sum,bal]

theorem Site.distinct (hq : Site b F q) (h : UnitConfig (fun i j => b j i))
    (t : Fin n) : (fun j => b j t) ≠ q := by
  intro e
  obtain ⟨S,rep,large,_,_⟩ := hq.source
  have add : Represents b (insert t S) q := by
    obtain ⟨θ,nn,mem,tot,eq⟩ := rep
    refine ⟨fun i => (θ i + if i = t then 1 else 0) / 2,?_,?_,?_,?_⟩
    · intro i
      have := nn i
      apply div_nonneg (add_nonneg this _) (by norm_num)
      split <;> norm_num
    · intro i
      by_cases hi : i = t
      · have := nn i
        simp only [mem_insert,hi,true_or,if_true,true_iff]
        subst i
        linarith
      · simp [hi,mem]
    · rw [← sum_div,sum_add_distrib,tot]
      norm_num
    · intro j
      simp_rw [div_mul_eq_mul_div,add_mul]
      rw [← sum_div,sum_add_distrib,eq]
      simp [ite_mul,← e]
  exact fresh_pair h add (lt_of_lt_of_le large (card_le_card (subset_insert _ _)))
    ⟨t,mem_insert_self _ _⟩ e

theorem Site.eventual (hq : Site b F q) (h : UnitConfig (fun i j => b j i)) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ i : Fin n, cloud p b i ≠ point p q := by
  choose j hj using fun i => Function.ne_iff.mp (hq.distinct h i)
  let D (i) := b (j i) i - q (j i)
  refine ⟨(∑ i, (D i).natAbs) + 1,fun p hp i eq => ?_⟩
  have div : (p : ℤ) ∣ D i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold D
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun eq (j i)
  have le := Int.natAbs_le_of_dvd_ne_zero div (sub_ne_zero.mpr (hj i))
  rw [Int.natAbs_natCast] at le
  have ge := single_le_sum (f:=fun a => (D a).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (not_lt_of_ge (le.trans ge)) hp

assert_kernel_only Site.eventual
end Zakharov.Lattice
