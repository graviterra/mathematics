import TetraStereo.Combinatorics.TwoSite

/-! # Three nontrivial supports and a midpoint with a unique carrier

There are at most 32 maximal supports, each containing at most 36
vertices. Beyond the capacity of two such supports and the singletons,
one can always choose a further nontrivial support. When two distinct
supports share at most one label, two labels of equal parity give a
private midpoint.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)}

theorem next_site [NeZero n] (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 125 ≤ n) (F G : Finset (Fin n)) :
    ∃ H s, Site b H s ∧ H ≠ F ∧ H ≠ G := by
  obtain ⟨N,hN⟩ := eventual_reduction hu
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes N
  letI := Fact.mk pr
  have hv := hN p hp pr
  by_contra bad
  have cover : (univ : Finset (Fin n)) ⊆ (peaks b).biUnion id := by
    intro i _
    exact mem_biUnion.mpr (label_peak b i)
  have bound (I : Finset (Fin n)) (hi : I ∈ peaks b) :
      I.card ≤ 1 + (if I = F then 36 else 0) + (if I = G then 36 else 0) := by
    have h := mem_peaks.mp hi
    obtain ⟨s,hs⟩ := h.1
    obtain ⟨r,hr⟩ := project ho hs hv
    have small : I.card ≤ 36 := by simpa using small_cap hr le_rfl
    by_cases f : I = F
    · rw [if_pos f]
      omega
    by_cases g : I = G
    · rw [if_pos g]
      omega
    have le : I.card ≤ 1 := le_of_not_gt (fun a => bad ⟨I,s,full_site h hs a,f,g⟩)
    omega
  have size : n ≤ ∑ I ∈ peaks b, (1 + (if I = F then 36 else 0) +
      (if I = G then 36 else 0)) := calc
    _ = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ I ∈ peaks b, I.card := card_biUnion_le
    _ ≤ _ := sum_le_sum bound
  have le : (peaks b).card ≤ 32 := peak_bound b
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_ite_eq'] at size
  split_ifs at size <;> omega

theorem pair_site
    (h : ∀ {F G}, Peak b F → Peak b G → F ≠ G →
      ∀ i ∈ F, ∀ j ∈ F, i ∈ G → j ∈ G → i = j)
    (hn : 125 ≤ n) :
    ∃ F q, Site b F q ∧ ∃ i ∈ F, ∃ j ∈ F, ∀ l, b l i + b l j = q l + q l := by
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => parity (fun l => b l i)) (by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      omega)
  let q (l : Fin 5) := (b l i + b l j) / 2
  have heq (l) : b l i + b l j = q l + q l := by
    have hp := congrArg Fin.val (congrFun he l)
    simp only [parity] at hp
    unfold q
    omega
  have rep : Represents b {i,j} q := by
    refine ⟨fun t => ((if t = i then 1 else 0) + (if t = j then 1 else 0)) / 2,?_,?_,?_,?_⟩
    · intro t
      by_cases hi : t = i <;> by_cases hj : t = j <;> norm_num [hi,hj,ne,ne.symm]
    · intro t
      by_cases hi : t = i <;> by_cases hj : t = j <;> norm_num [hi,hj,ne,ne.symm]
    · rw [← sum_div,sum_add_distrib]
      norm_num
    · intro l
      have eq : (b l i : ℝ) + b l j = (q l : ℝ) + q l := by exact_mod_cast heq l
      simp_rw [div_mul_eq_mul_div,add_mul]
      rw [← sum_div,sum_add_distrib]
      simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,eq]
      ring
  obtain ⟨F,mem,sub⟩ := Viable.extend (b:=b) (S:={i,j}) ⟨q,rep⟩
  have hf := mem_peaks.mp mem
  have hi := sub (show i ∈ ({i,j} : Finset (Fin n)) by simp)
  have hj := sub (show j ∈ ({i,j} : Finset (Fin n)) by simp)
  refine ⟨F,q,⟨hf,{i,j},rep,by simp [ne],?_⟩,i,hi,j,hj,heq⟩
  intro G hg inc
  by_contra diff
  exact ne (h hf hg (Ne.symm diff) i hi j hj (inc (by simp)) (inc (by simp)))

assert_kernel_only next_site
assert_kernel_only pair_site
#print axioms Zakharov.Lattice.pair_site
end Zakharov.Lattice
