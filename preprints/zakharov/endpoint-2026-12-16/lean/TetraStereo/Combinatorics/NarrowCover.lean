import TetraStereo.Combinatorics.NarrowPadding

/-! # Three carriers in dimension four

Every maximal integral support lies in a proper rational flat, where
at most nine vertices fit by the three-dimensional classification.
At least 34 labels therefore force three nontrivial supports.
-/

namespace Zakharov.Lattice.Narrow
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 4 → Row (Fin n)} {F : Finset (Fin n)}

theorem nine (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hf : Peak b F) : F.card ≤ 9 := by
  obtain ⟨q,hq⟩ := hf.1
  obtain ⟨i,hi⟩ : ∃ i, i ∉ F := by
    by_contra! h
    exact ho.proper hf.1 (eq_univ_of_forall h)
  obtain ⟨G,hg,ig⟩ := label_peak b i
  obtain ⟨r,hr⟩ := (mem_peaks.mp hg).1
  have outside : ¬ G ⊆ F := fun sub => hi (sub ig)
  obtain ⟨a,v,zero,pos,_⟩ := expose (lift_peak.mpr hf) (lift_rep hq)
    (lift_rep hr) (lift_rep hr) outside outside
  let u (j : Fin 4) := v j.succ
  have van (i) (h : i ∈ F) : a + ∑ j, u j * b j i = 0 := by
    simpa [rows,pad,u,Fin.sum_univ_succ] using zero i h
  have pos' : 0 < a + ∑ j, u j * r j := by
    simpa [pad,u,Fin.sum_univ_succ] using pos
  obtain ⟨k,nz⟩ : ∃ k, u k ≠ 0 := by
    by_contra! all
    obtain ⟨θ,_,mem,mass,_⟩ := hq
    have neg (j) : θ j ≤ 0 := le_of_not_gt fun gt => by
      have : a = 0 := by simpa [all] using van j ((mem j).mpr gt)
      simp [this,all] at pos'
    have := sum_nonpos (s:=univ) (fun j _ => neg j)
    linarith
  let X : Configuration ↥F 3 := fun i j => b (k.succAbove j) i.val
  have gen : Generated X (fun _ => True) (fun i => b k i.val) := by
    refine ⟨u k,-a,nz,fun j => -u (k.succAbove j),?_⟩
    intro i _
    have eq := van i.val i.property
    rw [Fin.sum_univ_succAbove _ k] at eq
    simp only [X,neg_mul,sum_neg_distrib]
    omega
  have sub : UnitConfig X := by
    intro w hw
    apply unit_reindex hu (Function.Embedding.subtype (· ∈ F)) w
    intro l
    by_cases e : l = k
    · subst l
      exact gen.agrees (fun _ => trivial) hw
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    exact hw j
  rw [← three_exact]
  exact le_csSup (lBounded 3) ⟨_,unit_reindex sub F.equivFin.symm.toEmbedding⟩

theorem next_site (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 34 ≤ n) (F G : Finset (Fin n)) :
    ∃ H s, Site b H s ∧ H ≠ F ∧ H ≠ G := by
  by_contra bad
  have cover : (univ : Finset (Fin n)) ⊆ (peaks b).biUnion id := by
    intro i _
    exact mem_biUnion.mpr (label_peak b i)
  have bound (I : Finset (Fin n)) (hi : I ∈ peaks b) :
      I.card ≤ 1 + (if I = F then 8 else 0) + (if I = G then 8 else 0) := by
    have h := mem_peaks.mp hi
    obtain ⟨s,hs⟩ := h.1
    have small := nine ho hu h
    by_cases f : I = F
    · rw [if_pos f]
      omega
    by_cases g : I = G
    · rw [if_pos g]
      omega
    have le : I.card ≤ 1 := le_of_not_gt (fun a => bad ⟨I,s,full_site h hs a,f,g⟩)
    omega
  have size : n ≤ ∑ I ∈ peaks b, (1 + (if I = F then 8 else 0) +
      (if I = G then 8 else 0)) := calc
    _ = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ I ∈ peaks b, I.card := card_biUnion_le
    _ ≤ _ := sum_le_sum bound
  have le : (peaks b).card ≤ 16 := peak_bound b
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_ite_eq'] at size
  split_ifs at size <;> omega

theorem pair_site
    (h : ∀ {F G}, Peak b F → Peak b G → F ≠ G →
      ∀ i ∈ F, ∀ j ∈ F, i ∈ G → j ∈ G → i = j)
    (hn : 34 ≤ n) :
    ∃ F q, Site b F q ∧ ∃ i ∈ F, ∃ j ∈ F, ∀ l, b l i + b l j = q l + q l := by
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => parity (fun l => b l i)) (by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      omega)
  let q (l : Fin 4) := (b l i + b l j) / 2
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

assert_kernel_only nine
assert_kernel_only next_site
assert_kernel_only pair_site
#print axioms Zakharov.Lattice.Narrow.pair_site
end Zakharov.Lattice.Narrow
