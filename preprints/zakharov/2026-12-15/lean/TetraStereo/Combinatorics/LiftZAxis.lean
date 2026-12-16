import TetraStereo.Combinatorics.LiftZTrial

/-! The trial rows contain every nonconstant generated coordinate. -/
namespace Zakharov.Family.LiftZ
open Ten Finset
variable {Y : Array}

theorem present (h : CutRules Y) (mem : ∀ i, Y i ∈ model9) :
    (∃ i, Y i = ![0,0,1]) ∧ (∃ i, Y i = ![1,0,1]) ∧ (∃ i, Y i = ![0,1,1]) ∧
    (∃ i, Y i = ![0,0,2]) ∧ (∃ i, Y i = ![2,0,1]) ∧ (∃ i, Y i = ![0,2,1]) := by
  have occupied {k : ℕ} (pos : 0 < w Y k) : ∃ i, Y i = model9[k]?.getD 0 := by
    by_contra! bad
    simp [w,ModelFilter.ind,bad] at pos
  obtain ⟨a,b,c,d,e,_,f,_⟩ := fixed h mem
  exact ⟨occupied (k:=1) (by omega),occupied (k:=10) (by omega),
    occupied (k:=4) (by omega),occupied (k:=2) (by omega),
    occupied (k:=16) (by omega),occupied (k:=6) (by omega)⟩

theorem ground_hit (k : Fin 3) (u : ℤ) (pos : 0 < pop Y k 0 u) :
    ∃ i, Y i 2 = 0 ∧ axis k (Y i) = u := by
  by_contra! bad
  have e (i) : (if Y i 2=0 ∧ axis k (Y i) = u then (1:ℤ) else 0) = 0 :=
    if_neg fun h => bad i h.1 h.2
  simp [pop,e] at pos

theorem extrema {r : Q} (h : CutRules Y) (mem : ∀ i, Y i ∈ model9)
    (hg : ∀ i, good r (Y i)) (k : Fin 3) (b : Bool) : extreme r k b := by
  obtain ⟨e,_,d⟩ := (profiles h mem k).1
  unfold extreme
  apply List.any_eq_true.mpr
  cases b
  · obtain ⟨i,hi,hk⟩ := ground_hit k 0 (Y:=Y) (by omega)
    exact ⟨_,mem i,by simp [hi,hk,hg]⟩
  · have step (u : ℤ) (hu : 3 ≤ u) (pu : 0 < pop Y k 0 u) :
        ∃ i, Y i 2 = 0 ∧ 3 ≤ axis k (Y i) := by
      obtain ⟨i,hi,hk⟩ := ground_hit k u pu
      exact ⟨i,hi,hk.symm ▸ hu⟩
    have hit : ∃ i, Y i 2 = 0 ∧ 3 ≤ axis k (Y i) := by
      rcases d with d|d
      · exact step 3 le_rfl (by omega)
      · exact step 4 (by decide) (by omega)
    obtain ⟨i,hi,hk⟩ := hit
    exact ⟨_,mem i,by simp [hi,hk,hg]⟩

theorem project (h : CutRules Y) (mem : ∀ i, Y i ∈ model9)
    (r : Row (Fin 20)) (gen : Generated Y (fun _ => True) r)
    (rg : ∀ i, 0 ≤ r i ∧ r i ≤ 3) (vary : ¬ ∀ i, r i = r 0) :
    ∃ q ∈ candidates, ∀ i, r i = eval q (Y i) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩,⟨u,hu⟩,⟨v,hv⟩⟩ := present h mem
  let q : Q := (r i,r j,r k,r l)
  have eq (n) : r n = eval q (Y n) := by
    obtain ⟨m,c,hm,a,ha⟩ := gen
    have i' := ha i trivial
    have j' := ha j trivial
    have k' := ha k trivial
    have l' := ha l trivial
    have n' := ha n trivial
    rw [Fin.sum_univ_three] at n'
    simp [hi,hj,hk,hl,Fin.sum_univ_three] at i' j' k' l'
    apply mul_left_cancel₀ hm
    unfold eval q
    dsimp only
    linear_combination n' - (2 - Y n 0 - Y n 1 - Y n 2) * i'
      - (Y n 0) * j' - (Y n 1) * k' - (Y n 2 - 1) * l'
  have good' (n) : good q (Y n) := by simpa only [good,decide_eq_true_eq,← eq] using rg n
  refine ⟨q,?_,eq⟩
  have ne : ¬ (r i = r j ∧ r i = r k ∧ r i = r l) := by
    rintro ⟨a,b,c⟩
    apply vary
    intro n
    rw [eq n,eq 0]
    simp only [eval,q,← a,← b,← c,sub_self,zero_mul,add_zero]
  have pass : passes q := by
    have ok : (!(q.1 == q.2.1 && q.1 == q.2.2.1 && q.1 == q.2.2.2)) = true := by
      simpa only [q,Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,and_imp,beq_iff_eq,beq_eq_false_iff_ne]
        using (show r i = r j → r i = r k → r i ≠ r l from fun a b c => ne ⟨a,b,c⟩)
    simp only [passes,ok,← hu,← hv,good',extrema h mem good',Bool.and_self]
  let val (n) : Fin 4 := ⟨(r n).toNat,by have := rg n; omega⟩
  have vr (n) : ((val n).val : ℤ) = r n := Int.toNat_of_nonneg (rg n).1
  have t := trials (val i) (val j) (val k) (val l)
  simp only [vr] at t
  exact t pass

assert_kernel_only project
end Zakharov.Family.LiftZ
