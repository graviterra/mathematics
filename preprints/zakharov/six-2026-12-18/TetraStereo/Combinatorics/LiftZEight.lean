import TetraStereo.Combinatorics.LiftZBuckets
/-!
# The twenty-label table implication

Moments on the eight coordinate sections and the two types of
three-dimensional lines reduce model 8 to four ordered profiles.
The occupied face centers give an affine basis. Projection is finite.
-/
namespace Zakharov.Family.LiftZ
open Ten Face Eight

theorem simplex20 : CheckModel 20 model7 := by
  intro Y mem h Z a b c d hd ht hz hg hf hb _
  obtain ⟨u,v,w,x,perm,recog⟩ := Eight.sorted h mem
  obtain ⟨hu,pe,pf,pg,pl⟩ := Eight.support h recog
  obtain ⟨e,he⟩ := center_present pe
  obtain ⟨f,hf'⟩ := center_present pf
  obtain ⟨g,hg'⟩ := center_present pg
  obtain ⟨l,hl⟩ := center_present pl
  let R (j : I) (i : Fin 20) := tetraCoord Z i j
  have pos (j i) : 0 ≤ R j i := Int.natCast_nonneg _
  have total (i) : R a i + R b i + R c i = 3 := by
    have eq := ht i
    rw [Face.Chart.sum4 hd,hz] at eq
    simp only [Fin.val_zero,Nat.add_zero] at eq
    unfold R tetraCoord
    exact_mod_cast eq
  have varyA : ¬ ∀ i, R a i = R a 0 := by
    intro eq
    have hh := hf (-(R a 0)) ![1,0] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,zero_mul,add_zero]
      change -(R a 0) + R a i = 0
      rw [eq i,neg_add_cancel])
    exact one_ne_zero (hh.2 0)
  have varyB : ¬ ∀ i, R b i = R b 0 := by
    intro eq
    have hh := hf (-(R b 0)) ![0,1] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,zero_mul,zero_add]
      change -(R b 0) + R b i = 0
      rw [eq i,neg_add_cancel])
    exact one_ne_zero (hh.2 1)
  have varyC : ¬ ∀ i, R c i = R c 0 := by
    intro eq
    have hh := hf (R c 0-3) ![1,1] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul]
      change R c 0-3+(R a i+R b i)=0
      have := total i
      rw [eq i] at this
      omega)
    exact one_ne_zero (hh.2 0)
  have rg (j i) : 0 ≤ R j i ∧ R j i ≤ 3 :=
    ⟨pos j i,by unfold R tetraCoord;have := (Z i j).isLt;omega⟩
  let q (j : I) := fourQ (R j) e f g l
  have fits (j) : Matches Y (atoms u v w x) (q j) (R j) :=
    fit perm he hf' hg' hl (hg j)
  have row (j) (var : ¬ ∀ i, R j i = R j 0) : q j ∈ rows :=
    projected_row (e:=e) (f:=f) (g:=g) (l:=l) perm mem hu (fits j) var (rg j) rfl
  have sum : adds (q a) (q b) (q c) := by
    simp only [adds,q,fourQ,total,beq_self_eq_true,Bool.and_self]
  have eq := table_eq perm mem hd hz ht (fits a) (fits b)
  rw [eq] at hb ⊢
  exact Eight.projected hu (row a varyA) (row b varyB) (row c varyC) sum hb

theorem all20 (h : ∀ s ∈ [model2,model7,model9,model10,model11], CheckModel 19 s) :
    FinalTable :=
  finish ⟨h,simplex20⟩

assert_kernel_only simplex20
assert_kernel_only all20
end Zakharov.Family.LiftZ
