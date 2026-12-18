import TetraStereo.Combinatorics.LiftZNScalar
import TetraStereo.Combinatorics.LiftZNMatrix

/-! Model 8 at mass nineteen, with the two finite checks as explicit arguments. -/
namespace Zakharov.Family.LiftZ.Nineteen
open Ten Eight Face

theorem simplex (bs : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → d < 9 → branch19 a b c d)
    (cert : patterns.flatten.all testPair = true) : CheckModel 19 model7 := by
  intro Y mem h Z a b c d hd ht hz hg hf hb _
  obtain ⟨u,v,w,x,perm,recog⟩ := sorted19 bs h mem
  obtain ⟨⟨k,hk,hu⟩,pe,pf,pg,pl⟩ := data_of perm h recog
  obtain ⟨e,he⟩ := anchor pe
  obtain ⟨f,hf'⟩ := anchor pf
  obtain ⟨g,hg'⟩ := anchor pg
  obtain ⟨l,hl⟩ := anchor pl
  let R (j : I) (i : Fin 19) := tetraCoord Z i j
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
  let q (j : I) := readQ e f g l (R j)
  have fits (j) : Matches Y (atoms u v w x) (q j) (R j) :=
    fit19 perm he hf' hg' hl (hg j)
  have row (j) (var : ¬ ∀ i, R j i = R j 0) : AcceptedRow k (q j) := by
    have e1 := he.2.1 (R j) (hg j) (rg j)
    have e2 := hf'.2.1 (R j) (hg j) (rg j)
    have e3 := hg'.2.1 (R j) (hg j) (rg j)
    have e4 := hl.2.1 (R j) (hg j) (rg j)
    exact eligible_row perm mem hk hu (fits j) var (rg j)
      ⟨e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,e4.1,e4.2⟩
  have sum : adds (q a) (q b) (q c) := by
    simp only [adds,q,readQ,he.2.2 _ _ _ total,hf'.2.2 _ _ _ total,
      hg'.2.2 _ _ _ total,hl.2.2 _ _ _ total,beq_self_eq_true,Bool.and_self]
  have eq := table_eq perm mem hd hz ht (fits a) (fits b)
  rw [eq,hu] at hb ⊢
  exact read_table cert hk (row a varyA) (row b varyB) (row c varyC) sum hb

assert_kernel_only simplex
end Zakharov.Family.LiftZ.Nineteen
