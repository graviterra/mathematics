import TetraStereo.Combinatorics.RatioInvariant

/-! # Five labels are necessary to span a cubic marker -/
namespace Zakharov.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q : Space p 4} {w h : ι → ZMod p}

theorem full_support (hv : Hollow p v) (kill : Kills v h 4) (ne : h ≠ 0) (i : ι) :
    h i ≠ 0 := fun eq => ne (funext (unique_zero hv kill eq))

theorem Eval.five (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 4) (ne : h ≠ 0) (S : Finset ι)
    (contains : ∀ b c, (∀ i ∈ S, read b (v i) = c) → read b q = c) : 5 ≤ S.card := by
  let F (a : ZMod p × Space p 4) (i : ↥S) := read a.2 (v i.val) - a.1
  have inj : Function.Injective F := by
    rintro ⟨c,b⟩ ⟨e,d⟩ eq
    have fld (i) (hi : i ∈ S) : read (b-d) (v i) = c-e := by
      have E : read b (v i) - c = read d (v i) - e := congrFun eq ⟨i,hi⟩
      rw [show read (b-d) (v i) = read b (v i) - read d (v i) by
        simp only [read,Pi.sub_apply,sub_mul,sum_sub_distrib]]
      rw [←sub_add_cancel (read b (v i)) c,E]
      ring
    have same := hw.spans_all hv fresh kill (full_support hv kill ne) (· ∈ S) contains fld
    have C := contains _ _ fld
    rw [same] at C
    have ce : c = e := sub_eq_zero.mp (by simpa [read] using C.symm)
    exact Prod.ext ce (sub_eq_zero.mp same)
  have le := Fintype.card_le_of_injective _ inj
  simp only [Space,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    ZMod.card,←pow_succ'] at le
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le

theorem Eval.no_midpoint (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 4) (ne : h ≠ 0) (i j : ι) (t : ZMod p)
    (line : ∀ k, q k = t * v i k + (1-t) * v j k) : False := by
  have bound : 5 ≤ ({i,j} : Finset ι).card := by
    apply hw.five hv fresh kill ne
    intro b c hs
    have hi := hs i (by simp)
    have hj := hs j (by simp)
    unfold read at hi hj ⊢
    simp only [line,mul_add,mul_left_comm (b _) t,mul_left_comm (b _) (1-t),
      sum_add_distrib,←mul_sum,hi,hj]
    ring
  have le := card_insert_le i ({j} : Finset ι)
  rw [card_singleton] at le
  omega

theorem Eval.ratio_injective (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 4) (ne : h ≠ 0) : Function.Injective (fun i => w i / h i) := by
  intro i j eq
  have full := full_support hv kill ne
  apply hw.distinct hv fresh kill full (w i / h i)
  · rw [div_mul_cancel₀ _ (full i)]
  · change w i / h i = w j / h j at eq
    rw [eq,div_mul_cancel₀ _ (full j)]

assert_kernel_only Eval.five
assert_kernel_only Eval.no_midpoint
assert_kernel_only Eval.ratio_injective
#print axioms Zakharov.Ratio.Eval.no_midpoint
#print axioms Zakharov.Ratio.Eval.ratio_injective
end Zakharov.Ratio
