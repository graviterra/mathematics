import TetraStereo.Combinatorics.CubicLine
import TetraStereo.Combinatorics.InteriorProject

/-! # A centered set of four-dimensional opposite pairs has only eleven even moments -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {ι J : Type} [Fintype ι] [Fintype J] {X : Configuration ι 4}

omit [Fintype ι] in
theorem unit_center (hu : UnitConfig X) (q : Fin 4 → ℤ) :
    UnitConfig (fun i j => X i j - q j) := by
  intro w hw
  apply hu w
  intro j
  specialize hw j
  unfold Comparison.agrees at hw ⊢
  simp only [mul_sub,sum_sub_distrib,←sum_mul,w.mass,one_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hw
  linarith

abbrev EvenIndex := Option (Sym (Fin 4) 2)
def evenRow (x : Fin 4 → ℤ) (l : EvenIndex) : ℚ :=
  l.elim 1 (fun m => ((m.val.map x).prod : ℤ))

theorem even_dim : finrank ℚ (EvenIndex → ℚ) = 11 := by
  rw [finrank_fintype_fun_eq_card]
  unfold EvenIndex
  rw [Fintype.card_option,Sym.card_sym_eq_choose,Fintype.card_fin]
  decide

theorem even_lift (x : J → Fin 4 → ℤ) (w : J → ℚ)
    (hw : ∑ i, w i • evenRow (x i) = 0) :
    ∑ i, w i • (rationalColumn (x i) + rationalColumn (-x i)) = 0 := by
  have mass : ∑ i, w i = 0 := by
    simpa [sum_apply,evenRow] using congrFun hw none
  have quad (a b : Fin 4) : ∑ i, w i * ((x i a : ℚ) * x i b) = 0 := by
    simpa [sum_apply,evenRow] using congrFun hw (some ⟨{a,b},by simp⟩)
  funext l
  obtain ⟨a,b,c,h⟩ := Multiset.card_eq_three.mp l.property
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply, rationalColumn,h]
  cases a <;> cases b <;> cases c <;>
    simp [mul_add,sum_add_distrib,mass,quad]
assert_kernel_only unit_center
assert_kernel_only even_dim
assert_kernel_only even_lift

theorem opposite_bound (hu : UnitConfig X) (q : Fin 4 → ℤ) (a b : J → ι)
    (ai : Function.Injective a) (dis : ∀ i j, a i ≠ b j)
    (pairs : ∀ j l, X (a j) l + X (b j) l = 2 * q l)
    (room : 2 * Fintype.card J < Fintype.card ι) :
    Fintype.card J ≤ 11 := by
  let Y i := fun l => X i l - q l
  have hb (j) : Y (b j) = -Y (a j) := by
    funext l
    simp only [Y,Pi.neg_apply]
    have := pairs j l
    omega
  have missed : ∃ k, k ∉ univ.image a ∪ univ.image b := by
    by_contra! all
    have e : univ ⊆ univ.image a ∪ univ.image b := fun i _ => all i
    have bad := (card_le_card e).trans (card_union_le _ _)
    have la := card_image_le (s:=(univ : Finset J)) (f:=a)
    have lb := card_image_le (s:=(univ : Finset J)) (f:=b)
    rw [card_univ] at bad la lb
    omega
  have li : LinearIndependent ℚ (fun j => evenRow (Y (a j))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    let u (f : J → ι) (k : ι) := ∑ j, if f j = k then w j else 0
    have eval (f : J → ι) :
        ∑ k, u f k • rationalColumn (Y k) = ∑ j, w j • rationalColumn (Y (f j)) := by
      simp only [u,sum_smul,ite_smul,zero_smul]
      rw [sum_comm]
      simp
    have kill : ∑ k, (u a k + u b k) • rationalColumn (Y k) = 0 := by
      simp only [add_smul,sum_add_distrib,eval,hb]
      simpa only [smul_add,sum_add_distrib] using even_lift (fun j => Y (a j)) w hw
    have zero : (fun k => u a k + u b k) = 0 := by
      by_contra ne
      obtain ⟨k,hk⟩ := missed
      simp only [mem_union,mem_image,mem_univ,true_and,not_or,not_exists] at hk
      exact cubic_old_full (unit_center hu q) kill ne k (by simp [u,hk.1,hk.2])
    have h := congrFun zero (a i)
    have nb (j) : b j ≠ a i := (dis i j).symm
    simpa [u,ai.eq_iff,nb] using h
  exact li.fintype_card_le_finrank.trans_eq even_dim

assert_kernel_only opposite_bound
#print axioms Zakharov.Lattice.opposite_bound
end Zakharov.Lattice
