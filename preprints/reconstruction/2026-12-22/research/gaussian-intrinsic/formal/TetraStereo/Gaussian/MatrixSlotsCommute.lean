import TetraStereo.Gaussian.MatrixSlotsStage

/-!
# Graviterra — commuting with the tensor shear in every reserved slot

For any slot matrix with two equal diagonal halves and zero off
those halves, every partial selection of multiplicity rows commutes
with its tensor power. This includes the shear and its cubing map.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear Finset
variable {N m : ℕ}

def Aligned (B : Mat N) : Prop :=
  ∀ a b (i j : Bool × Bool), B (a,i) (b,j) =
    if a = b then B (false,i) (false,j) else 0

theorem increments (N : ℕ) (c d : ℤ) : Aligned (close (increment N c d)) := by
  intro a b i j
  by_cases h : a = b
  · subst b
    simp [close,increment,low,Matrix.one_apply]
  simp [close,increment,low,h]

variable (h : N ≤ m)
instance residualFintype : Fintype (Residual h) := Fintype.ofFinite _

lemma prefix_entry (B : Mat N) (hb : Aligned B)
    (a b : Bits N) (x y : Residual h) :
    tp m B (fill a x.val) (fill b y.val) =
    if a = b then tp m B x.val y.val else 0 := by
  by_cases e : a = b
  · subst b
    rw [if_pos rfl,tp_apply,tp_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.val < N
    · have hx : x.val i = (false,(x.val i).2) :=
        Prod.ext (congrFun x.property ⟨i.val,hi⟩) rfl
      have hy : y.val i = (false,(y.val i).2) :=
        Prod.ext (congrFun y.property ⟨i.val,hi⟩) rfl
      unfold fill
      rw [dif_pos hi,dif_pos hi,hb,if_pos rfl]
      exact congrArg₂ B hx.symm hy.symm
    unfold fill
    rw [dif_neg hi,dif_neg hi]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  rw [if_neg e,tp_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ (Fin.castLE h i))
  unfold fill
  have hi' : (Fin.castLE h i).val < N := i.isLt
  rw [dif_pos hi',dif_pos hi',hb]
  exact if_neg hi

lemma prefix_run (B : Mat N) (hb : Aligned B)
    (v : Coords N m) (a : Bits N) (x : Residual h) :
    run m B v (fill a x.val) = ∑ y : Residual h, tp m B x.val y.val * v (fill a y.val) := by
  rw [run_apply,← Equiv.sum_comp (split h).symm,Fintype.sum_prod_type]
  change (∑ b : Bits N, ∑ y : Residual h,
    tp m B (fill a x.val) (fill b y.val) * v (fill b y.val)) = _
  rw [Finset.sum_eq_single a]
  · simp only [prefix_entry h B hb,if_true]
  · intro b _ ne
    simp only [prefix_entry h B hb,if_neg (Ne.symm ne),zero_mul,sum_const_zero]
  simp

lemma group_shift (c d : ℤ) (x : Stage N m) (a : Bits N) (v : Residual h) :
    group h (T N (1+2*c) (2*d) m x) a v =
      ∑ y : Residual h, tp m (close (increment N c d)) v.val y.val * group h x a y := by
  rw [group_apply,read_T,prefix_run h _ (increments N c d)]
  rfl

theorem commutes_T (f : Mask (Bits N)) (c d : ℤ) :
    slotMap h f * T N (1+2*c) (2*d) m = T N (1+2*c) (2*d) m * slotMap h f := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  funext a v
  change group h (slotMap h f (T N (1+2*c) (2*d) m x)) a v =
    group h (T N (1+2*c) (2*d) m (slotMap h f x)) a v
  rw [group_shift]
  simp only [group_slotMap,Mask.apply]
  cases e : f a with
  | none => simp [Mask.lookup]
  | some b => exact group_shift h c d x b v

theorem commutes_U (f : Mask (Bits N)) : slotMap h f * U N m = U N m * slotMap h f := by
  simpa only [mul_zero,add_zero,mul_one,T_U] using commutes_T h f 0 1

theorem commutes_L (f : Mask (Bits N)) : slotMap h f * L N m = L N m * slotMap h f := by
  simpa only [show (1:ℤ)+2*1 = 3 by rfl,mul_zero,L] using commutes_T h f 1 0

#print axioms increments
#print axioms prefix_entry
#print axioms prefix_run
#print axioms commutes_T
#print axioms commutes_U
#print axioms commutes_L

end Graviterra.MatrixSlots
