import TetraStereo.Combinatorics.UniversalPoseSkew
import TetraStereo.Combinatorics.UniversalPoseParallel

/-! # Testing a moving-axis candidate without normalizing any vector

Both orders of a pair of axes occur in the search. Reversing that order
changes the sign of the candidate and avoids an extra sign variable.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip UniversalStereo UniversalCarbon Twist
open scoped InnerProductSpace

variable {α P : Type}

def scaled (a : Vec α) (r : Fin 4 → Vec α) (t : ℚ) (m : Vec α) : Formula α :=
  .and (.lt 0 (sqExpr a)) (.and (.eq (innerExpr a m) 0)
    (.all (List.finRange 4) fun i =>
      let d := innerExpr m (r i)
      .and (.lt 0 d) (.le (Expr.rat t * sqExpr (r i) * sqExpr m) (d*d))))

theorem scaled_iff (ρ : α → ℝ) (a : Vec α) (r : Fin 4 → Vec α) (t : ℚ)
    (m : Vec α) (ne : Vec.realize ρ m ≠ 0) :
    (scaled a r t m).Holds ρ ↔
      Fits (Vec.realize ρ a) (fun i => Vec.realize ρ (r i)) t (unit (Vec.realize ρ m)) := by
  have h := norm_pos_iff.mpr ne
  have e (x y : V) :
      ⟪x,unit y⟫_ℝ = ⟪x,y⟫_ℝ / ‖y‖ := by
    rw [unit,real_inner_smul_right,div_eq_inv_mul]
  have f (x y : V) :
      ⟪unit x,y⟫_ℝ = ⟪x,y⟫_ℝ / ‖x‖ := by
    rw [unit,real_inner_smul_left,div_eq_inv_mul]
  simp only [scaled,Formula.Holds,eval_sqExpr,eval_innerExpr,Rat.cast_zero,
    Nat.cast_zero,Formula.holds_all,List.mem_finRange,true_implies,
    Expr.eval,Fits,normUnit ne,one_pow,true_and,e,f,
    div_eq_zero_iff,h.ne',or_false,div_pos_iff_of_pos_right h,div_pow,
    le_div_iff₀ (sq_pos_of_pos h),sq_pos_iff,norm_ne_zero_iff]
  simp only [sq]

def candidates (ps : List P) (a : P → Vec α) (r : P → Fin 4 → Vec α)
    (t : ℚ) : Formula α :=
  .any ps fun i => .any ps fun j =>
    let m := crossExpr (a i) (a j)
    .and (.lt 0 (sqExpr m)) (.all ps fun k => scaled (a k) (r k) t m)

theorem candidates_iff (ρ : α → ℝ) (ps : List P) (full : ∀ i, i ∈ ps)
    (a : P → Vec α) (r : P → Fin 4 → Vec α) (t : ℚ) :
    (candidates ps a r t).Holds ρ ↔
      (∃ i j, cp (Vec.realize ρ (a i)) (Vec.realize ρ (a j)) ≠ 0) ∧
      Common (fun i => Vec.realize ρ (a i)) (fun i j => Vec.realize ρ (r i j)) t := by
  have atPair (i j : P) :
      let m := crossExpr (a i) (a j)
      ((.and (.lt 0 (sqExpr m)) (.all ps fun k => scaled (a k) (r k) t m) : Formula α).Holds ρ ↔
        Vec.realize ρ m ≠ 0 ∧ ∀ k, Fits (Vec.realize ρ (a k))
          (fun l => Vec.realize ρ (r k l)) t (unit (Vec.realize ρ m))) := by
    dsimp only
    simp only [Formula.Holds,Formula.holds_all,full,true_implies,eval_sqExpr,Expr.eval_ofNat,
      Nat.cast_zero,sq_pos_iff,norm_ne_zero_iff]
    exact and_congr_right fun h => forall_congr' fun _ => scaled_iff _ _ _ _ _ h
  simp only [candidates,Formula.holds_any,full,true_and,atPair,realize_cross]
  constructor
  · rintro ⟨i,j,ne,h⟩
    exact ⟨⟨i,j,ne⟩,_,h⟩
  rintro ⟨⟨i,j,ne⟩,m,h⟩
  rcases skew_candidate ne (h i).2.1 (h j).2.1 (h i).norm with e|e
  · exact ⟨i,j,ne,e ▸ h⟩
  have rev (x y : V) : cp y x = -cp x y := by
    ext l; fin_cases l <;> simp [cp] <;> ring
  refine ⟨j,i,?_,?_⟩
  · rw [rev]; exact neg_ne_zero.mpr ne
  rw [rev,show ∀ v : V, unit (-v) = -unit v by intro v; simp [unit],← e]
  exact h

assert_kernel_only scaled_iff
assert_kernel_only candidates_iff
end TetraStereo.Combinatorics.Universal.Pose
