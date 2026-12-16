import TetraStereo.Combinatorics.UniversalPoseCandidate

/-! # Elimination of the common normal over any finite block

A parallel block pools all four signed arms per index and uses a sector.
A moving block needs only ordered cross products of axes. No auxiliary
coordinates or quantified directions occur in the output.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip UniversalStereo UniversalCarbon Twist
open scoped InnerProductSpace

variable {α P : Type}

def straight (ps : List P) (p : P) (a : P → Vec α) (r : P → Fin 4 → Vec α)
    (t : ℚ) : Formula α :=
  .and (.all ps fun i => .lt 0 (sqExpr (a i))) (.and
    (.all ps fun i => .eq (sqExpr (crossExpr (a p) (a i))) 0)
    (sector (ps.product (List.finRange 4)) (a p)
      (fun k => r k.1 k.2) t))

def block (ps : List P) (p : P) (a : P → Vec α) (r : P → Fin 4 → Vec α)
    (t : ℚ) : Formula α :=
  .or (straight ps p a r t) (candidates ps a r t)

variable [Fintype P]

theorem straight_iff (ρ : α → ℝ) (ps : List P) (full : ∀ i, i ∈ ps)
    (p : P) (a : P → Vec α) (r : P → Fin 4 → Vec α) (t : ℚ)
    (orth : ∀ i j, ⟪Vec.realize ρ (a i),Vec.realize ρ (r i j)⟫_ℝ = 0) :
    (straight ps p a r t).Holds ρ ↔
      (∀ i, cp (Vec.realize ρ (a p)) (Vec.realize ρ (a i)) = 0) ∧
      Common (fun i => Vec.realize ρ (a i)) (fun i j => Vec.realize ρ (r i j)) t := by
  letI : Nonempty P := ⟨p⟩
  simp only [straight,Formula.Holds,Formula.holds_all,full,true_implies,eval_sqExpr,
    Expr.eval_ofNat,Nat.cast_zero,sq_pos_iff,norm_ne_zero_iff,realize_cross,
    sq_eq_zero_iff,norm_eq_zero]
  rw [and_left_comm]
  apply and_congr_right
  intro par
  rw [parallel_iff (a := fun i => Vec.realize ρ (a i)) (p := p) par]
  apply and_congr_right
  intro nz
  exact sector_iff _ (fun k => List.mem_product.mpr ⟨full k.1,List.mem_finRange _⟩)
    ρ (a p) (fun k : P × Fin 4 => r k.1 k.2) t
    (fun k => orth_pool (a := fun i => Vec.realize ρ (a i))
      (r := fun i j => Vec.realize ρ (r i j)) (p := p) nz par orth k.1 k.2)

theorem block_iff (ρ : α → ℝ) (ps : List P) (full : ∀ i, i ∈ ps)
    (p : P) (a : P → Vec α) (r : P → Fin 4 → Vec α) (t : ℚ)
    (orth : ∀ i j, ⟪Vec.realize ρ (a i),Vec.realize ρ (r i j)⟫_ℝ = 0) :
    (block ps p a r t).Holds ρ ↔
      Common (fun i => Vec.realize ρ (a i)) (fun i j => Vec.realize ρ (r i j)) t := by
  rw [block,Formula.Holds,straight_iff ρ ps full p a r t orth,candidates_iff ρ ps full]
  constructor
  · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
  intro h
  by_cases e : ∀ i, cp (Vec.realize ρ (a p)) (Vec.realize ρ (a i)) = 0
  · exact Or.inl ⟨e,h⟩
  push Not at e
  obtain ⟨i,ne⟩ := e
  exact Or.inr ⟨⟨p,i,ne⟩,h⟩

assert_kernel_only straight_iff
assert_kernel_only block_iff
end TetraStereo.Combinatorics.Universal.Pose
