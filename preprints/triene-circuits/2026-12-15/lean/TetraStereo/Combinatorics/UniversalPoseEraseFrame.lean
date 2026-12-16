import TetraStereo.Combinatorics.UniversalPoseStreamBasic

/-! # A fixed polynomial counterexample template for deleting a frame

The inputs are four rational frames with unnormalized signed rays. A
counterexample uses one real threshold and one common real orientation.
The first frame is the proposed deletion. The other three need not be
distinct or share an axis, and no normalization or transversality is
assumed by the template.
-/
namespace TetraStereo.Combinatorics.Universal.Pose.Erase
open HexagonStrip UniversalStereo UniversalCarbon
open scoped InnerProductSpace

structure Frame where
  axis : Fin 3 → ℚ
  rays : Fin 4 → Fin 3 → ℚ

noncomputable def Frame.a (x : Frame) : V := WithLp.toLp 2 (fun k => (x.axis k : ℝ))
noncomputable def Frame.r (x : Frame) (j : Fin 4) : V :=
  WithLp.toLp 2 (fun k => (x.rays j k : ℝ))

abbrev Port := Fin 4 × Option (Fin 4) × Fin 3
abbrev Slot := Option (Fin 3) ⊕ Port

def supply (v : Fin 4 → Frame) : Port → ℚ
  | (i,none,k) => (v i).axis k
  | (i,some j,k) => (v i).rays j k

def channel (v : Fin 4 → Frame) : Slot → ℚ :=
  Sum.elim (fun _ => 0) (supply v)

def hidden : List Slot := [.inl none,.inl (some 0),.inl (some 1),.inl (some 2)]

def direction : Vec Slot := fun k => .var (.inl (some k))
def margin : Expr Slot := .var (.inl none)
def point (i : Fin 4) (j : Option (Fin 4)) : Vec Slot :=
  fun k => .var (.inr (i,j,k))

def plane {α : Type} (a : Vec α) (r : Fin 4 → Vec α)
    (t : Expr α) (m : Vec α) : Formula α :=
  .and (.lt 0 (sqExpr a)) (.and (.eq (innerExpr a m) 0)
    (.and (.eq (sqExpr m) 1)
      (.all (List.finRange 4) fun i =>
        let d := innerExpr m (r i)
        .and (.lt 0 d) (.le (t * sqExpr (r i)) (d*d)))))

theorem plane_iff {α : Type} (ρ : α → ℝ) (a : Vec α) (r : Fin 4 → Vec α)
    (t : Expr α) (m : Vec α) :
    (plane a r t m).Holds ρ ↔
    Fits (Vec.realize ρ a) (fun i => Vec.realize ρ (r i)) (t.eval ρ) (Vec.realize ρ m) := by
  simp only [plane,Formula.Holds,eval_sqExpr,eval_innerExpr,Formula.holds_all,
    Expr.eval_ofNat,Expr.eval_mul,Nat.cast_zero,Nat.cast_one,List.mem_finRange,true_implies,
    Fits,sq_pos_iff,norm_ne_zero_iff]
  simp only [sq]

def keep (i : Fin 4) := plane (point i none) (fun j => point i (some j)) margin direction
def bad : Formula Slot := .and (keep 1) (.and (keep 2) (.and (keep 3) (.not (keep 0))))

variable (v : Fin 4 → Frame) (ρ : Slot → ℝ)

def FixedData := ∀ j, ρ (.inr j) = (supply v j : ℝ)

theorem keep_iff (e : FixedData v ρ) (i : Fin 4) :
    (keep i).Holds ρ ↔ Fits (v i).a (v i).r (margin.eval ρ) (Vec.realize ρ direction) := by
  have a : Vec.realize ρ (point i none) = (v i).a := by
    ext j
    exact e (i,none,j)
  have r (k) : Vec.realize ρ (point i (some k)) = (v i).r k := by
    ext j
    exact e (i,some k,j)
  rw [keep,plane_iff,a]
  simp only [r]

def Fails (t : ℝ) (m : V) :=
  Fits (v 1).a (v 1).r t m ∧ Fits (v 2).a (v 2).r t m ∧
  Fits (v 3).a (v 3).r t m ∧ ¬ Fits (v 0).a (v 0).r t m

theorem bad_iff (e : FixedData v ρ) :
    bad.Holds ρ ↔ Fails v (margin.eval ρ) (Vec.realize ρ direction) := by
  simp only [bad,Formula.Holds,keep_iff v ρ e,Fails]

assert_kernel_only plane_iff
assert_kernel_only keep_iff
assert_kernel_only bad_iff
end TetraStereo.Combinatorics.Universal.Pose.Erase
