import TetraStereo.Combinatorics.UniversalMolDistanceLocalGram

/-! # One mirror choice for all absolute handedness requirements

The complete squared-distance table determines every product of signed
volumes. Compare each requirement with the first, including the first
with itself. Strict tests reject flat sites. This costs one mixed
determinant per hand and works for arbitrary, even disjoint, frames.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic
open Universal HexagonStrip
variable {I α : Type}

structure Mark (I : Type) where
  o : I
  a : I
  b : I
  c : I
  sense : Sense
  deriving DecidableEq, Repr

def marks : List (Constraint I) → List (Mark I)
  | [] => []
  | .hand o a b c s :: cs => ⟨o,a,b,c,s⟩ :: marks cs
  | _ :: cs => marks cs

def signQ : Sense → ℚ
  | .positive => 1
  | .negative => -1

noncomputable def signed (p : I → V) (m : Mark I) : ℝ :=
  (signQ m.sense : ℝ) * det (p m.a - p m.o) (p m.b - p m.o) (p m.c - p m.o)

theorem sign_iff (p : I → V) (m : Mark I) :
    0 < signed p m ↔ m.sense.accepts (det (p m.a-p m.o) (p m.b-p m.o) (p m.c-p m.o)) := by
  cases h : m.sense <;> simp [signed,h,signQ,Sense.accepts]

theorem reverse_sign (p : I → V) (m : Mark I) : signed (-p) m = - signed p m := by
  simp only [signed,det,Pi.neg_apply,PiLp.sub_apply,PiLp.neg_apply]
  ring

def agree (D : I → I → Expr α) (r m : Mark I) : Formula α :=
  .lt 0 (.rat (signQ r.sense * signQ m.sense) *
    mixedExpr D (r.a,r.o) (r.b,r.o) (r.c,r.o) (m.a,m.o) (m.b,m.o) (m.c,m.o))

def consistent (D : I → I → Expr α) : List (Mark I) → Formula α
  | [] => .top
  | r::ms => .all (r::ms) (agree D r)

def TableOf (D : I → I → Expr α) (ρ : α → ℝ) (p : I → V) : Prop :=
  ∀ i j, (D i j).eval ρ = ‖p i-p j‖^2

variable {D : I → I → Expr α} {ρ : α → ℝ} {p : I → V}

theorem TableOf.mirror (h : TableOf D ρ p) : TableOf D ρ (-p) := by
  intro i j
  simp only [h i j,Pi.neg_apply,neg_sub_neg,norm_sub_rev (p j) (p i)]

theorem agree_iff (h : TableOf D ρ p) (r m : Mark I) :
    (agree D r m).Holds ρ ↔ 0 < signed p r * signed p m := by
  have hx : ∀ i j, (D i j).eval ρ = ‖p i-p j‖^2 := h
  simp only [agree,Formula.Holds,Expr.eval,Rat.cast_mul,
    eval_mixed hx,signed,Nat.cast_zero]
  ring_nf

theorem consistent_iff (h : TableOf D ρ p) (ms : List (Mark I)) :
    (consistent D ms).Holds ρ ↔
      (∀ m ∈ ms, 0 < signed p m) ∨ (∀ m ∈ ms, 0 < signed (-p) m) := by
  cases ms with
  | nil => simp [consistent]
  | cons r ms =>
    rw [consistent,Formula.holds_all]
    simp_rw [agree_iff h,reverse_sign,neg_pos]
    constructor
    · intro all
      have nz := mul_self_pos.mp (all r (by simp))
      rcases lt_or_gt_of_ne nz with neg | pos
      · exact Or.inr (fun m hm =>
          neg_of_mul_pos_right (all m hm) neg.le)
      exact Or.inl (fun m hm =>
        pos_of_mul_pos_right (all m hm) pos.le)
    rintro (yes|no) m hm
    · exact mul_pos (yes _ (by simp)) (yes m hm)
    exact mul_pos_of_neg_of_neg (no _ (by simp)) (no m hm)

theorem exclusive (ms : List (Mark I)) (ne : ms ≠ []) (a : ∀ m ∈ ms, 0 < signed p m) :
    ¬ ∀ m ∈ ms, 0 < signed (-p) m := by
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil ms ne
  intro b
  have v := b m hm
  rw [reverse_sign] at v
  linarith only [a m hm,v]

assert_kernel_only agree_iff
assert_kernel_only consistent_iff
assert_kernel_only exclusive
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic
