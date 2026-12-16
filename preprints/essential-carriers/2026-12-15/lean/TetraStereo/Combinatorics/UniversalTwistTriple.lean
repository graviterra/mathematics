import TetraStereo.Combinatorics.UniversalTwistSharp
import TetraStereo.Combinatorics.UniversalTwistMeanProject

/-! # Only triples through one worst pair can obstruct a common direction

A failure can be exposed by at most three members of the original family.
Even when the worst pair is tied we may choose any one of the minimizers.
-/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip
open scoped InnerProductSpace

private theorem scalar {a b c : ℝ} (tb : a ≤ b) (tc : a ≤ c)
    (bc : b ≤ c) (p : 0 < 1+a+b+c)
    (gram : 1+2*a*b*c = a^2+b^2+c^2) : 0 < b+c := by
  by_contra! neg
  have l : 0 < 1+a := by linarith
  have h : 1 < 2*(1+c) := by linarith
  have v : 1+a < (1+b)*(2*(1+c)) := by
    linarith only [mul_lt_mul_of_pos_left h (by linarith : 0 < 1+b),tb]
  have e : (1+a+b+c)^2 = (1+a)*((1+b)*(2*(1+c))) := by linear_combination -gram
  linarith only [e,mul_lt_mul_of_pos_left v l,
    pow_le_pow_left₀ p.le (show 1+a+b+c ≤ 1+a by linarith) 2]

variable {ι : Type} {axis : V} {U : ι → V} {x y : ι} {q : ℝ}

def Worst (U : ι → V) (x y : ι) : Prop :=
  ∀ i j, ⟪U x,U y⟫_ℝ ≤ ⟪U i,U j⟫_ℝ

def Triple (a b c : V) : Prop := 0 < 1+⟪a,b⟫_ℝ+⟪a,c⟫_ℝ+⟪b,c⟫_ℝ

theorem triple_norm {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    Triple a b c ↔ 1 < ‖a+b+c‖^2 := by
  rw [Triple,norm_add_sq_real,norm_add_sq_real,ha,hb,hc,inner_add_left]
  constructor <;> intro h <;> linarith

theorem Align.triple (h : Align axis U q) (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) (i j k : ι) :
    Triple (U i) (U j) (U k) := by
  obtain ⟨d,od,nd,r⟩ := h
  have t (u) : Mean.Ray axis (U u) := ⟨orth u,norm u⟩
  have s (u) : 0 < ⟪U u,d⟫_ℝ := by rw [real_inner_comm]; exact (r u).1
  have p := Mean.lower ne (t i) (t j) (t k) ⟨od,nd⟩ (s i) (s j) (s k)
  rw [inner_add_left] at p
  unfold Triple
  linarith only [p]

theorem Worst.one_positive (w : Worst U x y) (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0)
    (i) (t : Triple (U x) (U y) (U i)) : 0 < ⟪U x,U i⟫_ℝ + ⟪U y,U i⟫_ℝ := by
  have g := gram_three ne (orth x) (orth y) (orth i) (norm x) (norm y) (norm i)
  rcases le_total ⟪U x,U i⟫_ℝ ⟪U y,U i⟫_ℝ with e|e
  · exact scalar (w x i) (w y i) e t g
  rw [add_comm]
  apply scalar (w y i) (w x i) e
  · unfold Triple at t
    linarith only [t]
  linarith only [g]

theorem Worst.positive (w : Worst U x y) (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0)
    (t : ∀ i, Triple (U x) (U y) (U i)) (i) : 0 < ⟪U x,U i⟫_ℝ + ⟪U y,U i⟫_ℝ :=
  w.one_positive ne norm orth i (t i)

variable [Fintype ι] [Nonempty ι]

theorem Worst.cut (w : Worst U x y) (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) :
    Align axis U q ↔ 2*q-1 ≤ ⟪U x,U y⟫_ℝ ∧
      ∀ i, 0 < ⟪U x,U i⟫_ℝ + ⟪U y,U i⟫_ℝ := by
  refine ⟨fun h => ⟨(h.pairs norm x y).2,w.positive ne norm orth (h.triple ne norm orth x y)⟩,?_⟩
  rintro ⟨b,p⟩
  have s : Support axis U := ⟨U x+U y,by rw [inner_add_right,orth,orth,add_zero],
    fun i => by rw [inner_add_left]; exact p i⟩
  obtain ⟨i,j,a⟩ := s.optimum ne norm orth
  exact a.weaken (by linarith only [b,w i j])

theorem triples_iff (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) :
    Align axis U q ↔ (∀ i j, 2*q-1 ≤ ⟪U i,U j⟫_ℝ) ∧
      ∀ i j k, 1 < ‖U i + U j + U k‖^2 := by
  constructor
  · exact fun h => ⟨fun i j => (h.pairs norm i j).2,fun i j k =>
      (triple_norm (norm i) (norm j) (norm k)).mp (h.triple ne norm orth i j k)⟩
  rintro ⟨b,t⟩
  obtain ⟨⟨x,y⟩,_,least⟩ := Finset.univ.exists_min_image
    (fun z : ι × ι => ⟪U z.1,U z.2⟫_ℝ) Finset.univ_nonempty
  have w : Worst U x y := fun i j => least (i,j) (Finset.mem_univ _)
  exact (w.cut ne norm orth).mpr ⟨b x y,w.positive ne norm orth fun i =>
    (triple_norm (norm x) (norm y) (norm i)).mpr (t x y i)⟩

assert_kernel_only Worst.positive
assert_kernel_only Worst.cut
assert_kernel_only triples_iff
end TetraStereo.Combinatorics.Universal.Twist
