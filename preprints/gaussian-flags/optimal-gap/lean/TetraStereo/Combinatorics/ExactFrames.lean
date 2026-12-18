import TetraStereo.Combinatorics.FrameGap

/-! From rational signed frame data, with exact independence of the
relevant scores, to a dimension-free lower bound on frame comparisons. -/
namespace Graviterra.RationalFlags
open Module SignedRank Spectator SignedFrames FanoGap
open scoped TensorProduct
noncomputable section

/-- Functionals paired with the two points in the frame with spectator i+2. -/
def left (i : Fin 7) (j : Fin 3) := i + ![2,6,1] j
def right (i : Fin 7) (j : Fin 3) := i + ![1,2,6] j

set_option maxRecDepth 4000 in
theorem dualMasks :
    ∀ i : Fin 7, ∀ j : Fin 3,
      let a := point (SignedFrames.fst i j)
      let b := point (SignedFrames.snd i j)
      let c := point (outside i 0)
      let u := functional (left i j)
      let v := functional (right i j)
      binaryDot u a = 1 ∧ binaryDot u b = 0 ∧ binaryDot u c = 0 ∧
      binaryDot v a = 0 ∧ binaryDot v b = 1 ∧ binaryDot v c = 0 := by decide

variable {ι : Type*} [Fintype ι]

/-- Product law under the uniform measure, tested by all functions. -/
def Indep (a b : ι → ℝ) : Prop := ∀ f g : ℝ → ℝ,
    (Fintype.card ι : ℝ) * ∑ i, f (a i) * g (b i) = (∑ i, f (a i)) * ∑ i, g (b i)

theorem orthogonal [Nonempty ι] {a b : ι → ℝ} (h : Indep a b) (ha : ∑ i, a i = 0) :
    ∑ i, a i * b i = 0 := by
  have e := h id id
  simp only [id_eq,ha,zero_mul,mul_eq_zero] at e
  exact e.resolve_left (by exact_mod_cast Fintype.card_ne_zero)

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

structure Reversed (p q : QFlag V) where
  rev : Fin p.levels ≃ Fin q.levels
  anti : Antitone rev
  jump : ∀ i, q.w (rev i) = p.w i
  offset : p.offset + q.offset = -(∑ i, p.w i)

structure Local (n : ℕ) (p q s u w t : QFlag V) where
  base : Basis (Fin n) ℚ V
  a : Fin n → ℝ
  b : Fin n → ℝ
  z : Fin n → ℝ
  hp : QShows base p a
  hq : QShows base q b
  hs : QShows base s z
  hu : QShows base u (fun r => -z r)
  hw : QShows base w (fun r => a r + b r)
  ht : QShows base t (fun r => a r + b r + z r)
  centered : ∑ r, a r = 0
  aa : ∑ r, a r * a r = 1
  bb : ∑ r, b r * b r = 1
  zz : ∑ r, z r * z r = 1
  ab : Indep a b
  az : Indep a z

structure Model (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] where
  P : Fin 7 → QFlag V
  N : Fin 7 → QFlag V
  W : Fin 7 → Fin 3 → QFlag V
  T : Fin 7 → Fin 4 → Fin 3 → QFlag V
  reverse : ∀ i, Reversed (P (i+2)) (N i)
  frame : ∀ i r j, Local (finrank ℚ V) (P (SignedFrames.fst i j)) (P (SignedFrames.snd i j))
    (P (outside i r)) (N i) (W i j) (T i r j)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (e : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] E) [Nontrivial E]

def liftLocal {n : ℕ} (h : finrank ℝ E = n) {p q s u w t : QFlag V}
    (f : Local n p q s u w t) : Frame E (extend e p) (extend e q) (extend e s)
    (extend e u) (extend e w) (extend e t) := by
  subst n
  letI : NeZero (finrank ℝ E) := ⟨(finrank_pos (R := ℝ) (M := E)).ne'⟩
  exact ⟨_,f.a,f.b,f.z,transport e f.hp,transport e f.hq,transport e f.hs,transport e f.hu,
    transport e f.hw,transport e f.ht,f.aa,f.bb,f.zz,orthogonal f.ab f.centered,
    orthogonal f.az f.centered⟩

def liftModel (d : Model V) : Diagram E where
  P i := extend e (d.P i)
  N i := extend e (d.N i)
  W i j := extend e (d.W i j)
  T i r j := extend e (d.T i r j)
  mirror i := ⟨(d.reverse i).rev,(d.reverse i).anti,(d.reverse i).jump,
    (d.P (i+2)).pos,(d.reverse i).offset⟩
  frame i r j := liftLocal e (dim e) (d.frame i r j)

/-- Additional opposite axes in the frames with the first spectator. -/
structure DualSlots (d : Model V) where
  first : ∀ i j, QShows (d.frame i 0 j).base (d.N (left i j)) (fun k => -(d.frame i 0 j).a k)
  second : ∀ i j, QShows (d.frame i 0 j).base (d.N (right i j)) (fun k => -(d.frame i 0 j).b k)

def meanQ (d : Model V) := (∑ r : Fin 4, mean fun i =>
  (costQ (d.T i r 0) (d.T i r 1) + costQ (d.T i r 1) (d.T i r 2) +
    costQ (d.T i r 2) (d.T i r 0))/3)/4

omit [Nontrivial E] in
theorem mean_le (d : Model V) (D : ℝ) (h : ∀ i r j k, costQ (d.T i r j) (d.T i r k) ≤ D) :
    meanQ d ≤ D := by
  have a (r i) : (costQ (d.T i r 0) (d.T i r 1) + costQ (d.T i r 1) (d.T i r 2) +
      costQ (d.T i r 2) (d.T i r 0))/3 ≤ D := by
    linarith [h i r 0 1,h i r 1 2,h i r 2 0]
  unfold meanQ mean
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr ?_
  have b := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun i _ => a r i)
      (by norm_num : (0:ℝ) ≤ 7)
  exact b.trans (by simp; linarith)

theorem mean_eq (d : Model V) : meanQ d = averageCost (liftModel e d).W := by
  rw [← elementary_eq (liftModel e d) (fun i j => (d.W i j).pos) (fun i r j => (d.T i r j).pos)]
  simp only [elementaryMean,averageCost,liftModel,cost_eq,meanQ]

variable [Nontrivial V]

abbrev Space (V : Type*) [AddCommGroup V] [Module ℚ V] := EuclideanSpace ℝ (Fin (finrank ℚ V))

def change : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] Space V :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Space])

theorem rationalGap (d : Model V) : 3/140 < meanQ d := by
  letI : NeZero (finrank ℚ V) := ⟨(finrank_pos (R := ℚ) (M := V)).ne'⟩
  rw [mean_eq change d]
  exact pairGap _

#print axioms dualMasks
#print axioms orthogonal
#print axioms mean_le
#print axioms mean_eq
#print axioms rationalGap

end
end Graviterra.RationalFlags
