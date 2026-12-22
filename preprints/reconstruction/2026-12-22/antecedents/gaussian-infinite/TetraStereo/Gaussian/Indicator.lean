import TetraStereo.Gaussian.Fragment
import TetraStereo.Gaussian.Diagonal

/-! Indicator specialization. Each partition lives on a pair of
uniform binary words. Its weight is a positive path dilation. -/
noncomputable section
open MeasureTheory Set Real
open scoped Classical
namespace Gaussian.Indicator
open Blocks Tail

abbrev Ω (k : ℕ) := Word k × Word k
abbrev Part (k : ℕ) := Setoid (Ω k)

def entropy {k : ℕ} (p : Part k) : ℝ :=
  (∑ x : Ω k, log (Fintype.card (Ω k) / ((Finset.univ.filter
    (fun y => p.r x y)).card : ℝ))) / (Fintype.card (Ω k) : ℝ)

def energy (k : ℕ) := log (Fintype.card (Word k) : ℝ)
def weight (k : ℕ) := (√(energy k))⁻¹

theorem energy_pos (k : ℕ) : 0 < energy k := by
  unfold energy Word
  rw [Fintype.card_fin]
  exact log_pos (by exact_mod_cast Nat.one_lt_pow (by omega : k+1 ≠ 0) (by decide : 1 < 2))

theorem coarse (k : ℕ) :
    entropy (Setoid.ker (Prod.fst : Ω k → Word k)) = energy k := by
  have hp : (Fintype.card (Word k) : ℝ) ≠ 0 := by positivity
  have count (x : Ω k) : (Finset.univ.filter
      (fun y => (Setoid.ker (Prod.fst : Ω k → Word k)).r x y)).card =
      Fintype.card (Word k) := by
    rw [show (Finset.univ.filter
      (fun y => (Setoid.ker (Prod.fst : Ω k → Word k)).r x y)) =
      ({x.1} : Finset (Word k)) ×ˢ (Finset.univ : Finset (Word k)) by
        ext ⟨y,z⟩; simp [Setoid.ker, eq_comm]]
    simp
  unfold entropy energy
  simp_rw [count]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    mul_div_cancel_right₀ _ hp]
  field_simp

theorem fine (k : ℕ) : entropy (⊥ : Part k) = 2 * energy k := by
  have hp : (Fintype.card (Word k) : ℝ) ≠ 0 := by positivity
  have count (x : Ω k) : (Finset.univ.filter
      (fun y => (⊥ : Part k).r x y)).card = 1 := by
    rw [show Finset.univ.filter (fun y => (⊥ : Part k).r x y) = {x} by
      ext y; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact eq_comm]
    simp
  unfold entropy energy
  simp_rw [count]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_one, div_one, log_mul hp hp]
  field_simp
  ring

theorem scale (k : ℕ) : weight k * weight k * energy k = 1 := by
  rw [weight, ← mul_inv, ← sq, sq_sqrt (energy_pos k).le]
  exact inv_mul_cancel₀ (energy_pos k).ne'

#print axioms fine
#print axioms coarse
#print axioms scale

structure Normals where
  half : Bell
  std : Measure ℝ
  prob : IsProbabilityMeasure std
  right : ∀ a, std.real (Ici a) = upper a

attribute [instance] Normals.prob

def Coordinates (G : Normals) (μ : Measure ℝ) (v : ℝ) :=
  (μ = G.std ∧ v = 1) ∨ (μ = G.half.μ ∧ v = 1/2)

abbrev Row := ℝ × ℝ
def dot (x y : Row) := x.1 * y.1 + x.2 * y.2
def event (x : Row) (a : ℝ) := {z : Row | a ≤ dot x z}

variable {L : Type*} [Lattice L] [OrderBot L]

structure Law (d : L → ℝ) (μ : Measure ℝ) (x y : Row) (U V : ℝ → L) : Prop where
  one : ∀ a, d (U a) = (μ.prod μ).real (event x a)
  two : ∀ a, d (V a) = (μ.prod μ).real (event y a)
  both : ∀ a b, d (U a ⊓ V b) = (μ.prod μ).real (event x a ∩ event y b)

/-- Covariance rule for comparable weighted partition indicators. -/
structure Chain (L : Type*) [Lattice L] [OrderBot L] (d : L → ℝ)
    (G : Normals) (k : ℕ) where
  cut : Part k → ℝ → ℝ → L
  anti : ∀ p s, 0 < s → Antitone (cut p s)
  o2 : ∀ (p q : Part k), q ≤ p → ∀ s t : ℝ, 0 < s → 0 < t →
    ∀ μ v, Coordinates G μ v → ∀ x y : Row,
    v * dot x x = s*s*entropy p → v * dot y y = t*t*entropy q →
    v * dot x y = s*t*entropy p → Law d μ x y (cut p s) (cut q t)

variable {d : L → ℝ} {G : Normals} {k : ℕ}
namespace Chain
variable (C : Chain L d G k)
def axis (f : Read k) := C.cut (Setoid.ker f) (weight k)
def full := C.cut ⊥ (weight k / 2)
theorem pos (k : ℕ) : 0 < weight k := inv_pos.mpr (sqrt_pos.mpr (energy_pos k))

theorem frames :
    Law d G.std (1,0) (1/2,1/2) (C.axis Prod.fst) C.full ∧
    Law d G.half.μ (1,-1) (1,0) (C.axis Prod.fst) C.full := by
  have hw := scale k
  constructor
  · refine C.o2 (Setoid.ker Prod.fst) ⊥ bot_le _ _ (pos k) (half_pos (pos k)) _ 1
      (.inl ⟨rfl,rfl⟩) _ _ ?_ ?_ ?_
    all_goals simp only [dot,coarse,fine]; linarith
  · refine C.o2 (Setoid.ker Prod.fst) ⊥ bot_le _ _ (pos k) (half_pos (pos k)) _ (1/2)
      (.inr ⟨rfl,rfl⟩) _ _ ?_ ?_ ?_
    all_goals simp only [dot,coarse,fine]; linarith

theorem coordinates :
    Nested G.half d (C.axis Prod.fst) C.full ∧
    Average G.std d (C.axis Prod.fst) C.full := by
  obtain ⟨h,j⟩ := C.frames
  have u (a : ℝ) : event (1,0) a = Ici a ×ˢ (univ : Set ℝ) := by
    ext z; simp [event,dot]
  have m (a : ℝ) : event (1/2,1/2) a = {z : Row | 2*a ≤ z.1 + z.2} := by
    ext z; simp only [event, dot, mem_setOf_eq]; constructor <;> intro he <;> linarith
  have x (a : ℝ) : event (1,-1) a = X a := by
    ext z; simp [event,dot,X,sub_eq_add_neg]
  constructor
  · constructor
    · intro a; rw [h.one,u,measureReal_prod_prod,probReal_univ,mul_one,G.right]
    · intro a; rw [j.two,u,measureReal_prod_prod,probReal_univ,mul_one,G.half.right]
    · intro a; rw [j.one,x]
    · intro a b; rw [j.both,x]; simp [event,dot,M]
  · constructor
    · intro a; rw [h.two,m]
    · intro a b; rw [h.both,m]; simp [event,dot,Set.inter_def]
#print axioms frames
#print axioms coordinates
end Chain
end Gaussian.Indicator
