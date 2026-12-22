import TetraStereo.Gaussian.Assembly

/-! Truncated pure summands generate the finite staircase required for
the ray comparison. All levels and real scale parameters are arbitrary. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Gaussian.FiniteRays
open Local Rays Assembly

variable {α : Type*} [Lattice α] [BoundedOrder α]
variable {M : Type*} [Lattice M]
variable (X : Tower α) (v : Index M)

/-- cap s = σ_s o. piece P u b = σ_u P ⊔ σ_b o, so all indices are
finite. The real extension of truncated rank is set to zero below depth zero. -/
structure Truncation where
  mass : ℝ
  cap : ℝ → M
  piece : α → ℝ → ℝ → M
  rank : α → ℝ → ℝ
  cap_idx : ∀ s, v.val (cap s) = s * mass
  cap_mono : Monotone cap
  increasing : ∀ P, Monotone (rank P)
  at_nat : ∀ P (n : ℕ), rank P n = X.r n P
  pure : ∀ P, X.Pure P → ∀ d, 0 ≤ d → rank P d = d * X.r 1 P
  idx : ∀ P u b, b ≤ u → v.val (piece P u b) = b * mass + rank P (u-b)
  mono : ∀ u b, Monotone (fun P => piece P u b)
  ceiling : ∀ P u b, b ≤ u → piece P u b ≤ cap u
  bottom : ∀ P u, piece P u u = cap u
  thicken : ∀ P u s b, b ≤ s → s ≤ u → piece P u b ⊔ cap s = piece P u s
  clip : ∀ P, X.Pure P → ∀ u s b, b ≤ s → s ≤ u →
    piece P u b ⊓ cap s = piece P s b

variable {X v} (T : Truncation X v)

theorem single (P : α) {b s u : ℝ} (hs : b ≤ s) (hu : s ≤ u) :
    inc v (T.piece P u b) (T.cap s) = T.rank P (u-s) := by
  unfold inc
  rw [T.thicken _ _ _ _ hs hu, T.idx _ _ _ hu, T.cap_idx, add_sub_cancel_left]

def scaled (P : α) (u b : ℝ) (t : ℝ) := T.piece P (t*u) (t*b)

def layer {b s u : ℝ} (hb : b ≤ s) (hu : s < u)
    {P Q : α} (hp : X.Pure P) (hq : X.Pure Q) :
    Layer X v (scaled T (P ⊔ Q) u b) (fun t => T.cap (t*s))
      ((X.r 1 P - X.r 1 (P ⊓ Q) + X.r 1 Q) * (u-s)) where
  P := P
  Q := Q
  pureP := hp
  pureQ := hq
  g := u-s
  pos := sub_pos.mpr hu
  weight := rfl
  trunc := T.rank (P ⊔ Q)
  increasing := T.increasing _
  integer := T.at_nat _
  scale := by
    intro t ht
    unfold scaled
    rw [single T _ (mul_le_mul_of_nonneg_left hb ht.le)
      (mul_le_mul_of_nonneg_left hu.le ht.le), mul_sub]

/-- R is the ideal pure cut at the most recent level s. Actual and saturated
joins are updated recursively, with no convergence or index assumptions
on the joins themselves. -/
inductive Chain (b : ℝ) : ℝ → α → (ℝ → M) → (ℝ → M) → ℝ → Prop
| start : Chain b b ⊤ (fun t => T.cap (t*b)) (fun t => T.cap (t*b)) (b * T.mass)
| step {s R a z h} (prev : Chain b s R a z h) (u : ℝ) (hu : s < u)
    (P Q A : α) (hp : X.Pure P) (hq : X.Pure Q) (ha : X.Pure A)
    (inc : P ⊔ Q ≤ A) (nested : A ≤ R)
    (rank : X.r 1 A = X.r 1 P - X.r 1 (P ⊓ Q) + X.r 1 Q) :
    Chain b u A (fun t => scaled T (P ⊔ Q) u b t ⊔ a t)
      (fun t => scaled T A u b t ⊔ z t) (h + X.r 1 A * (u-s))


theorem staircase {b s R a z h} (C : Chain T b s R a z h) :
    Stack X v a z h ∧ b ≤ s ∧
    ∀ t > 0, scaled T R s b t ≤ z t ∧ z t ≤ T.cap (t*s) := by
  induction C with
  | start =>
    refine ⟨.base _ _ (fun _ _ => by rw [T.cap_idx, mul_assoc]), le_rfl, ?_⟩
    intro t ht
    exact ⟨(T.bottom _ _).le, le_rfl⟩
  | @step s R a z h _ u hu P Q A hp hq ha inc nested rank ih =>
    obtain ⟨stack,hs,bd⟩ := ih
    refine ⟨?_, hs.trans hu.le, ?_⟩
    · refine .next stack _ _ (fun t => T.cap (t*s)) _ (fun t _ => T.mono _ _ inc)
        (fun t ht => (bd t ht).2) ?_ ?_ ?_
      · intro t ht
        unfold scaled
        rw [T.clip A ha _ _ _ (mul_le_mul_of_nonneg_left hs ht.le)
          (mul_le_mul_of_nonneg_left hu.le ht.le)]
        exact (T.mono _ _ nested).trans (bd t ht).1
      · intro t ht
        unfold scaled
        have ht' := mul_le_mul_of_nonneg_left hu.le ht.le
        rw [single T _ (mul_le_mul_of_nonneg_left hs ht.le) ht',
          T.pure _ ha _ (sub_nonneg.mpr ht')]
        ring
      · rw [rank]
        exact layer T hs hu hp hq
    · intro t ht
      exact ⟨le_sup_left, sup_le (T.ceiling _ _ _
        (mul_le_mul_of_nonneg_left (hs.trans hu.le) ht.le))
        ((bd t ht).2.trans (T.cap_mono (mul_le_mul_of_nonneg_left hu.le ht.le)))⟩

variable {F : Type*} (p : Family F)
def FiniteData : Prop :=
  ∀ x y, p.finite x → p.finite y →
    ∃ (b s : ℝ) (R Q : α) (a c z : ℝ → M) (h m : ℝ),
      Chain T b s R a c h ∧ Chain T b s Q z z m ∧
      (∀ t > 0, z t ≤ a t) ∧ p.h x y = h - m ∧
      (∀ t > 0, p.H t x y = (v.val (a t) - v.val (z t)) / t)

theorem present (d : FiniteData T p) : Presentation X v p := by
  intro x y hx hy
  obtain ⟨_,_,_,_,a,c,z,h,m,j,k,i,g,l⟩ := d x y hx hy
  exact ⟨a,c,z,h,m,(staircase T j).1,(staircase T k).1,i,g,l⟩

variable [IsModularLattice α]

theorem exact_single {b s R a h} (C : Chain T b s R a a h) (t : ℝ) (ht : 0 < t) :
    v.val (a t) = t * h :=
  ((levels_limit (stack_levels X v (staircase T C).1)).1 t ht).2

theorem isometry_at_infinity (data : FiniteData T p)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x y : Ω → F)
    (meas : ∀ t > 0, AEStronglyMeasurable (fun s => p.H t (x s) (y s)) μ)
    (hint : Integrable (fun s => p.h (x s) (y s)) μ)
    (D : ℝ → ℝ) (d : ℝ) (pos : ∀ t > 0, 0 ≤ D t) (nn : 0 ≤ d)
    (localLaw : ∀ t > 0, (D t)^2 = 2 * ∫ s, p.H t (x s) (y s) ∂μ)
    (globalLaw : d^2 = 2 * ∫ s, p.h (x s) (y s) ∂μ) :
    Tendsto D atTop (𝓝 d) :=
  asymptotic_isometry X v p (present T p data) x y meas hint D d pos nn localLaw globalLaw

#print axioms staircase
#print axioms exact_single
#print axioms isometry_at_infinity
end Gaussian.FiniteRays
