import TetraStereo.Gaussian.Local
import TetraStereo.Gaussian.Rays

noncomputable section
open Filter Topology MeasureTheory
namespace Gaussian.Assembly
open Local Rays

variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α]
variable {M : Type*} [Lattice M] {F : Type*}
variable (X : Tower α) (v : Index M)

omit [IsModularLattice α] in
def identityMap : MatrixMap X X where
  push := id
  pull := id
  gc := fun _ _ => Iff.rfl
  commute := fun _ => rfl
  quotient := by
    intro n A B h
    change X.r n (A ⊔ B) - X.r n B = X.r n A - X.r n (A ⊓ B)
    linarith [X.modular n A B h]

/-- g is the distance between adjacent scores. The truncation at depth gt
gives the actual increment over the cap, as in (4) of the manuscript. -/
structure Layer (r c : ℝ → M) (w : ℝ) where
  P : α
  Q : α
  pureP : X.Pure P
  pureQ : X.Pure Q
  g : ℝ
  pos : 0 < g
  weight : w = (X.r 1 P - X.r 1 (P ⊓ Q) + X.r 1 Q) * g
  trunc : ℝ → ℝ
  increasing : Monotone trunc
  integer : ∀ n : ℕ, trunc n = X.r n (P ⊔ Q)
  scale : ∀ t > 0, inc v (r t) (c t) = trunc (t * g)

theorem layer_limit {r c : ℝ → M} {w : ℝ} (L : Layer X v r c w) :
    Tendsto (fun t => inc v (r t) (c t) / t) atTop (𝓝 w) := by
  have h : Tendsto (fun n : ℕ => X.r n (L.P ⊔ L.Q) / n) atTop
      (𝓝 (X.r 1 L.P - X.r 1 (L.P ⊓ L.Q) + X.r 1 L.Q)) := by
    apply (((identityMap X).slope L.pureP L.pureQ).add tendsto_const_nhds).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [MatrixMap.cost, identityMap, id_eq]
    rw [X.pure_rank L.pureQ n, sub_div]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn']
    ring
  have ht : Tendsto (fun t : ℝ => t * L.g) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos L.pos).2 tendsto_id
  rw [L.weight]
  apply (((interpolate h L.trunc L.increasing L.integer).comp ht).mul_const L.g).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t hpos
  rw [L.scale t hpos, Function.comp_apply, div_mul_eq_div_div, div_mul_cancel₀ _ L.pos.ne']


/-- A stack uses only the rank and order data at successive levels. -/
inductive Stack : (ℝ → M) → (ℝ → M) → ℝ → Prop
| base (a : ℝ → M) (h : ℝ) (init : ∀ t > 0, v.val (a t) = t * h) : Stack a a h
| next {a b : ℝ → M} {h : ℝ} (prev : Stack a b h)
    (r p c : ℝ → M) (w : ℝ)
    (sat : ∀ t > 0, r t ≤ p t) (bound : ∀ t > 0, b t ≤ c t)
    (pure : ∀ t > 0, p t ⊓ c t ≤ b t)
    (size : ∀ t > 0, inc v (p t) (c t) = t * w)
    (raw : Layer X v r c w) :
    Stack (fun t => r t ⊔ a t) (fun t => p t ⊔ b t) (h + w)

theorem stack_levels {a b : ℝ → M} {h : ℝ} (s : Stack X v a b h) :
    Levels v a b h := by
  induction s with
  | base a h hi => exact .base a h hi
  | next _ r p c w sat bound pure size raw ih =>
    exact .next ih r p c w sat bound pure size (layer_limit X v raw)

variable (p : Family F)

def Presentation : Prop :=
  ∀ x y, p.finite x → p.finite y →
    ∃ (a b z : ℝ → M) (h m : ℝ), Stack X v a b h ∧ Stack X v z z m ∧
      (∀ t > 0, z t ≤ a t) ∧ p.h x y = h - m ∧
      (∀ t > 0, p.H t x y = (v.val (a t) - v.val (z t)) / t)

theorem realize (data : Presentation X v p) : Presented p v := by
  intro x y hx hy
  obtain ⟨a,b,z,h,m,l,lz,hz,hglob,hloc⟩ := data x y hx hy
  exact ⟨a,b,z,h,m,stack_levels X v l,hz,
    fun t ht => ((levels_limit (stack_levels X v lz)).1 t ht).2,hglob,hloc⟩

theorem asymptotic_isometry (data : Presentation X v p)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x y : Ω → F)
    (meas : ∀ t > 0, AEStronglyMeasurable (fun s => p.H t (x s) (y s)) μ)
    (hint : Integrable (fun s => p.h (x s) (y s)) μ)
    (D : ℝ → ℝ) (d : ℝ) (pos : ∀ t > 0, 0 ≤ D t) (nn : 0 ≤ d)
    (localLaw : ∀ t > 0, (D t)^2 = 2 * ∫ s, p.H t (x s) (y s) ∂μ)
    (globalLaw : d^2 = 2 * ∫ s, p.h (x s) (y s) ∂μ) :
    Tendsto D atTop (𝓝 d) :=
  distance_limit p (realize X v p data) x y meas hint D d pos nn localLaw globalLaw

#print axioms layer_limit
#print axioms asymptotic_isometry
end Gaussian.Assembly
