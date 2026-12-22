import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSquareModes

/-!
# Sampled phase of a harmonic four-cycle

A common projection with the same equation of motion agrees at every
time. In particular the free centre of mass drifts with the launch velocity.
A two-dimensional block with two odd integer frequencies flips at π,
regardless of its eigenvectors.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square

open Census Real

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p q : Weights} {R : Site Y} {α σ : ℝ}

def Carries (p : Weights) (R : Site Y) (α : ℝ) : Prop :=
  ∀ x, R (field p x) = α * R x

def Signed (p : Weights) (R : Site Y) (σ : ℝ) : Prop :=
  ∀ z, R (((complete p).atTime π z).1) = σ * R z.1 ∧
    R (((complete p).atTime π z).2) = σ * R z.2

theorem Carries.project (h : Carries p R α) {x v : ℝ → Positions 4 Y}
    (m : Motion (field p) x v) : Motion (fun a => α*a) (R ∘ x) (R ∘ v) := by
  refine ⟨fun t => R.hasFDerivAt.comp_hasDerivAt t (m.position t),fun t => ?_⟩
  rw [Function.comp_apply,← h]
  exact R.hasFDerivAt.comp_hasDerivAt t (m.velocity t)

theorem Carries.same (h : Carries p R α) (g : Carries q R α)
    (t : ℝ) (z : Positions 4 Y × Positions 4 Y) :
    R (((complete p).atTime t z).1) = R (((complete q).atTime t z).1) ∧
    R (((complete p).atTime t z).2) = R (((complete q).atTime t z).2) :=
  (h.project ((complete p).run z)).unique (by fun_prop) (g.project ((complete q).run z))
    (by simp [Complete.start]) (by simp [Complete.start]) t

theorem Carries.spring {k : ℝ} (h : Carries p R (-(k^2))) (hk : k ≠ 0)
    (t : ℝ) (z : Positions 4 Y × Positions 4 Y) :
    R (((complete p).atTime t z).1) = Spring.position k (R z.1) (R z.2) t ∧
    R (((complete p).atTime t z).2) = Spring.velocity k (R z.1) (R z.2) t :=
  (h.project ((complete p).run z)).unique (Spring.smooth k) (Spring.motion hk (R z.1) (R z.2))
    (by simp [Complete.start,Spring.position]) (by simp [Complete.start,Spring.velocity]) t

theorem Carries.sign (n : ℕ) (hn : n ≠ 0) (h : Carries p R (-((n:ℝ)^2))) :
    Signed p R ((-1)^n) := by
  intro z
  have e := h.spring (by exact_mod_cast hn) π z
  simpa only [Spring.position,Spring.velocity,sin_nat_mul_pi,cos_nat_mul_pi,mul_zero,
    add_zero,zero_add,mul_comm ((-1:ℝ)^n)] using e

theorem odd_carries (y : Y) {u v μ : ℝ}
    (hu : (2*p.a+p.b)*u + p.b*v = μ*u)
    (hv : p.b*u + (2*p.c+p.b)*v = μ*v) :
    Carries p (oddMode y u v) (-μ) := by
  intro x
  rw [odd_force,hu,hv]
  simp only [oddMode,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem odd_sign (y : Y) {u v : ℝ} (n : ℕ) (hn : n ≠ 0) (hs : (-1:ℝ)^n = σ)
    (hu : (2*p.a+p.b)*u + p.b*v = (n:ℝ)^2*u)
    (hv : p.b*u + (2*p.c+p.b)*v = (n:ℝ)^2*v) :
    Signed p (oddMode y u v) σ := by
  rw [← hs]
  exact Carries.sign n hn (odd_carries y hu hv)

theorem even_sign (y : Y) (n : ℕ) (hn : n ≠ 0) (hs : (-1:ℝ)^n = σ)
    (he : 2*p.b = (n:ℝ)^2) : Signed p (evenMode y) σ := by
  rw [← hs]
  exact Carries.sign n hn (fun x => by rw [even_force,he])

theorem drift (p : Weights) (y : Y) (t : ℝ) (z : Positions 4 Y × Positions 4 Y) :
    total y (((complete p).atTime t z).1) = total y z.1 + t * total y z.2 ∧
    total y (((complete p).atTime t z).2) = total y z.2 := by
  have free : Carries p (total y) 0 := fun x => by rw [total_force,zero_mul]
  have m : Motion (fun a : ℝ => 0*a) (fun s => total y z.1 + s*total y z.2)
      (fun _ => total y z.2) := by
    constructor
    · intro s
      simpa using ((hasDerivAt_id' s).mul_const (total y z.2)).const_add (total y z.1)
    · intro s
      rw [zero_mul]
      exact hasDerivAt_const s _
  exact (free.project ((complete p).run z)).unique (by fun_prop) m
    (by simp [Complete.start]) (by simp [Complete.start]) t

/-- Even if the eigenvectors change, a common sign applies to every linear
combination in the reflection-odd plane. -/
theorem odd_pair {a b c d : ℝ} (det : a*d-b*c ≠ 0) (y : Y)
    (h : Signed p (oddMode y a b) σ) (g : Signed p (oddMode y c d) σ) (u v : ℝ) :
    Signed p (oddMode y u v) σ := by
  have join {x w : Positions 4 Y} (e : oddMode y a b x = σ * oddMode y a b w)
      (f : oddMode y c d x = σ * oddMode y c d w) :
      oddMode y u v x = σ * oddMode y u v w := by
    apply mul_left_cancel₀ det
    simp only [oddMode,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul] at e f ⊢
    linear_combination (d*u-c*v)*e + (a*v-b*u)*f
  intro z
  exact ⟨join (h z).1 (g z).1,join (h z).2 (g z).2⟩

theorem phase_of_blocks
    (he : p.b = q.b ∨ ∃ s, ∀ y : Y, Signed p (evenMode y) s ∧ Signed q (evenMode y) s)
    (hp : ∀ (y : Y) u v, Signed p (oddMode y u v) σ)
    (hq : ∀ (y : Y) u v, Signed q (oddMode y u v) σ) :
    (complete (Y := Y) p).atTime π = (complete q).atTime π := by
  funext z
  have hs (y : Y) := And.intro
    ((drift p y π z).1.trans (drift q y π z).1.symm)
    ((drift p y π z).2.trans (drift q y π z).2.symm)
  have e (y : Y) :
      evenMode y (((complete p).atTime π z).1) = evenMode y (((complete q).atTime π z).1) ∧
      evenMode y (((complete p).atTime π z).2) = evenMode y (((complete q).atTime π z).2) := by
    rcases he with eq | ⟨s,signs⟩
    · have hf (r : Weights) : Carries r (evenMode y) (-(2*r.b)) := even_force r y
      exact (hf p).same (by rw [eq]; exact hf q) π z
    · obtain ⟨a,b⟩ := signs y
      exact ⟨(a z).1.trans (b z).1.symm,(a z).2.trans (b z).2.symm⟩
  exact Prod.ext
    (coordinates (fun y => (hs y).1) (fun y => (e y).1)
      (fun y u v => (hp y u v z).1.trans (hq y u v z).1.symm))
    (coordinates (fun y => (hs y).2) (fun y => (e y).2)
      (fun y u v => (hp y u v z).2.trans (hq y u v z).2.symm))

assert_kernel_only Carries.project
assert_kernel_only Carries.same
assert_kernel_only Carries.spring
assert_kernel_only Carries.sign
assert_kernel_only odd_carries
assert_kernel_only odd_sign
assert_kernel_only even_sign
assert_kernel_only drift
assert_kernel_only odd_pair
assert_kernel_only phase_of_blocks

end TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square
end
