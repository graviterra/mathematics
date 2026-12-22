import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRingLaw

/-!
# Networks allowing both zero and positive rest lengths
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ι] {J : ι → X →L[ℝ] Y} {a i : ι} {k : ι → ℝ} {T : X →L[ℝ] X}
    {W : Submodule ℝ X} {z : Y}


/-- A zero rest length is permitted. In that case the radius parameter
does not enter the force. -/
structure Stretch where
  k : ℝ
  rest : ℝ
  a : ℝ
  hk : 0 < k
  hr : 0 ≤ rest
  ha : 0 < a

namespace Stretch

def radius (p : Stretch) (x : Y) := Real.sqrt (‖x‖^2 + p.a^2)

def pull (p : Stretch) (x : Y) :=
  (-p.k) • x + (p.k*p.rest/p.radius x) • x

omit [FiniteDimensional ℝ Y] [InnerProductSpace ℝ Y] in
theorem radius_positive (p : Stretch) (x : Y) : 0 < p.radius x := by
  have hp := p.ha
  unfold radius
  positivity

omit [FiniteDimensional ℝ Y] [InnerProductSpace ℝ Y] in
theorem radius_sq (p : Stretch) (x : Y) : p.radius x ^ 2 = ‖x‖^2+p.a^2 :=
  Real.sq_sqrt (by positivity)

omit [FiniteDimensional ℝ Y] in
theorem pull_zero (p : Stretch) : p.pull (0:Y) = 0 := by simp [pull]

def active (p : ι → Stretch) := Finset.univ.filter fun i => 0 < (p i).rest

/-- A placeholder rest value outside the active set. Only terms in
the active set are ever evaluated as softened bonds. -/
def bond (J : ι → X →L[ℝ] Y) (p : ι → Stretch) (i : ι) : Bond X Y where
  J := J i
  k := (p i).k
  rest := if 0 < (p i).rest then (p i).rest else 1
  a := (p i).a
  hk := (p i).hk
  hr := by split <;> positivity
  ha := (p i).ha

def passive (p : ι → Stretch) (i : ι) :=
  if 0 < (p i).rest then 0 else (p i).k

variable (J : ι → X →L[ℝ] Y) (p : ι → Stretch)

def stiffness := linearBonds J fun i => (p i).k
def test := detector (active p) (bond J p)
def force := assembled J (fun i => (p i).pull)
def energy := Refocus.energy (active p) (bond J p) (linearBonds J (passive p))

theorem test_iff (x : X) :
    test J p x = 0 ↔ ∀ i, 0 < (p i).rest → J i x = 0 := by
  rw [test,detector_iff]
  simp [active,bond]

theorem linear : linearBonds J (passive p) + test J p = stiffness J p := by
  classical
  unfold stiffness test detector linearBonds active
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : 0 < (p i).rest <;> simp [passive,hp,bond,Bond.linear]

end Stretch

assert_kernel_only Stretch.radius_positive
assert_kernel_only Stretch.radius_sq
assert_kernel_only Stretch.pull_zero
assert_kernel_only Stretch.test_iff
assert_kernel_only Stretch.linear

end TetraStereo.Engine.RingSaddle.Passage
end
