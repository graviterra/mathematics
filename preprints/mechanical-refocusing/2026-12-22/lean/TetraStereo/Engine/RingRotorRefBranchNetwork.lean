import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefAssembly
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module

/-!
# A labelled complete bipartite spring network

There are three sites on each side, indexed from zero. The bond between
the two zero sites has an arbitrary stretch law. Away from those sites
we add opposite changes on the two matchings of the remaining square.
Masses are one and all six positions and velocities are retained.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Bipartite

open scoped InnerProductSpace
open Sum

abbrev Vertex := Fin 3 ⊕ Fin 3
abbrev Edge := Fin 3 × Fin 3
abbrev Positions (Y : Type) := PiLp 2 (fun _ : Vertex => Y)

structure Weights where
  k : ℝ
  δ : ℝ
  hk : 0 < k
  hp : 0 < k + δ
  hm : 0 < k - δ

def bonds (a : Stretch) (w : Weights) (e : Edge) : Stretch :=
  if e = (0,0) then a else
    { k := if e.1 = 0 ∨ e.2 = 0 then w.k
           else if e.1 = e.2 then w.k + w.δ else w.k - w.δ
      rest := 0
      a := 1
      hk := by split_ifs <;> first | exact w.hk | exact w.hp | exact w.hm
      hr := le_rfl
      ha := one_pos }

theorem active (a : Stretch) (w : Weights) (ha : 0 < a.rest) :
    Stretch.active (bonds a w) = {(0,0)} := by
  ext e
  by_cases he : e = (0,0) <;> simp [Stretch.active,bonds,he,ha]

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def site (i : Vertex) : Positions Y →L[ℝ] Y :=
  PiLp.proj 2 (fun _ : Vertex => Y) i

def edge (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (e : Edge) : Positions Y →L[ℝ] Y := site (inl e.1) - site (inr e.2)

theorem edge_apply (e : Edge) (x : Positions Y) :
    edge Y e x = x (inl e.1) - x (inr e.2) := rfl

def load (i : Vertex) (z : Y) : Positions Y :=
  WithLp.toLp 2 fun j => if j = i then z else 0

theorem load_inner (i : Vertex) (z : Y) (x : Positions Y) :
    ⟪load i z,x⟫_ℝ = ⟪z,x i⟫_ℝ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · simp [load]
  · intro j _ hj
    simp [load,hj]
  · simp

variable [FiniteDimensional ℝ Y]

theorem edge_adjoint (e : Edge) (z : Y) :
    (edge Y e).adjoint z = load (inl e.1) z - load (inr e.2) z := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,edge_apply,inner_sub_right,inner_sub_left,
    load_inner,load_inner]

def field (a : Stretch) (w : Weights) : Positions Y → Positions Y :=
  Stretch.force (edge Y) (bonds a w)

theorem complete (a : Stretch) (w : Weights) : Complete (field (Y := Y) a w) :=
  (Stretch.split _ _).complete

theorem regular (a : Stretch) (w : Weights) : ContDiff ℝ 1 (field (Y := Y) a w) :=
  (Stretch.split _ _).regular

theorem left_force (a : Stretch) (w : Weights) (x : Positions Y) (i : Fin 3) :
    field a w x (inl i) =
      ∑ j : Fin 3, (bonds a w (i,j)).pull (x (inl i) - x (inr j)) := by
  simp [field,Stretch.force,assembled,edge_adjoint,edge_apply,load,
    Fintype.sum_prod_type]

theorem right_force (a : Stretch) (w : Weights) (x : Positions Y) (j : Fin 3) :
    field a w x (inr j) =
      - ∑ i : Fin 3, (bonds a w (i,j)).pull (x (inl i) - x (inr j)) := by
  simp [field,Stretch.force,assembled,edge_adjoint,edge_apply,load,
    Fintype.sum_prod_type]

assert_kernel_only active
assert_kernel_only edge_apply
assert_kernel_only load_inner
assert_kernel_only edge_adjoint
assert_kernel_only complete
assert_kernel_only regular
assert_kernel_only left_force
assert_kernel_only right_force

end TetraStereo.Engine.RingSaddle.Passage.Bipartite
end
