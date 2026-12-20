import TetraStereo.Combinatorics.CubeAdaptPaths
import Mathlib.Tactic.Ring

/-!
In a space of flags, write q for squared distance. Scaling one score
in a pair gives the radial identity by expanding a square. We use only
that identity, the midpoint comparison and elementary axioms on q.
In particular no global addition law on flags is assumed.
-/
namespace Graviterra.CubeChart
noncomputable section
variable {F ι : Type*}

structure Cone (F : Type*) where
  q : F → F → ℝ
  zero : F
  mid : F → F → F
  scale : ℝ → F → F
  symm : ∀ x y, q x y = q y x
  pos : ∀ x y, 0 ≤ q x y
  sep : ∀ x y, q x y = 0 ↔ x = y
  cat : ∀ x y z, 4 * q z (mid x y) ≤ 2 * q z x + 2 * q z y - q x y
  radial : ∀ a : ℝ, 0 ≤ a → ∀ x y,
    q (scale a x) y = a * q x y + (a^2 - a) * q x zero + (1-a) * q y zero

namespace Cone
variable (D : Cone F)

def sum (x y : F) := D.scale 2 (D.mid x y)

@[simp] lemma refl (x : F) : D.q x x = 0 := (D.sep _ _).mpr rfl

lemma collapse {x y : F} (h : D.q x y ≤ 0) : x = y :=
  (D.sep x y).mp (le_antisymm h (D.pos x y))

lemma first (x y : F) : 4 * D.q x (D.mid x y) ≤ D.q x y := by
  linarith [D.cat x y x, D.refl x]

lemma second (x y : F) : 4 * D.q y (D.mid x y) ≤ D.q x y := by
  have h := D.cat x y y
  rw [D.symm y x, D.refl] at h
  linarith

/-- Equality at the two endpoints forces the midpoint against every test. -/
lemma midpoint {x y z : F} (hx : 4 * D.q x z ≤ D.q x y)
    (hy : 4 * D.q y z ≤ D.q x y) : z = D.mid x y := by
  have h := D.cat x y z
  rw [D.symm z x, D.symm z y] at h
  exact D.collapse (by linarith)

lemma scaled (a : ℝ) (ha : 0 ≤ a) (x y : F) :
    D.q (D.scale a x) (D.scale a y) = a^2 * D.q x y := by
  rw [D.radial a ha, D.symm x (D.scale a y), D.radial a ha,
    D.radial a ha, D.refl, D.symm y x]
  ring

lemma sum_comm (x y : F) : D.sum x y = D.sum y x := by
  have h : D.mid x y = D.mid y x := by
    apply D.midpoint
    · rw [D.symm y x]; exact D.second x y
    · rw [D.symm y x]; exact D.first x y
  rw [sum, sum, h]

/-- Adding the same flag is nonexpanding, including between different charts. -/
theorem contraction (x y z : F) :
    D.q (D.sum x z) (D.sum y z) ≤ D.q x y := by
  have h := D.cat x z (D.mid y z)
  rw [D.symm _ (D.mid x z), D.symm _ x, D.symm _ z] at h
  have k := D.cat y z x
  rw [sum, sum, D.scaled 2 (by norm_num)]
  linarith [D.second y z]

structure Rigid (g : F → F) : Prop where
  zero : g D.zero = D.zero
  iso : ∀ x y, D.q (g x) (g y) = D.q x y

variable {D} {g : F → F}

lemma Rigid.mid (h : D.Rigid g) (x y : F) :
    g (D.mid x y) = D.mid (g x) (g y) := by
  apply D.midpoint
  · rw [h.iso, h.iso]; exact D.first x y
  · rw [h.iso, h.iso]; exact D.second x y

lemma Rigid.scale (h : D.Rigid g) (a : ℝ) (ha : 0 ≤ a) (x : F) :
    g (D.scale a x) = D.scale a (g x) := by
  symm
  apply (D.sep _ _).mp
  rw [D.radial a ha, h.iso, ← h.zero, h.iso, h.iso, D.symm x (D.scale a x),
      D.radial a ha, D.radial a ha, D.refl, D.refl]
  ring

lemma Rigid.sum (h : D.Rigid g) (x y : F) :
    g (D.sum x y) = D.sum (g x) (g y) := by
  rw [Cone.sum, Cone.sum, h.scale 2 (by norm_num), h.mid]
end Cone

variable [Fintype ι] {D : Cone F}

/-- The two-score law within one chart supplies precisely this isometry. -/
structure Flat (ι : Type*) [Fintype ι] (D : Cone F) where
  read : (ι → ℝ) → F
  zero : read 0 = D.zero
  euclid : ∀ x y, D.q (read x) (read y) = ∑ i, (x i - y i)^2

namespace Flat
variable (E : Flat ι D)

lemma midpoint (x y : ι → ℝ) :
    E.read ((2:ℝ)⁻¹ • (x + y)) = D.mid (E.read x) (E.read y) := by
  apply D.midpoint
  · rw [E.euclid, E.euclid, Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  rw [E.euclid, E.euclid, Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

lemma smul (a : ℝ) (ha : 0 ≤ a) (x : ι → ℝ) :
    E.read (a • x) = D.scale a (E.read x) := by
  symm
  apply (D.sep _ _).mp
  rw [D.radial a ha, ← E.zero, E.euclid, E.euclid, E.euclid,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Arbitrary signed coefficients add, including repetitions and cancellation. -/
lemma add (x y : ι → ℝ) : E.read (x+y) = D.sum (E.read x) (E.read y) := by
  rw [Cone.sum, ← E.midpoint, ← E.smul 2 (by norm_num), smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

/-- Adding a shared direction preserves distances exactly, even when
the two charts have no chosen coupling away from that direction. -/
theorem translate (G : Flat ι D) (x y z : ι → ℝ)
    (pos : E.read z = G.read z) (neg : E.read (-z) = G.read (-z)) :
    D.q (E.read (x + z)) (G.read (y + z)) = D.q (E.read x) (G.read y) := by
  apply le_antisymm
  · rw [E.add, G.add, pos]
    exact D.contraction _ _ _
  have h := D.contraction (E.read (x+z)) (G.read (y+z)) (G.read (-z))
  rw [← G.add, ← neg, ← E.add, add_neg_cancel_right, add_neg_cancel_right] at h
  exact h

def moved (g : F → F) (h : D.Rigid g) : Flat ι D where
  read x := g (E.read x)
  zero := by rw [E.zero, h.zero]
  euclid x y := (h.iso _ _).trans (E.euclid x y)
end Flat

#print axioms Cone.contraction
#print axioms Flat.add
#print axioms Flat.translate
end
end Graviterra.CubeChart
