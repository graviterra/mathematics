import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Double counting the 21 incident polar squares and the 42 anchored
line comparisons, with the same cyclic labels as the signed frames. -/
namespace Graviterra.PolarMean
noncomputable section

def δ (j : Fin 3) : Fin 7 := if j = 0 then 0 else if j = 1 then 1 else 3
def anchor (u : Fin 7) (j : Fin 3) := u + δ j
def line (r : Fin 7) (j : Fin 3) := r - δ j

def point : Fin 7 → ℕ := ![1,2,4,3,6,7,5]
def functional : Fin 7 → ℕ := ![4,1,3,7,6,5,2]
def dot (u r : Fin 7) :=
  let w := functional u &&& point r
  (w % 2 + w / 2 % 2 + w / 4 % 2) % 2

/- Incident pairs have unique coordinates (u,j) with r=u+δ j. -/
set_option maxRecDepth 6000 in
theorem incidences :
    (∀ u r, dot u r = 0 ↔ r = anchor u 0 ∨ r = anchor u 1 ∨ r = anchor u 2) ∧
    (∀ u i j, anchor u i = anchor u j → i = j) ∧
    (∀ r i j, line r i = line r j → i = j) := by decide

/-- The other positive points on the line through r at slot k. -/
def y (r : Fin 7) (k : Fin 3) (e : Bool) :=
  anchor (line r k) (k + if e then 2 else 1)

/-- The other functionals on the dual line through u at slot k.
Their order is reversed to make just the final cell cross. -/
def x (u : Fin 7) (k : Fin 3) (f : Bool) :=
  line (anchor u k) (k + if f then 1 else 2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem corners : ∀ u j, ∀ k : Fin 3, k ≠ j →
    let r := anchor u j
    (point (y r k false) ^^^ point (y r k true)) = point r ∧
    (functional (x u k false) ^^^ functional (x u k true)) = functional u ∧
    (∀ e, dot u (y r k e) = 1 ∧ dot (x u k e) r = 1) := by decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem matching : ∀ u j, ∀ i l e : Bool,
    let r := anchor u j
    let k := j + if i then 2 else 1
    let t := j + if l then 2 else 1
    dot (x u t (if i && l then !e else e)) (y r k e) = 0 := by decide

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
abbrev Costs (K : Type*) := Fin 7 → Fin 3 → K

/-- The slot k of P r k specifies the positive line r−δ k, with
anchor r. The slot of N u k specifies the dual line u+δ k, with
anchor u. The incident pair (u,j) omits slot j in each list. -/
def square (P N : Costs K) (u : Fin 7) (j : Fin 3) :=
  P (anchor u j) (j+1) + P (anchor u j) (j+2) + (N u (j+1) + N u (j+2))

def mean (P N : Costs K) := ((∑ r, ∑ k, P r k) + (∑ u, ∑ k, N u k)) / 42

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem shift (P : Costs K) (c : Fin 3) (d : Fin 3 → Fin 7) :
    (∑ u : Fin 7, ∑ j : Fin 3, P (u + d j) (j+c)) = ∑ r, ∑ j, P r j := by
  rw [Finset.sum_comm, Finset.sum_comm (f := P)]
  have h (j : Fin 3) : (∑ u, P (u+d j) (j+c)) = ∑ u, P u (j+c) :=
    Equiv.sum_comp (Equiv.addRight (d j)) (fun u => P u (j+c))
  simp only [h]
  exact Equiv.sum_comp (Equiv.addRight c) (fun j => ∑ u, P u j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem twice (P N : Costs K) :
    (∑ u, ∑ j, square P N u j) =
      2 * ((∑ r, ∑ k, P r k) + (∑ u, ∑ k, N u k)) := by
  have n (c) : (∑ u, ∑ j, N u (j+c)) = ∑ r, ∑ j, N r j := by
    simpa using shift N c (fun _ => 0)
  simp only [square,anchor,Finset.sum_add_distrib,shift,n]
  ring

theorem half (P N : Costs K) (h : ∀ u j, 2 ≤ square P N u j) : 1/2 ≤ mean P N := by
  have z := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h u j))
  rw [twice] at z
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  norm_num at z
  unfold mean
  linarith

variable {ι : Type*} [Fintype ι]
def mix (w : ι → K) (A : ι → Costs K) : Costs K := fun r k => ∑ i, w i * A i r k

/-- Variance weights may be arbitrary. For independent blocks the
squared costs add with these weights. The averaging itself needs only
the weighted cost decomposition. -/
theorem blocks (w : ι → K) (hw : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1)
    (P N : ι → Costs K) (h : ∀ i u j, 2 ≤ square (P i) (N i) u j) (u j) :
    2 ≤ square (mix w P) (mix w N) u j := by
  have g := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i u j) (hw i))
  rw [← Finset.sum_mul,one,one_mul] at g
  simpa only [square,mix,mul_add,Finset.sum_add_distrib] using g

#print axioms matching
#print axioms twice
#print axioms half
#print axioms blocks
end
end Graviterra.PolarMean

namespace Graviterra.PolarMean
noncomputable section
variable {K : Type*} [Field K]

/-- For anchor-independent costs every line of each sign occurs six times. -/
theorem six (P N : Fin 7 → K) :
    (∑ u, ∑ j, square (fun r k => P (line r k)) (fun i k => N (anchor i k)) u j) =
      6 * ((∑ l, P l) + (∑ l, N l)) := by
  have sum (A : Fin 7 → K) (d : Fin 3 → Fin 7) :
      (∑ r, ∑ j, A (r+d j)) = 3 * ∑ r, A r := by
    have e (j) : (∑ r, A (r+d j)) = ∑ r, A r := Equiv.sum_comp (Equiv.addRight (d j)) A
    rw [Finset.sum_comm]
    simp [e]
  rw [twice]
  simp only [line,anchor,sub_eq_add_neg]
  rw [sum P (fun j => -δ j),sum N δ]
  ring

#print axioms six
end
end Graviterra.PolarMean

namespace Graviterra.PolarMean
noncomputable section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The bound on the maximum can be sharp only if all 42 anchored
entries attain it. No equality of costs on the same line is assumed. -/
theorem rigid (P N : Costs K) (h : ∀ u j, 2 ≤ square P N u j)
    (hp : ∀ r k, P r k ≤ 1/2) (hn : ∀ u k, N u k ≤ 1/2) :
    (∀ r k, P r k = 1/2) ∧ (∀ u k, N u k = 1/2) := by
  have sharp (u j) : P (anchor u j) (j+1) = 1/2 ∧ N u (j+1) = 1/2 := by
    have big := h u j
    unfold square at big
    constructor <;> linarith only [big, hp (anchor u j) (j+1), hp (anchor u j) (j+2),
      hn u (j+1), hn u (j+2)]
  constructor
  · intro r k
    simpa [anchor,line] using (sharp (line r (k-1)) (k-1)).1
  · intro u k
    simpa using (sharp u (k-1)).2

#print axioms rigid
end
end Graviterra.PolarMean

namespace Graviterra.PolarMean
noncomputable section
variable {K : Type*} [Field K] {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Exact block differences on a common finite sample space. This
identity uses zero cross moments only and permits signed coefficients. -/
theorem orthogonal (w : ι → K) (D : ι → Ω → K)
    (cross : ∀ i j, i ≠ j → (∑ t, D i t * D j t) = 0) :
    (∑ t, (∑ i, w i * D i t)^2) = ∑ i, w i ^ 2 * ∑ t, D i t ^ 2 := by
  classical
  have split (t) : (∑ i, w i * D i t)^2 =
      ∑ i, ∑ j, w i * w j * (D i t * D j t) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [sq]
  · intro j _ ne
    rw [cross i j ne.symm,mul_zero]

/-- A finite uniform product law and centered differences imply that
mean squared costs combine with squared coefficient weights. -/
theorem independent [CharZero K] [Nonempty Ω] (w : ι → K) (D : ι → Ω → K)
    (centered : ∀ i, (∑ t, D i t) = 0)
    (indep : ∀ i j, i ≠ j → ∀ f g : K → K,
      (Fintype.card Ω : K) * (∑ t, f (D i t) * g (D j t)) =
        (∑ t, f (D i t)) * ∑ t, g (D j t)) :
    (∑ t, (∑ i, w i * D i t)^2) / Fintype.card Ω =
      ∑ i, w i ^ 2 * ((∑ t, D i t ^ 2) / Fintype.card Ω) := by
  have cross (i j) (ne : i ≠ j) : (∑ t, D i t * D j t) = 0 := by
    have e := indep i j ne id id
    simp only [id_eq,centered,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [orthogonal w D cross,div_eq_mul_inv,Finset.sum_mul]
  simp only [div_eq_mul_inv,mul_assoc]

#print axioms orthogonal
#print axioms independent
end
end Graviterra.PolarMean
