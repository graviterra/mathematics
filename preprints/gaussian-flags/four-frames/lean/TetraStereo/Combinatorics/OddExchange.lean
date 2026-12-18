import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation by private exchanges. All sums use counting measure.
    A finite exchangeable law with rational masses can be displayed with repeated atoms. -/
namespace Graviterra.OddExchange
noncomputable section
variable {ι : Type*} [Fintype ι]

def normSq (f : ι → ℝ) := ∑ i, (f i)^2
def dot (f g : ι → ℝ) := ∑ i, f i * g i
def distSq (f g : ι → ℝ) := ∑ i, (f i - g i)^2
def oddPart (f : ι → ℝ) (s : Equiv.Perm ι) := fun i => f i - f (s i)
def cost (f : ι → ℝ) (a : Equiv.Perm ι) := ∑ i, (f i - f (a i))^2

theorem expand (f g : ι → ℝ) : distSq f g = normSq f + normSq g - 2*dot f g := by
  unfold distSq normSq dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem opposite (f : ι → ℝ) (s : Equiv.Perm ι) :
    normSq (oddPart f s) = 2*(normSq f - dot f (f ∘ s)) := by
  have eq : normSq (f ∘ s) = normSq f := Equiv.sum_comp s (fun i => (f i)^2)
  change distSq f (f ∘ s) = _
  rw [expand, eq]
  ring

theorem cross (f g : ι → ℝ) (s : Equiv.Perm ι)
    (h : dot f (g ∘ s) = 0) (k : dot (f ∘ s) g = 0) :
    dot (oddPart f s) (oddPart g s) = 2*dot f g := by
  have eq : dot (f ∘ s) (g ∘ s) = dot f g :=
    Equiv.sum_comp s (fun i => f i * g i)
  have id : dot (oddPart f s) (oddPart g s) = dot f g + dot (f ∘ s) (g ∘ s)
      - dot f (g ∘ s) - dot (f ∘ s) g := by
    unfold dot
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [oddPart,Function.comp_apply]
    ring
  linarith

/-- The two sources of loss are orthogonal. No independence of the
individual coordinates or positivity of the scores is needed. -/
theorem privateCost (f g : ι → ℝ) (a b : Equiv.Perm ι)
    (ha : ∀ i, g (a i) = g i) (hb : ∀ i, f (b i) = f i)
    (ab : ∀ i, b (a i) = a (b i)) :
    cost f a + cost g b ≤ 4*distSq f g := by
  let u (i : ι) := f i - f (a i)
  let v (i : ι) := g i - g (b i)
  let r (i : ι) := f i - g i
  have huv : ∑ i, u i * v i = 0 := by
    -- The two permutations commute on g.
    have t : ∀ i, v (a i) = v i := by
      intro i
      dsimp [v]
      rw [ha]
      rw [ab,ha]
    have e := Equiv.sum_comp a (fun i => f i * v i)
    simp only [t] at e
    simp only [u,sub_mul,Finset.sum_sub_distrib,e,sub_self]
  have h (i : ι) : (u i)^2 + (v i)^2 ≤ 4*(r i)^2 + 2*((r (a i))^2 - (r i)^2) +
      2*((r (b i))^2 - (r i)^2) - 2*u i*v i := by
    have e : r (a i) = r i - u i := by simp only [r,u,ha]; ring
    have d : r (b i) = r i + v i := by simp only [r,v,hb]; ring
    rw [e,d]
    linarith [sq_nonneg (2*r i - u i + v i)]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib,huv,Equiv.sum_comp a (fun i => (r i)^2),
    Equiv.sum_comp b (fun i => (r i)^2)] at H
  change (∑ i, (u i)^2) + ∑ i, (v i)^2 ≤ 4*∑ i, (r i)^2
  linarith

theorem twoCharges (f g : ι → ℝ) (s a b : Equiv.Perm ι)
    (h : dot f (g ∘ s) = 0) (k : dot (f ∘ s) g = 0)
    (ha : ∀ i, oddPart g s (a i) = oddPart g s i)
    (hb : ∀ i, oddPart f s (b i) = oddPart f s i)
    (ab : ∀ i, b (a i) = a (b i)) :
    cost (oddPart f s) a + cost (oddPart g s) b +
      8*(dot f (f ∘ s) + dot g (g ∘ s)) ≤ 8*distSq f g := by
  have H := privateCost (oddPart f s) (oddPart g s) a b ha hb ab
  rw [expand,opposite,opposite,cross f g s h k] at H
  rw [expand]
  linarith

theorem subadd (f : ι → ℝ) (a b : Equiv.Perm ι)
    (comm : ∀ i, b (a i) = a (b i)) (hb : ∀ i, b (b i) = i) :
    cost f (a * b) ≤ cost f a + cost f b := by
  let d (i : ι) := (f i - f (a i))^2
  let e (i : ι) := (f i - f (a (b i)))^2
  let c (i : ι) := (f i - f (b i))^2
  have h (i : ι) : e i + e (b i) ≤ d i + d (b i) + (c i + c (a i)) := by
    dsimp [d,e,c]
    rw [hb,comm]
    linarith [sq_nonneg (f i - f (a i) - f (b i) + f (a (b i)))]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp b d,Equiv.sum_comp b e,Equiv.sum_comp a c] at H
  change (∑ i, e i) ≤ (∑ i, d i) + ∑ i, c i
  linarith

theorem four (f : ι → ℝ) (s a b c d : Equiv.Perm ι)
    (hs : ∀ i, s (s i) = i) (hs' : a*b*c*d = s)
    (hb : ∀ i, b (b i) = i) (hc : ∀ i, c (c i) = i) (hd : ∀ i, d (d i) = i)
    (cb : ∀ i, b (a i) = a (b i)) (cc : ∀ i, c ((a*b) i) = (a*b) (c i))
    (cd : ∀ i, d ((a*b*c) i) = (a*b*c) (d i)) :
    let u := oddPart f s
    8*(normSq f - dot f (f ∘ s)) ≤ cost u a + cost u b + cost u c + cost u d := by
  let u := oddPart f s
  have ht : cost u (a*b*c*d) = 4*normSq u := by
    rw [hs']
    unfold cost normSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [u,oddPart,hs]
    ring
  dsimp only
  linarith [opposite f s,subadd u a b cb hb,subadd u (a*b) c cc hc,subadd u (a*b*c) d cd hd]

/-- Incidences are listed in rows of four. Reversal is permitted to
move entries between rows. The budget is the full swap on the left
and the edge bound is the two-sided private cost inequality. -/
theorem average {α : Type*} [Fintype α]
    (rev : Equiv.Perm (α × Fin 4)) (loss κ : α × Fin 4 → ℝ) (D : ℝ)
    (edge : ∀ i, loss i + loss (rev i) + (κ i + κ (rev i)) ≤ D)
    (row : ∀ a, 1 - (∑ j : Fin 4, κ (a,j))/4 ≤ ∑ j : Fin 4, loss (a,j)) :
    (Fintype.card α : ℝ)*2 + 3/2*(∑ i, κ i) ≤ 4*(Fintype.card α : ℝ)*D := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge i)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp rev loss,Equiv.sum_comp rev κ,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at H
  have P := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [div_eq_mul_inv] at P
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Fintype.sum_prod_type κ,
    ← Fintype.sum_prod_type loss] at P
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at P
  linarith

theorem sharp {α : Type*} [Fintype α] [Nonempty α]
    (rev : Equiv.Perm (α × Fin 4)) (loss : α × Fin 4 → ℝ) (D : ℝ)
    (edge : ∀ i, loss i + loss (rev i) ≤ D)
    (row : ∀ a, 1 ≤ ∑ j : Fin 4, loss (a,j)) :
    1/2 ≤ D := by
  have h := average rev loss (fun _ => 0) D (by simpa using edge) (by simpa using row)
  simp only [Finset.sum_const_zero, mul_zero,add_zero] at h
  have hn : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ hn
  linarith

theorem unrelated {α : Type*} [Fintype α] [Nonempty α]
    (rev : Equiv.Perm (α × Fin 4)) (loss κ : α × Fin 4 → ℝ) (D : ℝ)
    (edge : ∀ i, loss i + loss (rev i) + (κ i + κ (rev i)) ≤ D)
    (row : ∀ a, 1 - (∑ j : Fin 4, κ (a,j))/4 ≤ ∑ j : Fin 4, loss (a,j))
    (crossBound : ∀ i, -D ≤ κ i + κ (rev i)) :
    2/7 ≤ D := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => crossBound i)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp rev κ,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at H
  have hn : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ hn
  linarith [average rev loss κ D edge row]

#print axioms sharp
#print axioms unrelated
#print axioms twoCharges
#print axioms four
end
end Graviterra.OddExchange
