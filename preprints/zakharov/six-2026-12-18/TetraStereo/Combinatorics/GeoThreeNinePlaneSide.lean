import TetraStereo.Combinatorics.GeoTenWitnessCheck
import TetraStereo.Combinatorics.GeoThreeCap

/-!
# The paired sum on a side of a lifted double triangle

If the endpoints and the two middle sites do not have the same sum,
either a middle label is redundant or the endpoint sum minus a middle
label is the positive average of a mixed list on that side.
-/
namespace Zakharov.Family.NinePlane
open Finset
variable {n : ℕ} {X : Configuration (Fin n) 3} {i j a b : Fin n} {t u : ℤ}

private theorem block (h : UnitConfig X) (ne : i ≠ j) (a b : Fin n)
    {m r s : ℤ} (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (k : ℤ)
    (he : ∀ l, m*X i l + m*X j l + r*X a l + s*X b l =
      (2*m+r+s) * (k*X i l + k*X j l + (1-2*k)*X a l)) : False := by
  refine Ten.weighted h ![i,j,a,b] ne ![m.toNat,m.toNat,r.toNat,s.toNat] ?_
    ![k,k,1-2*k,0] ?_ ?_
  · intro l
    fin_cases l <;> simp <;> omega
  · simp [Fin.sum_univ_succ]
    ring
  · intro l
    simp [Fin.sum_univ_succ,Int.toNat_of_nonneg hm.le,
      Int.toNat_of_nonneg hr.le,Int.toNat_of_nonneg hs.le]
    linear_combination he l

private theorem bound (h : UnitConfig X) (ne : i ≠ j) (hu : 0 < u)
    (he : ∀ l, u * (X i l + X j l - 2*X a l) = t * (X b l-X a l)) : u ≤ t := by
  by_contra! lt
  rcases lt_trichotomy t 0 with neg|zero|pos
  · apply block h ne a b hu (show 0 < (1:ℤ) by decide) (neg_pos.mpr neg) 0
    intro l
    linear_combination he l
  · subst t
    apply block h ne a a hu one_pos one_pos 0
    intro l
    linear_combination he l
  · apply block h ne a b one_pos (show 0 < 2*(u-t)-1 by omega) (show 0 < 2*t by omega) 1
    intro l
    linear_combination -2 * he l

theorem sum_pair (h : UnitConfig X) (ne : i ≠ j) (hu : u ≠ 0)
    (he : ∀ l, u * (X i l + X j l - 2*X a l) = t * (X b l-X a l)) :
    ∀ l, X i l + X j l = X a l + X b l := by
  have lower {s v : ℤ} (hs : 0 < s)
      (e : ∀ l, s * (X i l + X j l - 2*X a l) = v * (X b l-X a l)) : s = v := by
    have l := bound h ne hs e
    have g := bound h ne hs (a:=b) (b:=a) (t:=2*s-v)
      (fun j => by linear_combination e j)
    omega
  have eq : u = t := by
    rcases lt_or_gt_of_ne hu with hn|hp
    · exact neg_injective (lower (v:= -t) (neg_pos.mpr hn)
        (fun l => by linear_combination -he l))
    · exact lower hp he
  subst t
  intro l
  have := mul_left_cancel₀ hu (he l)
  omega

theorem side_height {p : Fin 2 → Row (Fin n)} {z : Row (Fin n)}
    (h : UnitConfig (extend p z)) (ne : i ≠ j) (ab : a ≠ b)
    (pair : ∀ l, p l a = p l b) (mid : ∀ l, p l i + p l j = 2*p l a) :
    ∀ l, extend p z i l + extend p z j l = extend p z a l + extend p z b l := by
  have hu : z b - z a ≠ 0 := by
    intro eq
    have hz : ∀ l, extend p z a l = extend p z b l := by
      intro l
      refine Fin.cases (sub_eq_zero.mp eq).symm ?_ l
      intro k
      simpa [extend] using pair k
    apply block h ab a b one_pos one_pos one_pos 0
    intro l
    rw [hz l]
    ring
  apply sum_pair h ne hu (t:=z i+z j-2*z a)
  intro l
  refine Fin.cases ?_ ?_ l
  · simp [extend,mul_comm]
  intro k
  simp only [extend,Fin.cons_succ,mid,← pair,sub_self,mul_zero]

assert_kernel_only sum_pair
assert_kernel_only side_height
end Zakharov.Family.NinePlane
