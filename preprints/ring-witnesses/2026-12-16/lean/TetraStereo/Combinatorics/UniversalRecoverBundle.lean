import TetraStereo.Combinatorics.UniversalRecoverPrimitive
import TetraStereo.Combinatorics.UniversalRecoverSparseRigidity
import TetraStereo.Combinatorics.UniversalRecoverSchedules

/-! # Shared factors become a larger alphabet for the period comparison -/
namespace TetraStereo.Combinatorics.Universal.Recover


namespace Bundle
open Finset Reading

variable {g p q n : ℕ} {x y : ℕ → Bool}

/-- Consecutive packets, each containing one bit of every phase modulo g. -/
def packet (g p : ℕ) (x : ℕ → Bool) (i : Fin p) (k : Fin g) := x (g*i.val + k.val)

theorem read [NeZero p] (h : Word (g*p) x) (i : ℕ) (k : Fin g) :
    packet g p x (pos p i) k = x (g*i+k.val) := by
  change x (g*(i%p)+k.val) = _
  have id : g*i + k.val = g*(i%p)+k.val + (g*p)*(i/p) := by
    calc
      _ = g*(p*(i/p)+i%p)+k.val := by rw [Nat.div_add_mod]
      _ = _ := by rw [Nat.mul_add,← Nat.mul_assoc]; omega
  rw [id,h.shift (dvd_mul_right (g*p) (i/p))]

theorem varies [NeZero p] (hg : 0 < g) (hp : 2 ≤ p) (h : Primitive (g*p) x) :
    ∃ i j, packet g p x i ≠ packet g p x j := by
  by_contra! same
  have dv : g*p ∣ g := by
    apply h.2
    intro i
    let k : Fin g := ⟨i%g,Nat.mod_lt i hg⟩
    have eq := congrFun (same (pos p (i/g+1)) (pos p (i/g))) k
    rw [read h.1,read h.1] at eq
    have r : g*(i/g) + k.val = i := Nat.div_add_mod _ _
    have l : g*(i/g+1) + k.val = i + g := by rw [Nat.mul_add,Nat.mul_one]; omega
    rwa [l,r] at eq
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hg dv)) (by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) hg)

theorem packet_bound [NeZero p] [NeZero q] (hg : 0 < g) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (cop : p.Coprime q) (hx : Primitive (g*p) x) (hy : Primitive (g*q) y) :
    p+q-2 ≤ mismatch (g*(p*q)) x y := by
  let f (i : ℕ) := (pos p (i/g), pos q (i/g))
  have base := Sparse.grid_distance (varies hg hp hx) (varies hg hq hy)
  let S := (range (g*(p*q))).filter fun i => x i ≠ y i
  refine base.trans (le_trans (card_le_card (t := S.image f) ?_) card_image_le)
  rintro ⟨i,j⟩ a
  have ne := (mem_filter.mp a).2
  obtain ⟨k,dis⟩ := Function.ne_iff.mp ne
  let c := Nat.chineseRemainder cop i.val j.val
  have z : c.val < p*q := Nat.chineseRemainder_lt_mul cop _ _ (NeZero.ne _) (NeZero.ne _)
  have left : pos p c.val = i := Fin.ext (Eq.trans c.property.1 (Nat.mod_eq_of_lt i.isLt))
  have right : pos q c.val = j := Fin.ext (Eq.trans c.property.2 (Nat.mod_eq_of_lt j.isLt))
  have e : g*c.val+k.val < g*(p*q) := by
    have b := Nat.mul_le_mul_left g z
    rw [Nat.mul_succ] at b
    omega
  refine mem_image.mpr ⟨g*c.val+k.val,mem_filter.mpr ⟨mem_range.mpr e,?_⟩,?_⟩
  · rw [← read hx.1 c.val k,← read hy.1 c.val k,left,right]
    exact dis
  · simp only [f,Nat.mul_add_div hg,Nat.div_eq_of_lt k.isLt,add_zero,left,right]

assert_kernel_only read
assert_kernel_only varies
assert_kernel_only packet_bound
end Bundle
end TetraStereo.Combinatorics.Universal.Recover
