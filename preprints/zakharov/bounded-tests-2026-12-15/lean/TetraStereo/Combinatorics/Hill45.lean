import TetraStereo.ZakharovEdel

/-!
# The 45-cap prevents stabilization at p = 3 if L(5) = 42

The 45-cap in AG(5,3) is classical (Edel, Ferret, Landjev and Storme,
2002). A ternary encoding allows the kernel to check 45 squared pairs.
For each distinct pair, the unique completion to a zero sum is absent.
-/

namespace Zakharov.Hill
open EmptySimplexPacking

private def code (i : Fin 45) : ℕ :=
  ([0, 8, 11, 15, 18, 26, 27, 35, 37, 41, 45, 50, 60, 66, 80, 81, 88, 90, 95, 100, 102, 110, 120, 129, 137, 142, 147, 152, 153, 157, 170, 178, 185, 189, 196, 200, 201, 212, 214, 218, 219, 229, 233, 237, 242] : List ℕ).getD i.val 0

private def digit (i : Fin 45) (k : Fin 5) : ℕ := code i / 3^k.val % 3

private def encode (v : Fin 5 → ℕ) : ℕ :=
  v 0 + 3 * (v 1 + 3 * (v 2 + 3 * (v 3 + 3 * v 4)))

private def marked (a : ℕ) : Prop :=
  (7302911649860278558512500316541911710282823318733960750745267444834928897 : ℕ) / 2^a % 2 = 1

private instance instMarked (a : ℕ) : Decidable (marked a) := by
  unfold marked
  infer_instance

private def third (i j : Fin 45) (k : Fin 5) : ℕ :=
  (6 - (digit i k + digit j k)) % 3

private theorem included : ∀ i, marked (encode (digit i)) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem cap : ∀ i j, marked (encode (third i j)) → i = j := by
  decide +kernel

def point (i : Fin 45) (k : Fin 5) : ZMod 3 := digit i k

private theorem completion (i j l : Fin 45)
    (h : point i + point j + point l = 0) : i = j := by
  have he : third i j = digit l := by
    funext k
    have hk : ((digit i k + digit j k + digit l k : ℕ) : ZMod 3) = 0 := by
      simpa only [Nat.cast_add, Pi.add_apply, Pi.zero_apply, point] using congrFun h k
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hk
    have bound (a : Fin 45) : digit a k < 3 := Nat.mod_lt _ (by decide)
    have := bound i
    have := bound j
    have := bound l
    unfold third
    omega
  apply cap i j
  rw [he]
  exact included l

theorem hollow : Hollow 3 point := by
  intro f h i j
  rw [Fin.sum_univ_three] at h
  have a := completion _ _ _ h
  have b := completion (f 0) (f 2) (f 1) (by rw [add_right_comm]; exact h)
  have same (k : Fin 3) : f k = f 0 := by
    have splitk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases splitk with rfl|rfl|rfl
    · rfl
    · exact a.symm
    · exact b.symm
  exact (same i).trans (same j).symm

theorem lower : 45 ≤ weak 3 5 :=
  le_csSup (wBounded (show Nat.Prime 3 by decide) 5)
    (show 45 ∈ wSizes 3 5 from ⟨point,hollow⟩)

theorem threshold {M : ℕ} (h : ∀ p ≥ M, p.Prime → weak p 5 = L 5)
    (small : L 5 < 45) : 4 ≤ M := by
  by_contra! no
  have eq := h 3 (by omega) (by decide)
  have := lower
  omega

assert_kernel_only hollow
assert_kernel_only lower
assert_kernel_only threshold
#print axioms Zakharov.Hill.threshold

end Zakharov.Hill
