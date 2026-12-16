import TetraStereo.Combinatorics.ShortExactPlaneWindow

/-! # Only a 43-label chart over L(4) = 21 can have a weak side -/
namespace Zakharov.Transport.Trio
open Finset Last Specialize.Triple
variable {m p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type} [Field K]
  [Algebra (ZMod p) K] [Finite K]

def SmallSide (B : Configuration (Fin m) 2) (k : Fin 3) :=
  17 ≤ (side B k).card ∧ (side B k).card ≤ 18 ∧ 8 ≤ (block B k 1).card ∧
  (∀ j, j ≠ k → 20 ≤ (side B j).card) ∧
  ((block B k 1).card ≤ 8 →
    (block B k 0).card = 5 ∧ (block B k 1).card = 8 ∧ (block B k 2).card = 5 ∧
    (side B k).card = 18 ∧ ∀ j, j ≠ k → (side B j).card = 21)

theorem plane_size (hp : 2^1048576 < p) (hq : 2^1048576 < q) (lo : 42 < m)
    (large : 2 * L 4 < m) (hi : m ≤ 126) (gap : weak p 5 < m)
    (jp : JointPlane p q m K) :
    m = 43 ∧ L 4 = 21 ∧
    ∃ (B : Configuration (Fin m) 2) (Z : Fin m → E K) (W : Fin m → E (ZMod q)) (k : Fin 3),
      PlaneCaps B ∧ Readout p (point (reduce p B) Z) ∧
      EmptySimplexPacking.Hollow q (point (reduce q B) W) ∧
      RowsTransfer (point (reduce p B) Z) (point (reduce q B) W) ∧
      ¬ Strong (reduce p B) Z (side B k) ∧ SmallSide B k := by
  obtain ⟨B,Z,W,caps,hz,hw,tr⟩ := jp
  have big : 3 * 2 ^ m < p :=
    (Nat.mul_le_mul_left 3 (Last.power hi)).trans_lt
      ((by decide +kernel : 3 * (2:ℕ)^126 ≤ 2^128).trans_lt
        ((Last.power (by decide : 128 ≤ 1048576)).trans_lt hp))
  obtain ⟨k,no⟩ := weak_side big caps.1 hz gap
  have small := weak_eighteen hp hq hi hz hw tr no
  obtain ⟨_,mid,num,_,_,sum,pair,both⟩ := split_side caps k
  clear hp hq
  refine ⟨by omega,by omega,B,Z,W,k,caps,hz,hw,tr,no,by omega,small,by omega,?_,?_⟩
  · intro j hj
    have := pair j hj
    omega
  · intro hm
    obtain ⟨a,b⟩ := both hm small lo large
    refine ⟨a,by omega,b,by omega,fun j hj => ?_⟩
    have := pair j hj
    have := (split_side caps j).1
    omega

assert_kernel_only plane_size
#print axioms Zakharov.Transport.Trio.plane_size
end Zakharov.Transport.Trio
