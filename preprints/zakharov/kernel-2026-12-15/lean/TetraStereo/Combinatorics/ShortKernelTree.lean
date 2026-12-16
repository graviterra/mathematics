import TetraStereo.Combinatorics.ShortLastCases

/-! # Fitting a test tree inside an integer kernel

Only the solvability of restricted row extension problems needs to be
transferred, with a new right-hand side at each node. The kernel itself
is common to all nodes.
-/
namespace Zakharov.Last
open Short Finset
open scoped Classical

variable {K : Type} [Field K] {I J H : Type} {d k : ℕ}

def Extends (K : Type) [Field K] [Fintype J] (A : Matrix I J ℤ)
    (f : H → J) (r : H → ℤ) : Prop :=
  ∃ x : J → K, (∀ i, ∑ j, (A i j : K) * x j = 0) ∧ ∀ h, x (f h) = r h

def Equations [Fintype I] [Fintype J] (X : J → Fin d → K) (A : Matrix I J ℤ) : Prop :=
  (∀ i j, (A i j).natAbs ≤ 2^2685) ∧ (∀ i, ∑ j, A i j = 0) ∧
  (∀ i l, ∑ j, (A i j : K) * X j l = 0) ∧
  Fintype.card J ≤ (A.map (Int.castRingHom K)).rank + (d+1)

theorem Equations.extend [Fintype I] [Fintype J] {A : Matrix I J ℤ}
    {X : J → Fin d → K} (h : Equations X A)
    (f : H → J) (r : H → ℤ) (hr : affine (X ∘ f) r) : Extends K A f r := by
  obtain ⟨c,u,e⟩ := hr
  refine ⟨fun j => c + ∑ l, u l * X j l,?_,fun i => (e i).symm⟩
  intro i
  have zero : ∑ j, (A i j : K) = 0 := by
    simpa only [Int.cast_sum,Int.cast_zero] using congrArg (Int.cast (R:=K)) (h.2.1 i)
  simp only [mul_add,mul_sum,sum_add_distrib,← sum_mul,zero,zero_mul,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  simp only [mul_left_comm (A i _ : K) (u l),← mul_sum,h.2.2.1 i l,mul_zero]

def RowsTransfer (X : J → Fin d → K) {L : Type} [Field L] (Y : J → Fin d → L) :=
  ∀ (H : Type) [Fintype H] (f : H → J) (r : H → ℤ), (∀ i, (r i).natAbs ≤ 2^2685) →
    affine (X ∘ f) r → affine (Y ∘ f) r

theorem RowsTransfer.fit {L : Type} [Field L] {X : J → Fin d → K} {Y : J → Fin d → L}
    (h : RowsTransfer X Y) [Fintype H] (T : Tree 126 k H) (hk : k ≤ 5) (f : H → J)
    (hx : T.fits (X ∘ f)) : T.fits (Y ∘ f) := by
  induction T with
  | @node k t H _ A ht ha _ below ih =>
    rw [Tree.fits] at hx ⊢
    refine ⟨fun j => h H f _ ?_ (hx.1 j),fun S => ih S (by omega) (f ∘ Subtype.val) (hx.2 S)⟩
    intro i
    cases j using Fin.cases with
    | zero =>
      change (A 0 i).natAbs ≤ _
      rw [ha.one]
      decide +kernel
    | succ j =>
      have hb : cap 126 4 < 2^2685 := by decide +kernel
      exact (ha.small j i).trans ((box_mono le_rfl
        (cost_mono (by decide : 0 < 126) (show j.val ≤ 4 by omega))).trans hb.le)

noncomputable def pinned (A : Matrix I J ℤ) (f : H → J) : Matrix (I ⊕ H) J ℤ :=
  Matrix.of fun i j => Sum.elim (fun i => A i j) (fun h => if f h = j then 1 else 0) i

theorem pinned_iff [Fintype J] (K : Type) [Field K] (A : Matrix I J ℤ)
    (f : H → J) (r : H → ℤ) :
    Extends K A f r ↔ ∃ x : J → K, ∀ i, ∑ j, (pinned A f i j : K) * x j =
      (Sum.elim (fun _ : I => (0 : ℤ)) r i : ℤ) := by
  apply exists_congr
  intro x
  constructor
  · rintro ⟨he,hf⟩ (i|i)
    · simpa [pinned] using he i
    · simpa [pinned,ite_mul] using hf i
  · intro e
    exact ⟨fun i => by simpa [pinned] using e (.inl i),
      fun i => by simpa [pinned,ite_mul] using e (.inr i)⟩

assert_kernel_only RowsTransfer.fit
assert_kernel_only Equations.extend
assert_kernel_only pinned_iff
end Zakharov.Last
