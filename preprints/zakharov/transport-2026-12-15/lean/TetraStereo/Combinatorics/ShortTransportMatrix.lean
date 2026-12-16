import TetraStereo.Combinatorics.ShortTransportPair

/-!
# Transport of small affine tests in dimension five

Each determinant of a homogeneous or augmented point matrix uses at most
seven factors per term, one sign operation and at most 7! summands.
Soundness through depth 6000 therefore preserves the vanishing of every
minor needed for these tests, including on deficient point sets.
-/
namespace Zakharov.Transport
open Finset ShortDet

variable {K L : Type} [Field K] [Field L] (R : Chain K L)

private theorem product_rel {I : Type} (S : Finset I) {a : I → K} {b : I → L}
    (h : ∀ i, R.rel 0 (a i) (b i)) :
    R.rel S.card (∏ i ∈ S, a i) (∏ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using R.one 0
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    exact R.mul (R.mono (Nat.zero_le _) (h i)) ih

private theorem determinant_iff {m : ℕ} (hm : m ≤ 7) (A : Matrix (Fin m) (Fin m) K)
    (B : Matrix (Fin m) (Fin m) L) (h : ∀ i j, R.rel 0 (A i j) (B i j))
    (ok : R.Sound 6000) : A.det ≠ 0 ↔ B.det ≠ 0 := by
  have bound : 8 + (univ : Finset (Equiv.Perm (Fin m))).card ≤ 6000 := by
    rw [card_univ,Fintype.card_perm,Fintype.card_fin]
    exact (Nat.add_le_add_left (Nat.factorial_le hm) 8).trans (by decide)
  rw [Matrix.det_apply,Matrix.det_apply]
  apply not_congr
  apply ok.down bound
  apply R.sum
  intro σ _
  have p : R.rel 7 (∏ i, A (σ i) i) (∏ i, B (σ i) i) :=
    R.mono (by simpa using hm : (univ : Finset (Fin m)).card ≤ 7)
      (product_rel R univ fun i => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using R.mono (by decide : 7 ≤ 8) p
  · simpa [hs,Units.smul_def] using R.sub (R.zero 7) p

private theorem minor_transport {I J : Type} {m : ℕ} (hm : m ≤ 7)
    {A : Matrix I J K} {B : Matrix I J L} (h : ∀ i j, R.rel 0 (A i j) (B i j))
    (ok : R.Sound 6000) : hasMinor A m ↔ hasMinor B m := by
  refine exists_congr fun f => and_congr_right fun _ => exists_congr fun g =>
    and_congr_right fun _ => ?_
  exact determinant_iff R hm _ _ (fun i j => h (f i) (g j)) ok

theorem affine_iff {I : Type} [Fintype I] (X : I → Fin 5 → K) (Y : I → Fin 5 → L)
    (h : ∀ i j, R.rel 0 (X i j) (Y i j)) (r : I → ℤ)
    (hr : ∀ i, R.rel 0 (r i : K) (r i : L)) (ok : R.Sound 6000) :
    Short.affine X r ↔ Short.affine Y r := by
  have hb : ∀ i j, R.rel 0 (base X i j) (base Y i j) := by
    rintro i (_|j)
    · exact R.one 0
    · exact h i j
  have ha : ∀ i j, R.rel 0 (aug X r i j) (aug Y r i j) := by
    rintro i (_|j)
    · exact hr i
    · exact hb i j
  rw [affine_iff_minor,affine_iff_minor]
  exact exists_congr fun m => and_congr_right fun hm =>
    and_congr (minor_transport R (by omega) hb ok)
      (not_congr (minor_transport R (by omega) ha ok))

theorem rows {J : Type} (X : J → Fin 5 → K) (Y : J → Fin 5 → L)
    (h : ∀ i j, R.rel 0 (X i j) (Y i j))
    (hr : ∀ r : ℤ, r.natAbs ≤ 2^2685 → R.rel 0 (r : K) (r : L))
    (ok : R.Sound 6000) : Last.RowsTransfer X Y := by
  intro H _ f r bound
  exact (affine_iff R (X ∘ f) (Y ∘ f) (fun i => h (f i)) r
    (fun i => hr (r i) (bound i)) ok).mp

assert_kernel_only affine_iff
assert_kernel_only rows
end Zakharov.Transport
