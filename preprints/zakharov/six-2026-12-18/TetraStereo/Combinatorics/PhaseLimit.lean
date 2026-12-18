import TetraStereo.Combinatorics.PhaseSpan
import TetraStereo.Combinatorics.Facets
import TetraStereo.ZakharovEdel
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A limiting row system and the remaining dimension-five implications

Every recurring family yields an integer row system with a simultaneous
finite approximation property and the character obstruction on all patches.
The final theorem isolates the remaining geometric classification and the
passage from large faces to the prepared graph family.
-/

namespace Zakharov
open scoped Classical
open Filter Phase EmptySimplexPacking

variable {d n : ℕ}

structure Family (d n : ℕ) where
  p : ℕ → ℕ
  prime : ∀ j, (p j).Prime
  grows : ∀ j, j ≤ p j
  X : ∀ j, Fin n → Fin d → ZMod (p j)
  hollow : ∀ j, Hollow (p j) (X j)

theorem family_iff : Nonempty (Family d n) ↔ Recurs d n := by
  constructor
  · rintro ⟨f⟩ j
    exact ⟨_,f.grows j,f.prime j,_,f.hollow j⟩
  · intro h
    unfold Recurs at h
    choose p hp pr hs using h
    change ∀ j, ∃ X : Fin n → Fin d → ZMod (p j), Hollow (p j) X at hs
    choose X hx using hs
    exact ⟨⟨p,pr,hp,X,hx⟩⟩

namespace Family

noncomputable def u := Ultrafilter.of (atTop : Filter ℕ)

def data (f : Family d n) : BoundedRows (Fin n) := rows u f.X

def test (f : Family d n) (I : Support (Fin n)) (r : Row (Fin n)) (j : ℕ) :=
  NullRow (fun i : Subtype I => f.X j i.val) (fun i => r i.val)

theorem agrees (f : Family d n) (I : Support (Fin n)) (r : Row (Fin n)) :
    ∀ᶠ j in (u : Filter ℕ), (f.data I r ↔ f.test I r j) := by
  by_cases h : f.data I r
  · exact (show ∀ᶠ j in (u : Filter ℕ), f.test I r j from h).mono
      fun _ hj => iff_of_true h hj
  · have hn : ¬ ∀ᶠ j in (u : Filter ℕ), f.test I r j := h
    exact (Ultrafilter.eventually_not.mpr hn).mono fun _ hj => iff_of_false h hj

theorem approximate (f : Family d n) (S : Finset (Support (Fin n) × Row (Fin n))) (M : ℕ) :
    ∃ j, M ≤ f.p j ∧ ∀ s ∈ S, (f.data s.1 s.2 ↔ f.test s.1 s.2 j) := by
  have hs : ∀ᶠ j in (u : Filter ℕ), ∀ s ∈ S, (f.data s.1 s.2 ↔ f.test s.1 s.2 j) :=
    (eventually_all_finset S).mpr fun s _ => f.agrees s.1 s.2
  have ht : ∀ᶠ j in (u : Filter ℕ), M ≤ j :=
    (eventually_ge_atTop M).filter_mono (Ultrafilter.of_le _)
  obtain ⟨j,hj,h⟩ := (ht.and hs).exists
  exact ⟨j,hj.trans (f.grows j),h⟩

/-- On every patch, the annihilator description agrees with eventual
membership in the ordinary affine row space of the finite configurations. -/
theorem affine (f : Family d n) (I : Support (Fin n)) (r : Row (Fin n)) :
    f.data I r ↔ ∀ᶠ j in (u : Filter ℕ), ∃ c : ZMod (f.p j), ∃ v : Fin d → ZMod (f.p j),
      ∀ i, I i → (r i : ZMod (f.p j)) = c + ∑ k, v k * f.X j i k := by
  change (∀ᶠ j in (u : Filter ℕ), f.test I r j) ↔ _
  apply eventually_congr
  refine Eventually.of_forall fun j => ?_
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  rw [test, nullRow_iff_affine]
  constructor
  · rintro ⟨c,v,h⟩
    exact ⟨c,v,fun i hi => h ⟨i,hi⟩⟩
  · rintro ⟨c,v,h⟩
    exact ⟨c,v,fun i => h i.val i.property⟩

theorem restrict {f : Family d n} {I J : Support (Fin n)} {r : Row (Fin n)}
    (hr : f.data I r) (h : ∀ i, J i → I i) : f.data J r := by
  rw [affine] at hr ⊢
  apply hr.mono
  rintro _ ⟨c,v,a⟩
  exact ⟨c,v,fun i hi => a i (h i hi)⟩

theorem linear {f : Family d n} {I : Support (Fin n)} {r s : Row (Fin n)}
    (hr : f.data I r) (hs : f.data I s) (a b : ℤ) :
    f.data I (fun i => a*r i + b*s i) := by
  rw [affine] at hr hs ⊢
  apply (hr.and hs).mono
  rintro j ⟨⟨c,v,h⟩,⟨e,w,g⟩⟩
  refine ⟨a*c+b*e, fun i => a*v i+b*w i,?_⟩
  intro i hi
  simp only [Int.cast_add,Int.cast_mul,h i hi,g i hi,mul_add,add_mul,
    Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  ring

theorem saturated {f : Family d n} {I : Support (Fin n)} {r : Row (Fin n)} {k : ℤ}
    (hk : k ≠ 0) (h : f.data I (fun i => k*r i)) : f.data I r := by
  have ht : ∀ᶠ j in (u : Filter ℕ), k.natAbs < j :=
    (eventually_gt_atTop k.natAbs).filter_mono (Ultrafilter.of_le _)
  change ∀ᶠ j in (u : Filter ℕ), f.test I (fun i => k*r i) j at h
  refine (ht.and h).mono fun j hj g => ?_
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  have nz : (k : ZMod (f.p j)) ≠ 0 := by
    intro he
    have bad := Int.natAbs_le_of_dvd_ne_zero
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he) hk
    rw [Int.natAbs_natCast] at bad
    exact not_lt_of_ge bad (lt_of_lt_of_le hj.1 (f.grows j))
  have hh := hj.2 g
  simp only [Int.cast_mul,mul_assoc,← Finset.mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left nz

theorem obstruction (f : Family d n) : HaarObstruction f.data :=
  Phase.obstruction u f.X (fun j => (f.prime j).ne_zero) f.hollow

/-- Any simultaneous lift covering the required supports suffices. -/
theorem covered (f : Family d n) {Y : Configuration (Fin n) d}
    (h : Covers Y f.data (fun _ => True)) : n ≤ L d :=
  le_csSup (lBounded d) (show n ∈ lSizes d from ⟨Y,glue f.obstruction h⟩)

end Family

/-- Every counterexample must defeat every simultaneous lift of this row system. -/
theorem failure (h : ¬ Stabilizes d) :
    ∃ f : Family d (L d+1), HaarObstruction f.data ∧
      ∀ Y : Configuration (Fin (L d+1)) d, ¬ Covers Y f.data (fun _ => True) := by
  have hrec := not_not.mp (mt (stabilizes_iff d).mpr h)
  obtain ⟨f⟩ := family_iff.mpr hrec
  exact ⟨f,f.obstruction,fun _ hY => Nat.not_succ_le_self _ (f.covered hY)⟩

inductive Chart {n : ℕ} (f : Family 5 n) : Prop
  | width (h : n ≤ 2 * L 4)
  | patched (Y : Configuration (Fin n) 5) (cover : Covers Y f.data (fun _ => True))
  | third {g h : DiagonalCenters} (a : CornerBlock g) (b : CornerBlock h)
      (shared : g.sum = h.sum) (total : n = a.sum + b.sum + g.sum)
  | tetra (t : Tetrahedron n)

def Classify : Prop :=
  ∀ n, n = L 5 + 1 → 43 ≤ n → ∀ f : Family 5 n, Chart f

theorem reduce_geometry (cla : Classify) : Geometry := by
  intro n hn hr lo
  obtain ⟨f⟩ := family_iff.mpr hr
  cases cla n hn lo f with
  | width h => exact .width h
  | patched Y h => exact .patched ⟨Y,f.data,f.obstruction,h⟩
  | third a b s t => exact .third a b s t
  | tetra t => exact .tetra t

theorem five_reduction (cla : Classify) (faces : LargeFaces Prepared.tables) :
    Stabilizes 5 :=
  five_of_geometry (reduce_geometry cla) faces Prepared.all_checked

assert_kernel_only family_iff
assert_kernel_only Family.affine
assert_kernel_only Family.linear
assert_kernel_only Family.restrict
assert_kernel_only Family.saturated
assert_kernel_only Family.approximate
assert_kernel_only Family.obstruction
assert_kernel_only Family.covered
assert_kernel_only failure
assert_kernel_only five_reduction

end Zakharov
