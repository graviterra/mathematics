import TetraStereo.Combinatorics.PhaseLimit

/-!
# Slicing recurring configurations

On a fixed level of a nonconstant bounded row the ambient dimension
can be dropped by one, without changing the hollow condition. The
coordinate eliminated is allowed to vary with the prime.
-/
namespace Zakharov.Family

open Filter Finset EmptySimplexPacking
open scoped Classical
variable {n d p : ℕ}

private theorem delete_coord [Fact p.Prime] {ι : Type}
    (X : ι → Fin (d+1) → ZMod p) (h : Hollow p X)
    (v : Fin (d+1) → ZMod p) (k : Fin (d+1)) (hk : v k ≠ 0)
    (c : ZMod p) (hc : ∀ i, ∑ l, v l * X i l = c) :
    Hollow p (fun i j => X i (k.succAbove j)) := by
  intro a ha
  apply h a
  have ht (l : Fin d) : ∑ i, X (a i) (k.succAbove l) = 0 := by
    simpa only [sum_apply, Pi.zero_apply] using congrFun ha l
  have hz : ∑ l, v l * (∑ i, X (a i) l) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [hc,nsmul_eq_mul]
  rw [Fin.sum_univ_succAbove _ k] at hz
  simp only [ht, mul_zero, sum_const_zero, add_zero] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left hk
  funext l
  simp only [sum_apply,Pi.zero_apply]
  by_cases eq : l = k
  · exact eq.symm ▸ hzero
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
  exact ht j

theorem eventually_ne (f : Family d n) {z : ℤ} (hz : z ≠ 0) :
    ∀ᶠ j in (u : Filter ℕ), (z : ZMod (f.p j)) ≠ 0 := by
  have ht : ∀ᶠ j in (u : Filter ℕ), z.natAbs < j :=
    (eventually_gt_atTop z.natAbs).filter_mono (Ultrafilter.of_le _)
  refine ht.mono fun j hj he => ?_
  have bad := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he) hz
  rw [Int.natAbs_natCast] at bad
  exact not_lt_of_ge bad (lt_of_lt_of_le hj (f.grows j))

def Global (f : Family d n) (b : Row (Fin n)) := f.data (fun _ => True) b

theorem level_recurs (f : Family (d+1) n) {b : Row (Fin n)}
    (hb : f.Global b) {i k : Fin n} (hne : b i ≠ b k)
    (S : Finset (Fin n)) (c : ℤ) (hc : ∀ j ∈ S, b j = c) : Recurs d S.card := by
  intro M
  have hm : ∀ᶠ j in (u : Filter ℕ), M ≤ j :=
    (eventually_ge_atTop M).filter_mono (Ultrafilter.of_le _)
  obtain ⟨j,hM,nz,w,v,aff⟩ :=
    (hm.and ((f.eventually_ne (sub_ne_zero.mpr hne)).and ((f.affine _ _).mp hb))).exists
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  have hv : ∃ l, v l ≠ 0 := by
    by_contra! hv
    apply nz
    simp [Int.cast_sub,aff i trivial,aff k trivial,hv]
  obtain ⟨l,hl⟩ := hv
  let e : Fin S.card ≃ ↥S := (S.equivFin).symm
  let Y (a : Fin S.card) := f.X j (e a).val
  have hy : Hollow (f.p j) Y := by
    intro a ha s t
    exact e.injective (Subtype.ext (f.hollow j (fun z => (e (a z)).val) ha s t))
  refine ⟨f.p j, hM.trans (f.grows j), f.prime j, _,
    delete_coord Y hy v l hl ((c:ZMod (f.p j))-w) ?_⟩
  intro a
  rw [← hc _ (e a).property,aff _ trivial]
  unfold Y
  exact (add_sub_cancel_left _ _).symm

theorem recurs_le (h : Stabilizes d) (r : Recurs d n) : n ≤ L d := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨p,hp,pr,mem⟩ := r M
  rw [← hM p hp pr]
  exact le_csSup (wBounded pr d) mem

theorem two_levels (f : Family (d+1) n) (st : Stabilizes d) {b : Row (Fin n)}
    (hb : f.Global b) {i k : Fin n} (hne : b i ≠ b k)
    (values : ∀ j, b j = b i ∨ b j = b k) : n ≤ 2 * L d := by
  let S := univ.filter fun j => b j = b i
  have a := recurs_le st (f.level_recurs hb hne S (b i) fun j hj => (mem_filter.mp hj).2)
  have c := recurs_le st (f.level_recurs hb hne Sᶜ (b k) fun j hj =>
    (values j).resolve_left fun he => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,he⟩))
  have htotal : S.card + Sᶜ.card = n := by simp
  omega

assert_kernel_only level_recurs
assert_kernel_only two_levels
end Zakharov.Family
