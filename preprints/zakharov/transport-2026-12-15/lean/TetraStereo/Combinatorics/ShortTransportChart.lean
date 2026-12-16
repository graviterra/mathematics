import TetraStereo.Combinatorics.ShortTransportPair

/-!
# Three free coordinates at every possible upward discrepancy

The first two nonconstant short rows of a terminal root are independent
modulo constants. Complete them by three field coordinates while retaining
every original coordinate as an affine function of the five new ones.
-/
namespace Zakharov.Transport
open Last Family Short EmptySimplexPacking Finset

variable {p n : ℕ} [Fact p.Prime]

private theorem complete_chart {d e : ℕ} {X : Fin n → Fin (d+e) → ZMod p} (hX : Hollow p X)
    (A : Matrix (Fin (d+1)) (Fin n) ℤ) (one : ∀ i, A 0 i = 1)
    (hi : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row)
    (ha : ∀ i, affine X (A.row i)) :
    ∃ Z : Fin n → Fin e → ZMod p,
      Hollow p (fun i => Fin.append (fun j : Fin d => (A j.succ i : ZMod p)) (Z i)) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨Z,hz⟩ := many_fields (d:=d) (e:=e) X (fun j i => (A j.succ i : ZMod p))
    (fun j => ha j.succ) (fun c u he => by
      have zero := Fintype.linearIndependent_iff.mp hi (Fin.cons c u) (by
        funext i
        simpa [Fin.sum_univ_succ,sum_apply,Matrix.row,one] using he i)
      exact ⟨zero 0,fun l => zero l.succ⟩)
  refine ⟨fun i l => Z l i,?_⟩
  intro a eq s t
  apply hX a _ s t
  have hA (j : Fin d) : ∑ q, (A j.succ (a q) : ZMod p) = 0 := by
    simpa [sum_apply] using congrFun eq (Fin.castAdd e j)
  have hZ (l : Fin e) : ∑ q, Z l (a q) = 0 := by
    simpa [sum_apply] using congrFun eq (Fin.natAdd d l)
  funext l
  obtain ⟨u,c,w,e⟩ := hz (fun i => X i l)
    ⟨0,fun j => if j = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,e,sum_add_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun q j => w j * (A j.succ (a q) : ZMod p))]
  simp [← mul_sum,hA,hZ,nsmul_eq_mul]

theorem chart_rows (hp : 2^1048576 < p) (hn : Link.base < n) (hw : n ≤ weak p 5) :
    ∃ B : Matrix (Fin (2+1)) (Fin n) ℤ, ∃ Z : Fin n → Fin 3 → ZMod p,
      (∀ i, B 0 i = 1) ∧ LinearIndependent (ZMod p) (B.map (Int.castRingHom (ZMod p))).row ∧
      (∀ i j, (coords B i j).natAbs ≤ 2^2685) ∧
      Hollow p (fun i => Fin.append (fun j => (coords B i j : ZMod p)) (Z i)) := by
  obtain ⟨X,hX⟩ := (wSizes_iff (Fact.out : p.Prime)).mpr hw
  have big : 42 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have wide : 2 * L 4 < n := lt_of_le_of_lt (le_max_right _ _) hn
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨t,ht,A,h⟩ := prime_root (d:=4) le_rfl
    (hw.trans (MomentFive.weak_bound_five Fact.out)) hp hX
  have two : 2 ≤ t := by
    by_contra! low
    have le := small_line_prime (d:=4) hp hX h.1 h.2.1 h.2.2 (Nat.le_of_lt_succ low)
    rw [four hp] at le
    exact wide.not_ge le
  have hi := ShortMinors.independent_mod A _ h.1.bound h.1.independent
    ((product 126 t).trans_lt (small_cost_prime hp (by omega)))
  let e := Fin.castLEEmb (Nat.succ_le_succ two)
  let B := A.submatrix e id
  obtain ⟨Z,hz⟩ := complete_chart (d:=2) (e:=3) hX B h.1.one
    (hi.comp e e.injective) (fun i => h.2.2 (e i))
  refine ⟨B,Z,h.1.one,hi.comp e e.injective,?_,hz⟩
  intro i j
  have hb : cap 126 1 ≤ 2^2685 := by decide +kernel
  exact (h.1.small (Fin.castLE two j) i).trans
    ((box_mono le_rfl (cost_mono (by decide : 0 < 126) (show j.val ≤ 1 by omega))).trans hb)

/-- In the two largest candidate sizes the plane bound forces another
short coordinate, even without assuming failure of lattice transfer. -/
theorem chart_three (hp : 2^1048576 < p) (hn : Link.base < n) (hw : n ≤ weak p 5)
    (large : 52 ≤ n) :
    ∃ B : Fin n → Fin 3 → ℤ, ∃ Z : Fin n → Fin 2 → ZMod p,
      (∀ i j, (B i j).natAbs ≤ 2^2685) ∧
      Hollow p (fun i => Fin.append (fun j => (B i j : ZMod p)) (Z i)) := by
  obtain ⟨X,hX⟩ := (wSizes_iff (Fact.out : p.Prime)).mpr hw
  have wide : 2 * L 4 < n := lt_of_le_of_lt (le_max_right _ _) hn
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨t,ht,A,h⟩ := prime_root (d:=4) le_rfl
    (hw.trans (MomentFive.weak_bound_five Fact.out)) hp hX
  have three : 3 ≤ t := by
    by_contra! low
    rcases profile_prime hp (by omega) wide hX h (by omega) with ⟨_,bound⟩|⟨rfl,_⟩ <;> omega
  have hi := ShortMinors.independent_mod A _ h.1.bound h.1.independent
    ((product 126 t).trans_lt (small_cost_prime hp (by omega)))
  let e := Fin.castLEEmb (Nat.succ_le_succ three)
  let B := A.submatrix e id
  obtain ⟨Z,hz⟩ := complete_chart (d:=3) (e:=2) hX B h.1.one
    (hi.comp e e.injective) (fun i => h.2.2 (e i))
  refine ⟨coords B,Z,?_,hz⟩
  intro i j
  have hb : cap 126 2 ≤ 2^2685 := by decide +kernel
  exact (h.1.small (Fin.castLE three j) i).trans
    ((box_mono le_rfl (cost_mono (by decide : 0 < 126) (show j.val ≤ 2 by omega))).trans hb)

theorem chart_size (hp : 2^1048576 < p) (hn : L 5 < n) (hw : n ≤ weak p 5) :
    ∃ B : Fin n → Fin 2 → ℤ, ∃ Z : Fin n → Fin 3 → ZMod p,
      (∀ i j, (B i j).natAbs ≤ 2^2685) ∧
      Hollow p (fun i => Fin.append (fun j => (B i j : ZMod p)) (Z i)) := by
  obtain ⟨B,Z,_,_,hb,h⟩ := chart_rows hp ((max_le edel (dimension_step 4)).trans_lt hn) hw
  exact ⟨coords B,Z,hb,h⟩

theorem chart (hp : 2^1048576 < p) (h : L 5 < weak p 5) :
    ∃ B : Fin (weak p 5) → Fin 2 → ℤ, ∃ Z : Fin (weak p 5) → Fin 3 → ZMod p,
      (∀ i j, (B i j).natAbs ≤ 2^2685) ∧
      Hollow p (fun i => Fin.append (fun j => (B i j : ZMod p)) (Z i)) :=
  chart_size hp h le_rfl

assert_kernel_only chart_rows
assert_kernel_only chart_three
assert_kernel_only chart_size
assert_kernel_only chart
#print axioms Zakharov.Transport.chart
end Zakharov.Transport
