import TetraStereo.Combinatorics.CubicLine
import TetraStereo.Combinatorics.QuarticFlat
import TetraStereo.Combinatorics.ShortMinors

/-! # A cubic relation with one fresh marker spans on its old labels

If the marker has coefficient zero, full support and the cubic spanning
lemma apply directly. Otherwise its cubic evaluation is represented using
exactly the old support. The affine span then follows by projection.
A maximal minor at a single good prime witnesses the rational conclusion.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι]

theorem cubic_marked_span {p : ℕ} [Fact p.Prime] {v : ι → Space p 4} {q : Space p 4}
    {c : Option ι → ZMod p}
    (hd : Kills (fun i : Option ι => i.elim q v) c 4) (hv : Hollow p v)
    (fresh : ∀ i, v i ≠ q) (nz : c ≠ 0) (a : Option (Fin 4) → ZMod p)
    (van : ∀ i, c (some i) ≠ 0 → layer_read a (v i) = 0) : a = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, c (some i) ≠ 0 := by
    by_contra! zero
    have z : c none = 0 := by simpa [Fintype.sum_option,mon,zero] using hd [] (by simp)
    exact nz (funext fun i => by cases i <;> simp [z,zero])
  by_cases n : c none = 0
  · have kill : Kills v (fun i => c (some i)) 4 := by
      intro l hl
      simpa [Fintype.sum_option,n] using hd l hl
    exact cubic_spans hv kill i hi fun j => van j fun e => hi (unique_zero hv kill e i)
  let w (j) := (-c none)⁻¹ * c (some j)
  have ev : Ratio.Eval v q w := by
    intro l hl
    have old : c none * mon l q + ∑ j, c (some j) * mon l (v j) = 0 := by
      simpa only [Fintype.sum_option,Option.elim_some,Option.elim_none] using hd l (by omega)
    have mass : ∑ j, c (some j) * mon l (v j) = -c none * mon l q :=
      (eq_neg_of_add_eq_zero_right old).trans (neg_mul _ _).symm
    simp only [w,mul_assoc,←mul_sum,mass,inv_mul_cancel_left₀ (neg_ne_zero.mpr n)]
  have z : (fun j => a (some j)) = 0 := by
    refine ev.span hv fresh (c := -a none) fun j hj => ?_
    exact eq_neg_of_add_eq_zero_right (van j fun e => hj (by simp [w,e]))
  have zero (j) : a (some j) = 0 := congrFun z j
  funext k
  cases k with
  | none => simpa [layer_read,zero] using van i hi
  | some j => exact zero j

theorem CubicRel.span {X : Configuration ι 4} {y : Fin 4 → ℤ} {d : Option ι → ℚ}
    (hd : CubicRel X y d) (hu : UnitConfig X) (fresh : ∀ i, X i ≠ y)
    (nz : d ≠ 0) (a : Option (Fin 4) → ℚ)
    (van : ∀ i, d (some i) ≠ 0 → a none + ∑ j, a (some j) * (X i j : ℚ) = 0) :
    a = 0 := by
  let U (i : Option ι) := i.elim y X
  have sum : ∑ i, d i • rationalColumn (U i) = 0 := by rw [Fintype.sum_option];exact hd
  obtain ⟨_,H,_,_,red,keep⟩ := rationalColumn.specialize sum
  obtain ⟨M,hM⟩ := finite_eventual_reduction hu
  choose j hj using fun i => Function.ne_iff.mp (fresh i)
  let D (i) := X i (j i) - y (j i)
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes
    (M + (∑ i,(H i).natAbs) + (∑ i,(D i).natAbs) + 1)
  letI := Fact.mk pr
  have eq := keep p (by omega)
  have dist (i) : reduce p X i ≠ fun k => (y k : ZMod p) := by
    intro e
    have div : (p : ℤ) ∣ D i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      unfold D
      rw [Int.cast_sub,sub_eq_zero]
      exact congrFun e (j i)
    have le := Int.natAbs_le_of_dvd_ne_zero div (sub_ne_zero.mpr (hj i))
    rw [Int.natAbs_natCast] at le
    have bound := single_le_sum (f:=fun i => (D i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hsum : p ≤ ∑ i, (D i).natAbs := le.trans bound
    omega
  have non : (fun i => (H i : ZMod p)) ≠ 0 := by
    intro bad
    exact nz (funext fun i => (eq i).mp (congrFun bad i))
  have kill : Kills (fun i : Option ι =>
      i.elim (fun k => (y k : ZMod p)) (reduce p X)) (fun i => (H i : ZMod p)) 4 := by
    have e : (fun i : Option ι => i.elim (fun k => (y k : ZMod p)) (reduce p X)) =
        reduce p U := funext fun i => by cases i <;> rfl
    rw [e]
    exact red p
  let S := univ.filter fun i => d (some i) ≠ 0
  let A : Matrix (Option (Fin 4)) ↥S ℤ := Matrix.of fun k i => k.elim 1 (X i.val)
  have li : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row := by
    rw [Fintype.linearIndependent_iff]
    intro u he k
    have zero : u = 0 := by
      refine cubic_marked_span kill (hM p (by omega) pr) dist non u fun i hi => ?_
      have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _,mt (eq (some i)).mpr hi⟩
      simpa [A,Matrix.row,sum_apply,Fintype.sum_option,layer_read,reduce] using
        congrFun he (⟨i,mem⟩ : ↥S)
    exact congrFun zero k
  funext k
  refine Fintype.linearIndependent_iff.mp (ShortMinors.independent_of_mod A li) a ?_ k
  funext i
  simpa [A,Matrix.row,sum_apply,Fintype.sum_option] using van i.val (mem_filter.mp i.property).2

assert_kernel_only cubic_marked_span
assert_kernel_only CubicRel.span
#print axioms Zakharov.Lattice.CubicRel.span
end Zakharov.Lattice
