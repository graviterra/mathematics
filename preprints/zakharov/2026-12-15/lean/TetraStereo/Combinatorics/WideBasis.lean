import TetraStereo.Combinatorics.ThroughThree
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The normalized integral projection

Subtract the value at one marked label. The remaining global rows form
a finite free integer module. Its basis remains independent at the
primes of the family by the same short-residue argument as for lifting.
-/

namespace Zakharov.Family
open Filter Finset Specialize
open scoped Classical
variable {d n k : ℕ}

theorem const_global (f : Family d n) (c : ℤ) : f.Global (fun _ => c) := by
  apply (f.affine _ _).mpr
  exact Eventually.of_forall fun j => ⟨c,0,fun _ _ => by simp⟩

def anchored (f : Family d n) (o : Fin n) : Submodule ℤ (Row (Fin n)) where
  carrier := {r | f.Global r ∧ r o = 0}
  zero_mem' := ⟨f.const_global 0,rfl⟩
  add_mem' := by
    rintro r s ⟨hr,er⟩ ⟨hs,es⟩
    refine ⟨?_,by rw [Pi.add_apply, er, es, add_zero]⟩
    simpa [Global,Pi.add_def] using linear hr hs 1 1
  smul_mem' := by
    rintro c r ⟨hr,er⟩
    refine ⟨?_,by rw [Pi.smul_apply,er,smul_zero]⟩
    simpa [Global,Pi.smul_def] using linear hr hr c 0

theorem global_sub (f : Family d n) (o : Fin n) {r : Row (Fin n)} (hr : f.Global r) :
    (fun i => r i-r o) ∈ f.anchored o := by
  refine ⟨?_,sub_self _⟩
  simpa [Global,sub_eq_add_neg] using linear hr (f.const_global (r o)) 1 (-1)

/-- A nonzero integer dependence would be forced by any unbounded
sequence of modular dependencies. -/
theorem free_of_integral (f : Family d n) (b : Fin k → Row (Fin n))
    (no : ∀ c : ℤ, ∀ a : Fin k → ℤ,
      (∀ i, c + ∑ l, a l * b l i = 0) → c = 0 ∧ ∀ l, a l = 0) : f.Free b := by
  let A (i : Fin n) (l : Option (Fin k)) := (layers b l i)
  let M := (1 + ∑ i, ∑ l, (A i l).natAbs)^Fintype.card (Option (Fin k))
  have ht : ∀ᶠ j in (u : Filter ℕ), M < j :=
    (eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)
  refine ht.mono fun j hj c a h => ?_
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  let v (l : Option (Fin k)) := l.elim c a
  have he (i : Fin n) : ∑ l, (A i l : ZMod (f.p j))*v l = 0 := by
    simpa [Fintype.sum_option,A,v,layers,extra,mul_comm] using h i
  obtain ⟨z,w,hz,hw,e⟩ := lift A v (hj.trans_le (f.grows j)) he
  have q := no (w none) (fun l => w (some l)) (fun i => by
    simpa [Fintype.sum_option,A,layers,extra,mul_comm] using e i)
  have h0 (l : Option (Fin k)) : v l = 0 := by
    have ew : w l = 0 := by cases l with
      | none => exact q.1
      | some l => exact q.2 l
    have eq := (hw l).symm
    rw [ew, Int.cast_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left hz
  exact ⟨h0 none,fun l => h0 (some l)⟩

structure Base (f : Family d n) (k : ℕ) where
  b : Fin k → Row (Fin n)
  mem : ∀ i, f.Global (b i)
  free : f.Free b
  span : ∀ r, f.Global r → ∃ c : ℤ, ∃ a : Fin k → ℤ, ∀ i, r i = c + ∑ l, a l * b l i

theorem integral_base (f : Family d n) (o : Fin n) : ∃ k, Nonempty (Base f k) := by
  let V := f.anchored o
  let k := Module.finrank ℤ V
  let B : Module.Basis (Fin k) ℤ V := Module.finBasis ℤ V
  let b (l : Fin k) := (B l).val
  have h0 (l : Fin k) : b l o = 0 := (B l).property.2
  have hg (l : Fin k) : f.Global (b l) := (B l).property.1
  have ev (a : Fin k → ℤ) (i : Fin n) :
      (∑ l, a l • B l : V).val i = ∑ l, a l * b l i := by
    rw [Submodule.coe_sum,sum_apply]
    simp [b]
  refine ⟨k,⟨b,hg,f.free_of_integral b ?_,?_⟩⟩
  · intro c a ha
    have hc : c = 0 := by simpa [h0] using ha o
    refine ⟨hc,?_⟩
    apply Fintype.linearIndependent_iff.mp B.linearIndependent a
    apply Subtype.ext
    funext i
    rw [ev]
    simpa [hc] using ha i
  · intro r hr
    let v : V := ⟨_,f.global_sub o hr⟩
    refine ⟨r o,fun l => B.repr v l,fun i => ?_⟩
    rw [← ev, B.sum_repr]
    change r i = r o + (r i - r o)
    ring

assert_kernel_only integral_base
end Zakharov.Family
