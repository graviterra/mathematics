import TetraStereo.Combinatorics.CubicLine
import TetraStereo.Combinatorics.InteriorProject

/-! # A nonzero reading after imposing two scalar constraints

Impose the chosen scalar functional and the vanishing of the coefficient
of the dropped coordinate simultaneously. The surviving form is nonzero
even after dropping the coefficient. Its reading is preserved everywhere.
-/
namespace Zakharov.Lattice
open Finset Module

abbrev omitForm (k : Fin 5) (f : Option (Fin 5) → ℚ) : Option (Fin 4) → ℚ :=
  fun l => l.elim (f none) (fun j => f (some (k.succAbove j)))

theorem omitForm_nonzero {f : Option (Fin 5) → ℚ} {k : Fin 5}
    (nf : f ≠ 0) (hk : f (some k) = 0) : omitForm k f ≠ 0 := by
  intro h
  apply nf
  funext l
  cases l with
  | none => exact congrFun h none
  | some j =>
    by_cases eq : j = k
    · subst j
      exact hk
    obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq eq
    exact congrFun h (some s)

theorem omitForm_read {f : Option (Fin 5) → ℚ} {k : Fin 5}
    (hk : f (some k) = 0) (x : Fin 5 → ℤ) :
    f none + ∑ j, f (some j) * (x j : ℚ) =
      omitForm k f none + ∑ j, omitForm k f (some j) * (omitCoord k x j : ℚ) := by
  rw [Fin.sum_univ_succAbove _ k,hk,zero_mul,zero_add]
  rfl

theorem cubic_kernel {K : Submodule ℚ (Option (Fin 5) → ℚ)}
    (big : 3 ≤ finrank ℚ K) (g : (Option (Fin 5) → ℚ) →ₗ[ℚ] ℚ) (k : Fin 5) :
    ∃ f ∈ K, f ≠ 0 ∧ g f = 0 ∧ f (some k) = 0 ∧ omitForm k f ≠ 0 ∧
      ∀ x : Fin 5 → ℤ, f none + ∑ j, f (some j) * (x j : ℚ) =
        omitForm k f none + ∑ j, omitForm k f (some j) * (omitCoord k x j : ℚ) := by
  let L : K →ₗ[ℚ] ℚ × ℚ := (g.prod (LinearMap.proj (some k))).comp K.subtype
  have ne : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod,finrank_self]
    exact big)
  obtain ⟨f,hf,nf⟩ := (Submodule.ne_bot_iff _).mp ne
  have nz : f.val ≠ 0 := fun e => nf (Subtype.ext e)
  have eq := LinearMap.mem_ker.mp hf
  have hk : f.val (some k) = 0 := congrArg Prod.snd eq
  exact ⟨f.val,f.property,nz,congrArg Prod.fst eq,hk,omitForm_nonzero nz hk,omitForm_read hk⟩

assert_kernel_only omitForm_nonzero
assert_kernel_only omitForm_read
assert_kernel_only cubic_kernel
#print axioms Zakharov.Lattice.cubic_kernel
end Zakharov.Lattice
