import TetraStereo.Combinatorics.ShortKernelTree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.CharP.IntermediateField

/-!
# Descent of all affine tests to a finite subfield

The coordinates generate a finite extension of the prime field. The
coefficients witnessing an affine reading may initially lie outside that
extension. A linear retraction onto the subfield transports *all* readings
at once, independently of their supports and heights.
-/
namespace Zakharov.Transport

variable {K L I : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}

theorem affine_descent (X : I → Fin d → L) (Y : I → Fin d → K)
    (same : ∀ i j, algebraMap K L (Y i j) = X i j) (r : I → ℤ)
    (h : Short.affine X r) : Short.affine Y r := by
  obtain ⟨π,hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have fixes (a : K) : π (algebraMap K L a) = a := LinearMap.congr_fun hπ a
  obtain ⟨c,u,e⟩ := h
  refine ⟨π c,fun j => π (u j),fun i => ?_⟩
  calc
    (r i : K) = π (algebraMap K L (r i : K)) := (fixes _).symm
    _ = π c + ∑ j, π (u j) * Y i j := by
      rw [map_intCast,e,map_add,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← same,mul_comm (u j),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem finite_descent {p m : ℕ} [Fact p.Prime]
    (X : Fin m → Fin d → AlgebraicClosure (ZMod p)) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p),
      ∃ Y : Fin m → Fin d → F, Last.RowsTransfer X Y := by
  let S := Set.range (fun ij : Fin m × Fin d => X ij.1 ij.2)
  let F := IntermediateField.adjoin (ZMod p) S
  letI : Finite S := Set.finite_range _ |>.to_subtype
  letI : FiniteDimensional (ZMod p) F :=
    IntermediateField.finiteDimensional_adjoin (S:=S) (fun x _ => Algebra.IsIntegral.isIntegral x)
  letI : Finite F := Module.finite_of_finite (ZMod p)
  let Y : Fin m → Fin d → F := fun i j =>
    ⟨X i j,IntermediateField.subset_adjoin (ZMod p) S ⟨(i,j),rfl⟩⟩
  refine ⟨F,inferInstance,inferInstance,inferInstance,Y,?_⟩
  intro H _ f r _ he
  exact affine_descent (X ∘ f) (Y ∘ f) (fun _ _ => rfl) r he

/-- Preserve the original list of free parameters, including repetitions.
The fixed integer entries already belong to the prime field. -/
theorem finite_entries {p m r : ℕ} [Fact p.Prime]
    (X : Fin m → Fin d → AlgebraicClosure (ZMod p))
    (u : Fin r → AlgebraicClosure (ZMod p))
    (h : ∀ i j, (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : AlgebraicClosure (ZMod p))) ∨
      ∃ k, X i j = u k) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p),
      ∃ Y : Fin m → Fin d → F, Last.RowsTransfer X Y ∧
      ∃ v : Fin r → F, ∀ i j, (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ Y i j = (z : F)) ∨
        ∃ k, Y i j = v k := by
  let S := Set.range u
  let F := IntermediateField.adjoin (ZMod p) S
  letI : Finite S := Set.finite_range _ |>.to_subtype
  letI : FiniteDimensional (ZMod p) F :=
    IntermediateField.finiteDimensional_adjoin (S:=S) (fun x _ => Algebra.IsIntegral.isIntegral x)
  letI : Finite F := Module.finite_of_finite (ZMod p)
  let v : Fin r → F := fun k => ⟨u k,IntermediateField.subset_adjoin (ZMod p) S ⟨k,rfl⟩⟩
  have entry (i j) : ∃ y : F, algebraMap F (AlgebraicClosure (ZMod p)) y = X i j ∧
      ((∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ y = (z : F)) ∨ ∃ k, y = v k) := by
    rcases h i j with ⟨z,hz,e⟩|⟨k,e⟩
    · exact ⟨z,by rw [map_intCast,e],.inl ⟨z,hz,rfl⟩⟩
    · exact ⟨v k,e.symm,.inr ⟨k,rfl⟩⟩
  choose Y hY using entry
  refine ⟨F,inferInstance,inferInstance,inferInstance,Y,?_,v,fun i j => (hY i j).2⟩
  intro H _ f t _ he
  exact affine_descent (X ∘ f) (Y ∘ f) (fun i j => (hY (f i) j).1) t he

assert_kernel_only affine_descent
assert_kernel_only finite_descent
assert_kernel_only finite_entries
#print axioms Zakharov.Transport.finite_descent
#print axioms Zakharov.Transport.finite_entries
end Zakharov.Transport
