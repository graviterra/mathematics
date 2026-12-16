import TetraStereo.Combinatorics.ShortExactGroups

/-!
# The intrinsic bad groups of a fixed spatial image

Compute the saturated affine rows again on the chosen support. In
particular, rank may drop there. Selecting a basis of the restricted
coordinate rows lets the bounded minor argument handle this drop.
-/
namespace Zakharov.Transport.Plane
open Finset Short

variable {ι : Type} {P : ι → Fin 3 → ℤ} {S T : Finset ι}

/-- Positive weights on the group give integral averages on every
integer-valued rational affine reading of its fixed coordinates. -/
def Intrinsic (P : ι → Fin 3 → ℤ) (S : Finset ι) : Prop :=
  ∃ w : S → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
    ∀ r : S → ℤ, affine (fun i j => (P i.val j : ℚ)) r →
      ∃ k : ℤ, ∑ i, w i * (r i : ℝ) = (k : ℝ)

def MaxGroup (P : ι → Fin 3 → ℤ) (S : Finset ι) : Prop :=
  Nontrivial (↥S) ∧ Intrinsic P S ∧ ∀ T, Intrinsic P T → S ⊆ T → T = S

theorem Intrinsic.extend [Fintype ι] (hs : Intrinsic P S) (hn : Nontrivial (↥S)) :
    ∃ T, MaxGroup P T ∧ S ⊆ T := by
  classical
  let D := univ.filter fun T : Finset ι => Intrinsic P T ∧ S ⊆ T
  obtain ⟨T,ht,hmax⟩ := exists_max_image D card
    ⟨S,mem_filter.mpr ⟨mem_univ _,hs,Subset.rfl⟩⟩
  obtain ⟨ha,le⟩ := (mem_filter.mp ht).2
  refine ⟨T,⟨?_,ha,fun U hu sub => ?_⟩,le⟩
  · obtain ⟨⟨i,j,ne⟩⟩ := hn
    exact ⟨⟨⟨i,le i.property⟩,⟨j,le j.property⟩,fun e => ne (Subtype.ext
      (congrArg (fun y : T => y.val) e))⟩⟩
  · exact (eq_of_subset_of_card_le sub
      (hmax U (mem_filter.mpr ⟨mem_univ _,hu,le.trans sub⟩))).symm

variable {p : ℕ} [Fact p.Prime]

/-- The homogeneous matrix may have dependent rows. -/
private theorem prime_weights [Fintype ι] (hp : 2^1048576 < p)
    (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    (f : Fin p → ι) (surj : Function.Surjective f) (zero : ∑ i, reduce p P (f i) = 0) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      ∀ r : ι → ℤ, affine (fun i j => (P i j : ℚ)) r →
        ∃ k : ℤ, ∑ i, w i * (r i : ℝ) = (k : ℝ) := by
  classical
  let A : Matrix (Option (Fin 3)) ι ℤ := Matrix.of fun j i => j.elim 1 (P i)
  obtain ⟨I,a,ha,sp,li⟩ := exists_linearIndependent' ℚ (A.map (Int.castRingHom ℚ)).row
  letI := Fintype.ofInjective a ha
  let D := A.submatrix a id
  have hi : LinearIndependent ℚ (D.map (Int.castRingHom ℚ)).row := li
  have bd (j i) : (D j i).natAbs ≤ 2^2685 := by
    change ((a j).elim 1 (P i)).natAbs ≤ _
    cases a j with
    | none => exact (by decide +kernel : (1:ℤ).natAbs ≤ 2^2685)
    | some k => exact hb i k
  have small : (Fintype.card I).factorial * (∏ _ : I, (2:ℕ)^2685) < p := by
    have hc : Fintype.card I ≤ 4 := by simpa using Fintype.card_le_of_injective a ha
    rw [prod_const,card_univ]
    apply lt_of_le_of_lt _ hp
    refine (Nat.mul_le_mul (Nat.factorial_le hc)
      (Nat.pow_le_pow_right (by decide +kernel : 1 ≤ (2:ℕ)^2685) hc)).trans ?_
    rw [← pow_mul]
    refine (Nat.mul_le_mul_right _ (show Nat.factorial 4 ≤ (2:ℕ)^5 by decide)).trans ?_
    rw [← pow_add]
    exact Last.power (by decide)
  have aff (j : I) : affine (reduce p P) (D.row j) := by
    change affine _ (fun i => (a j).elim 1 (P i))
    cases a j with
    | none => exact affine_one _
    | some k => exact ⟨0,fun l => if l = k then 1 else 0,by simp [reduce]⟩
  obtain ⟨w,pos,one,all⟩ := ShortTarget.prime D (fun _ => 2^2685) bd hi small
    (reduce p P) aff f surj zero
  refine ⟨w,pos,one,fun r hr => all r ?_⟩
  obtain ⟨c,v,hv⟩ := hr
  apply (show Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) =
    Submodule.span ℚ (Set.range (D.map (Int.castRingHom ℚ)).row) from sp.symm).le
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨fun j => j.elim c v,?_⟩
  funext i
  simpa [A,Matrix.row,sum_apply,Fintype.sum_option] using (hv i).symm

variable [DecidableEq ι]

theorem Active.intrinsic (hp : 2^1048576 < p)
    (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    (hs : Active (reduce p P) S) : Intrinsic P S := by
  obtain ⟨f,e,hz,_⟩ := hs
  let g (i : Fin p) : S := ⟨f i,e ▸ mem_image_of_mem _ (mem_univ i)⟩
  have hg : Function.Surjective g := by
    intro j
    have hj : j.val ∈ univ.image f := by rw [e]; exact j.property
    obtain ⟨i,_,hi⟩ := mem_image.mp hj
    exact ⟨i,Subtype.ext hi⟩
  apply prime_weights (P:=fun i : S => P i.val) hp (fun i => hb i.val) g hg
  funext j
  rw [sum_apply]
  exact hz j

theorem covers_intrinsic [Fintype ι] (hp : 2^1048576 < p)
    (hb : ∀ i j, (P i j).natAbs ≤ 2^2685) :
    CoversSpread (reduce p P) (MaxGroup P) := by
  rintro S hs ⟨i,hi,j,hj,ne⟩
  apply (Active.intrinsic hp hb hs.1).extend
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩,fun e => ne (congrArg (reduce p P) (congrArg Subtype.val e))⟩⟩

assert_kernel_only Intrinsic.extend
assert_kernel_only Active.intrinsic
assert_kernel_only covers_intrinsic
#print axioms Zakharov.Transport.Plane.covers_intrinsic
end Zakharov.Transport.Plane
