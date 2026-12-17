import TetraStereo.Combinatorics.UniversalMolLensPool
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Avoiding finitely many fields with one weighted distance sum

Three hits in a field recover the coefficients by divided differences.
A two-site perturbation has twice the selected entry as its leading
coefficient. The fixed additive term may be a signed volume.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
open HexagonStrip Lens.Transport
open IntermediateField

variable {I : Type}

variable (K : IntermediateField ℚ ℝ)

private theorem slope {a b c : ℝ} {i j : ℕ} (ne : i ≠ j)
    (s : a + (i:ℝ)*b + (i:ℝ)^2*c ∈ K) (t : a + (j:ℝ)*b + (j:ℝ)^2*c ∈ K) :
    b + ((i:ℝ)+j)*c ∈ K := by
  have e : b + ((i:ℝ)+j)*c =
      ((a + (i:ℝ)*b + (i:ℝ)^2*c) - (a + (j:ℝ)*b + (j:ℝ)^2*c)) / ((i:ℝ)-j) := by
    apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast ne))).mpr
    ring
  rw [e]
  exact K.div_mem (K.sub_mem s t) (K.sub_mem (K.natCast_mem _) (K.natCast_mem _))

theorem finite_hits (a b c : ℝ) (ne : a ∉ K ∨ c ∉ K) :
    Set.Finite {t : ℕ | a + (t:ℝ)*b + (t:ℝ)^2*c ∈ K} := by
  let s := {t : ℕ | a + (t:ℝ)*b + (t:ℝ)^2*c ∈ K}
  by_contra infinite
  have inf : s.Infinite := infinite
  obtain ⟨i,u⟩ := inf.nonempty
  obtain ⟨j,v,hj⟩ := inf.exists_notMem_finset {i}
  obtain ⟨k,w,hk⟩ := inf.exists_notMem_finset {i,j}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj hk
  have ij := slope K (Ne.symm hj) u v
  have ik := slope K (Ne.symm hk.1) u w
  have hc : c ∈ K := by
    have e : c = ((b+((i:ℝ)+j)*c)-(b+((i:ℝ)+k)*c))/((j:ℝ)-k) := by
      apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hk.2)))).mpr
      ring
    rw [e]
    exact K.div_mem (K.sub_mem ij ik) (K.sub_mem (K.natCast_mem _) (K.natCast_mem _))
  have hi := K.natCast_mem i
  have hb : b ∈ K := by
    simpa only [add_sub_cancel_right] using
      K.sub_mem ij (K.mul_mem (K.add_mem hi (K.natCast_mem j)) hc)
  change a + (i:ℝ)*b + (i:ℝ)^2*c ∈ K at u
  have ha : a ∈ K := by
    rw [sq] at u
    simpa only [add_sub_cancel_right] using
      K.sub_mem (K.sub_mem u (K.mul_mem (K.mul_mem hi hi) hc)) (K.mul_mem hi hb)
  exact ne.elim (fun no => no ha) (fun no => no hc)

variable [Fintype I]

theorem avoid (n : ℕ) (D : I → I → ℝ) (m : Metric D n) (v : ℝ)
    (fields : Finset (IntermediateField ℚ ℝ)) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧ ∀ F ∈ fields,
      (∃ i j, D i j ∉ F) → v + pool D w ∉ F := by
  classical
  induction fields using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => Nat.one_pos,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨w,pos,sep⟩ := ih
    by_cases hz : ∃ i j, D i j ∉ z
    · obtain ⟨i,j,neq⟩ := hz
      let u := spikes i j
      have diff : pool D u ∉ z := by
        rw [show u = spikes i j from rfl,pool_spikes n _ m]
        intro e
        apply neq
        have two : (2:ℝ) ∈ z := by simp
        simpa using z.div_mem e two
      let bad (F : IntermediateField ℚ ℝ) :=
        {t : ℕ | (∃ a b, D a b ∉ F) ∧ v + pool D (shift w u t) ∈ F}
      have finite : (⋃ F ∈ insert z s, bad F).Finite := by
        apply (Finset.finite_toSet (insert z s)).biUnion
        intro F hF
        by_cases miss : ∃ a b, D a b ∉ F
        · have outside : v + pool D w ∉ F ∨ pool D u ∉ F := by
            rcases Finset.mem_insert.mp hF with rfl|mem
            · exact .inr diff
            exact .inl (sep F mem miss)
          apply (finite_hits F _ (linear D w u) _ outside).subset
          intro t h
          simpa only [pool_shift,← add_assoc,Set.mem_setOf_eq] using h.2
        simp [bad,miss]
      obtain ⟨t,ht⟩ := finite.exists_notMem
      exact ⟨shift w u t,fun a => Nat.add_pos_left (pos a) _,fun F hF miss e =>
        ht (Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hF,miss,e⟩⟩)⟩
    refine ⟨w,pos,fun F hF miss => ?_⟩
    rcases Finset.mem_insert.mp hF with rfl|mem
    · exact (hz miss).elim
    exact sep F mem miss

assert_kernel_only finite_hits
assert_kernel_only avoid
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
