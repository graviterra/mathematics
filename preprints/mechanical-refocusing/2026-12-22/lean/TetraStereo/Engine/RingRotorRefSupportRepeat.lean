import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportArc
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# A closed position and velocity arc yields a periodic global motion
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff



variable {f V q v : ℝ → ℝ} {T a h t x : ℝ}

theorem repeat_eq {g : ℝ → ℝ} (ht : 0 < T) (e : g T = g 0) :
    EqOn (g ∘ toIcoMod ht 0) g (Icc 0 T) := by
  intro t mt
  rw [Function.comp_apply]
  rcases mt.2.eq_or_lt with rfl|lt
  · simpa [e] using congrArg g (toIcoMod_apply_right ht 0)
  rw [(toIcoMod_eq_self ht).mpr ⟨mt.1,by simpa using lt⟩]

theorem Arc.repeat_motion (m : Arc f q v (Icc 0 T)) (ht : 0 < T)
    (eq : q T = q 0) (ev : v T = v 0) : Motion f (q ∘ toIcoMod ht 0) (v ∘ toIcoMod ht 0) := by
  let y := q ∘ toIcoMod ht 0
  let w := v ∘ toIcoMod ht 0
  have r : Arc f y w (Icc 0 T) := m.congr (repeat_eq ht eq) (repeat_eq ht ev)
  have l : Arc f y w (Icc (-T) 0) := by
    have mp : MapsTo (fun t => t+T) (Icc (-T) 0) (Icc 0 T) := by
      intro t h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    apply (r.shift T mp).congr
    · intro t _
      simp [y]
    intro t _
    simp [w]
  have a := l.union r isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr ht.le) ht.le] at a
  have n (t : ℝ) : HasDerivAt y (w t) t ∧ HasDerivAt w (f (y t)) t := by
    let z := -toIcoDiv ht 0 t
    let s := Icc (-T-z • T) (T-z • T)
    have mp : MapsTo (fun x => x+z • T) s (Icc (-T) T) := by
      intro x hx
      exact ⟨sub_le_iff_le_add.mp hx.1,le_sub_iff_add_le.mp hx.2⟩
    have b : Arc f y w s := (a.shift _ mp).congr (fun x _ => by simp [y]) (fun x _ => by simp [w])
    have k : t+z • T ∈ Ico 0 T := by
      simpa only [z,neg_smul,← sub_eq_add_neg,self_sub_toIcoDiv_zsmul] using
        toIcoMod_mem_Ico' ht t
    have u : s ∈ 𝓝 t := Icc_mem_nhds
      (sub_lt_iff_lt_add.mpr ((neg_lt_zero.mpr ht).trans_le k.1)) (lt_sub_iff_add_lt.mpr k.2)
    have d := b t (mem_of_mem_nhds u)
    exact ⟨d.1.hasDerivAt u,d.2.hasDerivAt u⟩
  exact ⟨fun t => (n t).1,fun t => (n t).2⟩

assert_kernel_only repeat_eq
assert_kernel_only Arc.repeat_motion



end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
