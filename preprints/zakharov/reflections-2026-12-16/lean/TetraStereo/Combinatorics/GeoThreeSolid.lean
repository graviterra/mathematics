import TetraStereo.Combinatorics.GeoThreeCap
import TetraStereo.Combinatorics.GeoClassPatches

/-!
# A necessary condition for exceeding nine labels in dimension three

The entire normalized image is hollow, yet every independent planar
projection must admit a lattice point using all labels with positive
weights. This applies also to integral linear combinations of rows.
-/
namespace Zakharov
open Filter Finset
open scoped Classical

namespace Family
variable {n : ℕ} {f : Family 3 n}

theorem Base.full_three {k : ℕ} (B : Base f k) (many : 9 < n) : k = 3 := by
  letI : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have h := B.free.dim_le B.mem
  have hp := B.positive
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · obtain ⟨r,hr,i,j,ne,hv⟩ := B.segment
    have hs := f.two_levels stable_two hr ne hv
    rw [L_two] at hs
    omega
  · exact False.elim (many.not_ge (f.plane_cap B.b B.mem B.free B.hollow))
  · rfl

theorem full_three (f : Family 3 n) (many : 9 < n) :
    ∃ B : Base f 3, HollowImage B.b ∧
      ∀ b : Fin 2 → Row (Fin n), (∀ l, f.Global (b l)) → f.Free b →
        ∃ θ : Fin n → ℝ, (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧
          ∃ z : Fin 2 → ℤ, ∀ l, ∑ i, θ i * (b l i : ℝ) = z l := by
  letI : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨k,⟨B⟩⟩ := f.integral_base ⟨0,by omega⟩
  obtain rfl := B.full_three many
  refine ⟨B,B.hollow,fun b h free => ?_⟩
  have hn : ¬ HollowImage b := fun ho => many.not_ge (f.plane_cap b h free ho)
  unfold HollowImage at hn
  push_neg at hn
  simpa only [and_true] using hn

open Specialize

theorem Base.full_span {d : ℕ} {g : Family d n} (B : Base g d)
    {I : Support (Fin n)} {r : Row (Fin n)} (hr : g.data I r) :
    Span (layers B.b) I r := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < g.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => hj.trans_le (g.grows j)
  apply (span_iff _ _ _ u g.p g.prime big).mpr
  refine ((g.complements (e:=0) B.b B.mem B.free).and ((g.affine _ _).mp hr)).mono ?_
  rintro j ⟨⟨y,hy⟩,c,a,ha⟩
  obtain ⟨t,C,A,hA⟩ := hy (fun i => c + ∑ l, a l * g.X j i l)
    ⟨c,a,fun _ => rfl⟩
  refine ⟨fun l => l.elim C A,fun i hi => ?_⟩
  rw [ha i hi,hA]
  simp [layers,extra,Fintype.sum_option]

theorem Base.full_unit {d : ℕ} {g : Family d n} (B : Base g d) :
    UnitConfig (fun i l => B.b l i) := by
  intro w hw
  apply g.obstruction w
  intro r hr
  apply Comparison.agrees.integral
  apply Comparison.span _ (B.full_span hr)
  intro l
  cases l with
  | none => exact w.constant 1
  | some l => exact hw l

end Family

theorem three_extreme (h : 9 < L 3) :
    ∃ f : Family 3 (L 3), ∃ B : Family.Base f 3, Family.HollowImage B.b ∧
      ∀ b : Fin 2 → Row (Fin (L 3)), (∀ i, f.Global (b i)) → f.Free b →
        ¬ Family.HollowImage b := by
  obtain ⟨f⟩ := extremal_family 3
  obtain ⟨B,ho,_⟩ := f.full_three h
  exact ⟨f,B,ho,fun b hb free hn => h.not_ge (f.plane_cap b hb free hn)⟩

assert_kernel_only Family.Base.full_three
assert_kernel_only Family.full_three
assert_kernel_only Family.Base.full_span
assert_kernel_only Family.Base.full_unit
assert_kernel_only three_extreme
end Zakharov
