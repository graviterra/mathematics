import TetraStereo.Combinatorics.WidePatches

/-!
# Every comparison is caught by a maximal support
-/
namespace Zakharov.Family
open Filter Finset
open scoped Classical
variable {d n k : ℕ} {b : Fin k → Row (Fin n)} {S T : Finset (Fin n)}

theorem caught {w : Comparison (Fin n)} (h : ∀ l, w.Integral (b l)) :
    ∃ S ∈ peaks b, w.On (fun i => i ∈ S) := by
  choose z hz using h
  let θ : Fin n → ℝ := fun i => ∑ j, if w.left j = i then (1:ℝ) / w.len else 0
  let T := univ.image w.left
  have hpos : 0 < w.len := by
    obtain ⟨i,_,_⟩ := w.mixed
    exact Nat.zero_lt_of_lt i.isLt
  have hl : (w.len:ℝ) ≠ 0 := by positivity
  have hn (i : Fin n) (j : Fin w.len) : 0 ≤ if w.left j = i then (1:ℝ) / w.len else 0 := by
    split <;> positivity
  have ht : Viable b T := by
    refine ⟨z,θ,fun i => sum_nonneg (fun j _ => hn i j),?_,?_,?_⟩
    · intro i
      constructor
      · intro hm
        obtain ⟨j,_,hj⟩ := mem_image.mp hm
        exact sum_pos' (fun j _ => hn i j) ⟨j,mem_univ _,by rw [if_pos hj]; positivity⟩
      · intro hp
        by_contra hni
        apply hp.ne'
        exact sum_eq_zero fun j hj => if_neg fun he => hni (mem_image.mpr ⟨j,hj,he⟩)
    · unfold θ
      rw [sum_comm]
      simp [hl]
    · intro l
      have expand : ∑ i, θ i * (b l i : ℝ) =
          (1:ℝ)/w.len * ∑ j, (b l (w.left j) : ℝ) := by
        simp only [θ,sum_mul,ite_mul,zero_mul]
        rw [sum_comm,mul_sum]
        simp
      have hr : ∑ j, (b l (w.left j) : ℝ) = (w.len:ℝ) * z l := by exact_mod_cast hz l
      rw [expand,hr,← mul_assoc,div_mul_cancel₀ _ hl,one_mul]
  obtain ⟨S,hs,hts⟩ := ht.extend
  exact ⟨S,hs,fun j => hts (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩

theorem local_cover {Y : Configuration (Fin n) d} {D : BoundedRows (Fin n)}
    (gen : ∀ l, Generated Y (fun _ => True) (b l))
    (h : ∀ S ∈ peaks b, Covers Y D (fun i => i ∈ S)) : Covers Y D (fun _ => True) := by
  intro w hw ho
  obtain ⟨S,hs,hm⟩ := caught fun l => ((gen l).agrees ho hw).integral
  exact h S hs w hw hm

theorem local_lift {f : Family d n} (B : Base f k) {Y : Configuration (Fin n) d}
    (gen : ∀ l, Generated Y (fun _ => True) (B.b l))
    (h : ∀ S ∈ peaks B.b, Covers Y f.data (fun i => i ∈ S)) : n ≤ L d :=
  f.covered (local_cover gen h)

/-- A comparison agreeing on the base forces a local bounded row outside
the rational affine span of the base on its exact support. -/
theorem forced_gain (f : Family d n) (w : Comparison (Fin n))
    (hb : ∀ l, w.agrees (b l)) :
    ∃ r, f.data w.imageSupport r ∧
      ¬ Generated (fun i l => b l i) w.imageSupport r := by
  by_contra! h
  exact f.obstruction w fun r hr => ((h r hr).agrees (fun j => ⟨j,rfl⟩) hb).integral

assert_kernel_only caught
assert_kernel_only local_cover
assert_kernel_only local_lift
assert_kernel_only forced_gain
end Zakharov.Family
