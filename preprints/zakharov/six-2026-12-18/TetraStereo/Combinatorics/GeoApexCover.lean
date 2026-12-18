import TetraStereo.Combinatorics.GeoApexSides
import TetraStereo.Combinatorics.GeoTetraFit

/-!
# Cover by the four faces

Integral averages cannot be positive on all four defining inequalities:
their weighted sum is four and the coefficient of height is two.
-/
namespace Zakharov.Cover
open Finset Family Ten
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {Y : Configuration (Fin n) 3}

def floorFace (Y : Configuration (Fin n) 3) : Support (Fin n) := fun i => Y i 2 = 0

theorem height_gen (hp : Pulls B Y) :
    Generated (fun i j => B.b j i) (fun _ => True) (fun i => Y i 2) := by
  exact B.free.reverse_generated (Y:=Y) hp
    ⟨1,0,by decide,![0,0,1],fun i _ => by simp [Fin.sum_univ_succ]⟩

private theorem min_sum {w : Comparison (Fin n)} {x : Row (Fin n)}
    (h : w.agrees x) (hp : ∀ i, 0 ≤ x i)
    (h0 : ¬∀ j, x (w.left j) = 0) : (w.len : ℤ) ≤ ∑ j, x (w.left j) := by
  push_neg at h0
  obtain ⟨j,hj⟩ := h0
  obtain ⟨z,hz⟩ := h.integral
  have pos : 0 < ∑ j, x (w.left j) := sum_pos' (fun _ _ => hp _)
    ⟨j,mem_univ _, lt_of_le_of_ne (hp _) hj.symm⟩
  rw [hz] at pos ⊢
  have h1 : 1 ≤ z := Int.add_one_le_of_lt
    (pos_of_mul_pos_right pos (Int.natCast_nonneg _))
  simpa using mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg w.len)

theorem pyramid_cover (mem : ∀ i, Y i ∈ model9) (hp : Pulls B Y)
    (w : Comparison (Fin n)) (hw : ∀ j, w.agrees (B.b j)) :
    (∃ k, w.On (slant Y k)) ∨ w.On (floorFace Y) := by
  have cert : model9.all (fun p => decide (0 ≤ p 2 ∧ ∀ k, 0 ≤ across k p)) := by
    decide +kernel
  have hnn (i) := of_decide_eq_true (List.all_eq_true.mp cert (Y i) (mem i))
  have gen (k : Fin 3) : Generated Y (fun _ => True) (fun i => across k (Y i)) := by
    fin_cases k
    · exact ⟨1,0,by decide,![1,0,0],fun i _ => by simp [Fin.sum_univ_succ,across]⟩
    · exact ⟨1,0,by decide,![0,1,0],fun i _ => by simp [Fin.sum_univ_succ,across]⟩
    · exact ⟨1,4,by decide,![-1,-1,-2],fun i _ => by simp [Fin.sum_univ_succ,across]; ring⟩
  by_cases has : ∃ k, w.On (slant Y k)
  · exact Or.inl has
  right
  by_contra no
  have minZ := min_sum ((height_gen hp).agrees (fun _ => trivial) hw)
    (fun i => (hnn i).1) no
  have mk (j : Fin 3) := min_sum
    ((B.free.reverse_generated (Y:=Y) hp (gen j)).agrees (fun _ => trivial) hw)
      (fun i => (hnn i).2 j) (fun h => has ⟨j,h⟩)
  have identity (p : Point) :
      across 0 p + across 1 p + across 2 p + 2 * p 2 = 4 := by simp [across]; ring
  have all := sum_congr (s₁:=univ) rfl (fun j _ => identity (Y (w.left j)))
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  have m₀ := mk 0
  have m₁ := mk 1
  have m₂ := mk 2
  obtain ⟨i,_⟩ := w.mixed
  have := i.isLt
  omega

assert_kernel_only pyramid_cover
assert_kernel_only height_gen
end Zakharov.Cover
