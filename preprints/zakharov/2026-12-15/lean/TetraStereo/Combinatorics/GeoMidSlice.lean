import TetraStereo.Combinatorics.GeoSolid

/-!
# The doubled middle section of a width-two array

Take every ordered pair of points at complementary heights, including
diagonal pairs at height one. Lifting a positive distribution on this
list by averaging its two marginals gives positive weight to every label.
-/
namespace Zakharov.Slice
open Family Finset
variable {m n : ℕ} {b : Fin 3 → Row (Fin n)}

abbrev Pairs (z : Row (Fin n)) := {q : Fin n × Fin n // z q.1 + z q.2 = 2}

noncomputable def pair (z : Row (Fin n)) : Fin (Fintype.card (Pairs z)) ≃ Pairs z :=
  (Fintype.equivFin _).symm

noncomputable def middle (b : Fin 3 → Row (Fin n)) :
    Fin 2 → Row (Fin (Fintype.card (Pairs (b 2)))) :=
  fun l a => b l.castSucc (pair (b 2) a).val.1 + b l.castSucc (pair (b 2) a).val.2

def HalfHollow (p : Fin 2 → Row (Fin m)) :=
  ∀ θ : Fin m → ℝ, (∀ i, 0 < θ i) → ∑ i, θ i = 1 →
    ∀ z : Fin 2 → ℤ, (∀ l, ∑ i, θ i * (p l i : ℝ) = 2*(z l : ℝ)) → False

theorem middle_pair {i j : Fin n} (h : b 2 i + b 2 j = 2) :
    ∃ a, ∀ l, middle b l a = b l.castSucc i + b l.castSucc j := by
  let p : Pairs (b 2) := ⟨(i,j),h⟩
  exact ⟨(pair (b 2)).symm p,fun l => by simp [middle,p]⟩

theorem mid_full (hf : Full b) (range : ∀ i, 0 ≤ b 2 i ∧ b 2 i ≤ 2)
    {o t} (ho : b 2 o = 0) (ht : b 2 t = 2) : Full (middle b) := by
  intro c a ha
  let w (i) := a 0 * b 0 i + a 1 * b 1 i
  have e (i j) (h : b 2 i + b 2 j = 2) : c + w i + w j = 0 := by
    obtain ⟨p,hp⟩ := middle_pair h
    have eq := ha p
    rw [Fin.sum_univ_two,hp,hp] at eq
    change c + (a 0 * (b 0 i + b 0 j) + a 1 * (b 1 i + b 1 j)) = 0 at eq
    unfold w
    linear_combination eq
  have ot := e o t (by omega)
  have eq (i) : -2*w o + (2*a 0*b 0 i + 2*a 1*b 1 i + (w o-w t)*b 2 i) = 0 := by
    have := range i
    rcases (show b 2 i = 0 ∨ b 2 i = 1 ∨ b 2 i = 2 by omega) with z|z|z
    · have ei := e i t (by omega)
      rw [z]
      unfold w at *
      linear_combination 2 * ei - 2 * ot
    · have ei := e i i (by omega)
      rw [z]
      unfold w at *
      linear_combination ei - ot
    · have ei := e o i (by omega)
      rw [z]
      unfold w at *
      linear_combination 2 * ei - 2 * ot
  have rel := hf (-2*w o) ![2*a 0,2*a 1,w o-w t] (by
    intro i
    simpa [Fin.sum_univ_succ,add_assoc] using eq i)
  have h0 : 2*a 0 = 0 := rel.2 0
  have h1 : 2*a 1 = 0 := rel.2 1
  have z0 : a 0 = 0 := by omega
  have z1 : a 1 = 0 := by omega
  exact ⟨by simpa [w,z0,z1] using ot,by intro l;fin_cases l;exact z0;exact z1⟩

private theorem margins (p q : Fin m → Fin n) (surj : Function.Surjective p)
    (θ : Fin m → ℝ) (pos : ∀ i, 0 < θ i) (total : ∑ i, θ i = 1) :
    ∃ μ : Fin n → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧
      ∀ v : Fin n → ℝ, 2 * ∑ i, μ i * v i = ∑ a, θ a * (v (p a) + v (q a)) := by
  let w (r : Fin m → Fin n) (i : Fin n) := ∑ a, if r a = i then θ a else 0
  have avg (r : Fin m → Fin n) (v : Fin n → ℝ) :
      ∑ i, w r i * v i = ∑ a, θ a * v (r a) := by
    simp only [w,sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  let μ (i) := (w p i + w q i) / 2
  have calcμ (v : Fin n → ℝ) :
      2 * ∑ i, μ i * v i = ∑ a, θ a * (v (p a) + v (q a)) := by
    rw [mul_sum]
    simp only [show ∀ i, 2 * (μ i * v i) = w p i * v i + w q i * v i from
      fun i => by unfold μ; ring,sum_add_distrib,avg,mul_add]
  refine ⟨μ,?_,?_,calcμ⟩
  · intro i
    obtain ⟨a,ha⟩ := surj i
    have wp : 0 < w p i := sum_pos'
      (fun j _ => by split;exact (pos j).le;exact le_rfl)
      ⟨a,mem_univ _,by rw [if_pos ha];exact pos a⟩
    have wq : 0 ≤ w q i := sum_nonneg fun j _ => by split;exact (pos j).le;exact le_rfl
    exact div_pos (add_pos_of_pos_of_nonneg wp wq) (by norm_num)
  · have h := calcμ (fun _ => 1)
    simp only [mul_one,← sum_mul,total] at h
    linarith

theorem mid_hollow (h : HollowImage b) (range : ∀ i, 0 ≤ b 2 i ∧ b 2 i ≤ 2)
    {o t} (ho : b 2 o = 0) (ht : b 2 t = 2) : HalfHollow (middle b) := by
  intro θ pos total s hs
  let p := fun i => (pair (b 2) i).val.1
  let q := fun i => (pair (b 2) i).val.2
  have surj : Function.Surjective p := by
    intro i
    have := range i
    have ex : ∃ j, b 2 i + b 2 j = 2 := by
      rcases (show b 2 i = 0 ∨ b 2 i = 1 ∨ b 2 i = 2 by omega) with z|z|z
      · exact ⟨t,by omega⟩
      · exact ⟨i,by omega⟩
      · exact ⟨o,by omega⟩
    obtain ⟨j,hj⟩ := ex
    exact ⟨(pair (b 2)).symm ⟨(i,j),hj⟩,by simp [p]⟩
  obtain ⟨μ,hp,hm,avg⟩ := margins p q surj θ pos total
  have half (l : Fin 2) : ∑ i, μ i * (b l.castSucc i : ℝ) = s l := by
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    rw [avg,← hs]
    simp [p,q,middle]
  apply h μ hp hm ![s 0,s 1,1]
  intro l
  fin_cases l
  · exact half 0
  · exact half 1
  · have e (i) : (b 2 (p i) : ℝ) + b 2 (q i) = 2 := by
      exact_mod_cast (show b 2 (p i) + b 2 (q i) = 2 from (pair (b 2) i).property)
    have a := avg (fun i => (b 2 i : ℝ))
    simp only [e,← sum_mul,total] at a
    change ∑ i, μ i * (b 2 i : ℝ) = ((1:ℤ):ℝ)
    push_cast
    linarith

assert_kernel_only middle_pair
assert_kernel_only mid_full
assert_kernel_only mid_hollow
end Zakharov.Slice
