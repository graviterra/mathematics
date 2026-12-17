import TetraStereo.Combinatorics.GeoSliceTrianglePlane

/-!
# Moving a covering certificate through invertible integer coordinates
-/
namespace Zakharov.Slice
open Finset Ten Family
variable {n : ℕ} {b : Fin 3 → Row (Fin n)}

def solved (b : Fin 3 → Row (Fin n)) :=
  Projects b ∨ Covered (fun i l => b l i)

structure Move where
  a : Fin 3 → Point
  t : Point
  v : Fin 3 → Point

namespace Move
variable (M : Move)

def ok := decide (∀ i j, (∑ k, M.a i k * M.v k j) = if i = j then 1 else 0) &&
  decide (∀ i j, (∑ k, M.v i k * M.a k j) = if i = j then 1 else 0)

def apply (p : Point) : Point := fun j => M.t j + ∑ k, M.a j k * p k
def rows (b : Fin 3 → Row (Fin n)) (j : Fin 3) (i : Fin n) :=
  M.apply (fun k => b k i) j

theorem compose (c : ℤ) (w p : Point) :
    c + ∑ j, w j * M.apply p j = (c + ∑ j, w j * M.t j) +
      ∑ k, (∑ j, w j * M.a j k) * p k := by
  simp only [apply,mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc,add_assoc]
  rw [sum_comm (f:=fun j k => w j * (M.a j k * p k))]

theorem back (okM : M.ok) (j : Fin 3) (p : Point) :
    p j = -(∑ k, M.v j k * M.t k) + ∑ k, M.v j k * M.apply p k := by
  have hv := (show ∀ i j, (∑ k, M.v i k * M.a k j) = if i = j then 1 else 0 from by simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at okM;exact okM.2)
  rw [M.compose _ (M.v j) p]
  simp [hv,ite_mul]

theorem full (okM : M.ok) (hf : Full b) : Full (M.rows b) := by
  intro c u h
  have ha := (show ∀ i j, (∑ k, M.a i k * M.v k j) = if i = j then 1 else 0 from by simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at okM;exact okM.1)
  obtain ⟨hc,hu⟩ := hf (c + ∑ j, u j * M.t j) (fun k => ∑ j, u j * M.a j k)
    (fun i => by rw [← M.compose c u (fun k => b k i)]; exact h i)
  have zero (i) : u i = 0 := by
    have he : ∑ k, (∑ j, u j * M.a j k) * M.v k i = 0 := by simp [hu]
    simp only [sum_mul,mul_assoc] at he
    rw [sum_comm] at he
    simp only [← mul_sum,ha] at he
    simpa using he
  exact ⟨by simpa [zero] using hc,zero⟩

theorem pull (okM : M.ok) (h : solved (M.rows b)) : solved b := by
  rcases h with ⟨p,hp,ho,aff⟩|⟨sites,hs,Y,mem,gen⟩
  · refine Or.inl ⟨p,hp,ho,fun j => ?_⟩
    obtain ⟨c,w,hw⟩ := aff j
    exact ⟨c + ∑ j, w j * M.t j,fun k => ∑ j, w j * M.a j k,fun i =>
      (hw i).trans (M.compose c w (fun k => b k i))⟩
  · right
    refine ⟨sites,hs,Y,mem,fun j => ?_⟩
    choose m c hm a hA using gen
    let d := m 0 * m 1 * m 2
    let q : Fin 3 → ℤ := ![m 1 * m 2,m 0 * m 2,m 0 * m 1]
    have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (hm _) (hm _)) (hm _)
    have hq (k) : q k * m k = d := by fin_cases k <;> simp [q,d] <;> ring
    refine ⟨d,d * (-(∑ k, M.v j k * M.t k)) + ∑ k, M.v j k * (q k * c k),hd,
      fun l => ∑ k, M.v j k * (q k * a k l),fun i _ => ?_⟩
    have val (k) : d * M.rows b k i = q k * (c k + ∑ l, a k l * Y i l) := by
      rw [← hq k,mul_assoc]
      exact congrArg (q k * ·) (hA k i trivial)
    have eq : b j i = -(∑ k, M.v j k * M.t k) + ∑ k, M.v j k * M.rows b k i :=
      M.back okM j (fun k => b k i)
    change d * b j i = _
    rw [eq,mul_add,mul_sum]
    simp only [mul_left_comm d (M.v j _) (M.rows b _ i),val,mul_add,mul_sum,
      sum_mul,sum_add_distrib,mul_assoc,add_assoc]
    rw [sum_comm (f:=fun k l => M.v j k * (q k * (a k l * Y i l)))]

end Move

theorem direct (hf : Full b)
    (inside : (∀ i, 0 ≤ b 0 i ∧ b 0 i ≤ 1) ∨
      (∀ i, 0 ≤ b 0 i ∧ 0 ≤ b 1 i ∧ b 0 i+b 1 i ≤ 2)) : solved b := by
  have free : Full ![b 0,b 1] := by
    intro c w eq
    obtain ⟨hc,hw⟩ := hf c ![w 0,w 1,0] (fun i => by
      simpa [Fin.sum_univ_succ] using eq i)
    exact ⟨hc,fun l => by fin_cases l; exact hw 0; exact hw 1⟩
  have ho : HollowImage ![b 0,b 1] := by
    rcases inside with strip|tri
    · intro θ pos total p avg
      have ax : ∑ i, θ i * (b 0 i : ℝ) = p 0 := avg 0
      have nz (c : ℤ) : ∃ i, b 0 i ≠ c := by
        by_contra! h
        have := (hf (-c) ![1,0,0] (fun i => by simp [Fin.sum_univ_succ,h])).2 0
        contradiction
      obtain ⟨i,hi⟩ := nz 0
      obtain ⟨j,hj⟩ := nz 1
      have h0 : 0 < (p 0 : ℝ) := by
        rw [← ax]
        exact sum_pos' (fun t _ => mul_nonneg (pos t).le (by exact_mod_cast (strip t).1))
          ⟨i,mem_univ _,mul_pos (pos i) (by exact_mod_cast (lt_of_le_of_ne (strip i).1 hi.symm))⟩
      have h1 : (p 0 : ℝ) < 1 := by
        rw [← ax,← total]
        apply sum_lt_sum (fun t _ => mul_le_of_le_one_right (pos t).le (by exact_mod_cast (strip t).2))
        exact ⟨j,mem_univ _,mul_lt_of_lt_one_right (pos j)
          (by exact_mod_cast lt_of_le_of_ne (strip j).2 hj)⟩
      have : 0 < p 0 := by exact_mod_cast h0
      have : p 0 < 1 := by exact_mod_cast h1
      omega
    · exact doubled_hollow _ _ free tri
  refine Or.inl ⟨_,free,ho,fun j => ?_⟩
  fin_cases j
  · exact ⟨0,![1,0,0],fun i => by simp [Fin.sum_univ_succ]⟩
  · exact ⟨0,![0,1,0],fun i => by simp [Fin.sum_univ_succ]⟩

assert_kernel_only Move.full
assert_kernel_only Move.pull
assert_kernel_only direct
end Zakharov.Slice
