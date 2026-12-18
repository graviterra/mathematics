import TetraStereo.Combinatorics.GeoHalfPlane

/-!
# A bounded projection of a hollow integral array with nine distinct sites

Apply the half-lattice theorem along a parity segment. A strip gives a
width at most two. The four compact cases fit the same horizontal box.
-/
namespace Zakharov.Slice
open Family Finset Ten
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

def Move.lift (M : Move) : Move :=
  M.stack { shear (-M.a 0 2) (-M.a 1 2) with
    t := ![M.t 0 + 2*M.a 0 2,M.t 1 + 2*M.a 1 2,0] }

theorem Move.lift_ok (M : Move) (ok : M.ok) : M.lift.ok :=
  M.stack_ok _ ok (shear_ok (-M.a 0 2) (-M.a 1 2))

theorem Move.lift_eq (M : Move) (h : ∀ p, M.apply p 2 = p 2) (p : Point) :
    M.lift.apply p 0 = M.twice (p 0) (p 1) 0 ∧
    M.lift.apply p 1 = M.twice (p 0) (p 1) 1 := by
  unfold lift
  rw [stack_apply,stack_apply]
  constructor <;>
    simp [shear,twice,apply,Fin.sum_univ_succ] <;>
    have e := h p <;>
    simp [apply,Fin.sum_univ_succ] at e
  · linear_combination -M.a 0 2 * e
  · linear_combination -M.a 1 2 * e

def exchange (c : ℤ) : Move :=
  ⟨![![0,0,1],![0,1,0],![1,0,0]],![0,0,c],![![0,0,1],![0,1,0],![1,0,0]]⟩

theorem first_strip (hf : Full b) (ho : HollowImage b)
    (hs : ∀ i, 0 ≤ b 0 i ∧ b 0 i ≤ 2) : solved b := by
  apply cover_three_layers hf ho
  by_cases low : ∃ i, b 0 i = 0
  · by_cases high : ∃ i, b 0 i = 2
    · obtain ⟨i,hi⟩ := low
      obtain ⟨j,hj⟩ := high
      have e (a) : (exchange 0).rows b 2 a = b 0 a := by
        simp [Move.rows,Move.apply,exchange,Fin.sum_univ_succ]
      exact Or.inr ⟨exchange 0,by decide +kernel,fun a => by rw [e]; exact hs a,
        i,j,(e i).trans hi,(e j).trans hj⟩
    · left
      exact ⟨shear 0 0,shear_ok 0 0,fun i => by
        have := hs i
        have ne : b 0 i ≠ 2 := fun e => high ⟨i,e⟩
        simp [Move.rows,Move.apply,shear,Fin.sum_univ_succ]
        omega⟩
  · left
    exact ⟨{ shear 0 0 with t := ![-1,0,0]},shear_ok 0 0,fun i => by
      have := hs i
      have ne : b 0 i ≠ 0 := fun e => low ⟨i,e⟩
      simp [Move.rows,Move.apply,shear,Fin.sum_univ_succ]
      omega⟩

def InPlane (b : Fin 3 → Row (Fin m)) :=
  ∀ i, (-2 ≤ b 0 i ∧ b 0 i ≤ 4) ∧ (-2 ≤ b 1 i ∧ b 1 i ≤ 4)

theorem compact_box (k : Kind) (ne : k ≠ .strip) {x y : ℤ} (h : accept k x y) :
    (-2 ≤ x ∧ x ≤ 4) ∧ (-2 ≤ y ∧ y ≤ 4) := by
  cases k with
  | strip => contradiction
  | triangle => simp only [accept] at h; omega
  | compact t ht =>
    rcases ht with rfl|rfl|rfl <;> norm_num [accept,shape] at h <;> omega

theorem plane_or_solved (hf : Full b) (ho : HollowImage b)
    (count : 8 < (univ.image (fun i l => b l i)).card) :
    solved b ∨ ∃ M : Move, M.ok ∧ InPlane (M.rows b) := by
  obtain ⟨M,inv,full,hollow,_⟩ := tall_section hf ho count
  obtain ⟨N,ok,z,k,hk⟩ := half_plane _ full hollow
  let T := M.stack N.lift
  have okT : T.ok := M.stack_ok _ inv (N.lift_ok ok)
  have inside (i) : accept k (T.rows b 0 i) (T.rows b 1 i) := by
    have eq := N.lift_eq z (M.apply (fun j => b j i))
    simp only [T,Move.rows,Move.stack_apply,eq.1,eq.2]
    exact hk i
  by_cases e : k = .strip
  · subst k
    exact Or.inl (T.pull okT (first_strip (T.full okT hf) (T.hollow okT ho) inside))
  · exact Or.inr ⟨T,okT,fun i => compact_box k e (inside i)⟩

assert_kernel_only first_strip
assert_kernel_only plane_or_solved
end Zakharov.Slice
