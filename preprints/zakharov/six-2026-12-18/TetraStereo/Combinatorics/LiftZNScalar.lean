import TetraStereo.Combinatorics.LiftZNRows
import TetraStereo.Combinatorics.LiftZNAnchor

namespace Zakharov.Family.LiftZ.Nineteen
open Eight Ten Face
variable {a b c d : I}

set_option maxHeartbeats 1600000 in
theorem eligible_row {Y : Record} {q : Q} {r : Row (Fin 19)} (hd : Distinct a b c d)
    (mem : ∀ i, Y i ∈ model7) {k : ℕ} (memk : k ∈ codes) (hu : freq Y a b c d = unpack raw k)
    (matchr : Matches Y (atoms a b c d) q r)
    (nonconst : ¬ ∀ i, r i = r 0) (rg : ∀ i, 0 ≤ r i ∧ r i ≤ 3)
    (rgq : 0 ≤ q.1 ∧ q.1 ≤ 3 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 3 ∧
      0 ≤ q.2.2.1 ∧ q.2.2.1 ≤ 3 ∧ 0 ≤ q.2.2.2 ∧ q.2.2.2 ≤ 3) :
    q ∈ eligible ∧ presence (unpack raw k) &&& forbidden q sites = 0 := by
  have ne : ¬ (q.1=q.2.1 ∧ q.1=q.2.2.1 ∧ q.1=q.2.2.2) := by
    rintro ⟨h1,h2,h3⟩
    have same (i) : r i = q.1 := by
      obtain ⟨u,us,ui⟩ := witness hd (mem i)
      rw [matchr u us i ui]
      have c := coordinates hd us
      unfold correct at c
      have s := (of_decide_eq_true c).1
      simp only [dot,mul_one,← h1,← h2,← h3] at s ⊢
      linear_combination q.1 * s
    exact nonconst fun i => (same i).trans (same 0).symm
  have ok : (freq Y a b c d).all (fun p => p.1 == 0 || decide (0 ≤ dot p.2 q ∧ dot p.2 q ≤ 3)) := by
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp ht
    by_cases yes : ∃ i, Y i = u.1
    · obtain ⟨i,hi⟩ := yes
      rw [Bool.or_eq_true]
      right
      exact decide_eq_true (by simpa only [← matchr u h i hi] using rg i)
    · push Not at yes
      simp [wt,Eight.hit,yes]
  rw [hu] at ok
  have safe : presence (unpack raw k) &&& forbidden q sites = 0 := admissible _ _ ok
  let w : Fin 4 := ⟨q.1.toNat,by omega⟩
  let x : Fin 4 := ⟨q.2.1.toNat,by omega⟩
  let y : Fin 4 := ⟨q.2.2.1.toNat,by omega⟩
  let z : Fin 4 := ⟨q.2.2.2.toNat,by omega⟩
  have ne' : ¬ (w=x ∧ w=y ∧ w=z) := by
    simp only [Fin.ext_iff,w,x,y,z]
    omega
  have e : ((w.val,x.val,y.val,z.val) : Q) = q :=
    Prod.ext (by dsimp [w]; omega) (Prod.ext (by dsimp [x]; omega)
      (Prod.ext (by dsimp [y]; omega) (by dsimp [z]; omega)))
  have v := possible memk w x y z ne'
  rw [e] at v
  exact ⟨v safe,safe⟩

assert_kernel_only eligible_row
end Zakharov.Family.LiftZ.Nineteen
