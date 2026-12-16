import TetraStereo.Combinatorics.ShortLastSix
import TetraStereo.Combinatorics.ShortKernelNine

/-!
# A bounded affine basis on each three-site patch of a uniform lift

The selected nine labels have the original two transverse coordinates
and a ternary coordinate recording the position on the line.
-/
namespace Zakharov.Last
open Cover Family Ten Finset
open scoped Classical

theorem patch {p : ℕ} [Fact p.Prime] (hp : 2^1048576 < p) (C : ChartLift p 48)
    (a m z : Ten.Point) (ne : a ≠ m ∧ a ≠ z ∧ m ≠ z) (mid : ∀ j, a j + z j = 2 * m j)
    (pa : pop C.Y a = 3) (pm : pop C.Y m = 3) (pz : pop C.Y z = 3) :
    ∃ f : Fin 9 ↪ Fin 48, ∃ W : Fin 9 → Fin 3 → ZMod p,
      (∀ i, C.Y i = a ∨ C.Y i = m ∨ C.Y i = z → ∃ k, f k = i) ∧
      (∀ k j, C.Y (f k) j = m j + (z j-m j) *
        ((if C.Y (f k) = z then 1 else 0) - (if C.Y (f k) = a then 1 else 0))) ∧
      (∀ k, W k = Fin.cons (((if C.Y (f k) = z then 1 else 0) -
        (if C.Y (f k) = a then 1 else 0) : ℤ) : ZMod p) (C.Z (f k))) ∧
      (∃ A : Matrix (Fin 4) (Fin 9) ℤ, (∀ i j, (A i j).natAbs ≤ 2^297) ∧
        LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row ∧
        Submodule.span (ZMod p) (Set.range (A.map (Int.castRingHom (ZMod p))).row) =
          LinearMap.range (ShortDimension.ev W)) := by
  let S := univ.filter fun i => C.Y i = a ∨ C.Y i = m ∨ C.Y i = z
  let v : Row (Fin 48) := fun i => (if C.Y i = z then 1 else 0) - (if C.Y i = a then 1 else 0)
  have size : #S = 9 := by
    have eq (i : Fin 48) : (if C.Y i = a ∨ C.Y i = m ∨ C.Y i = z then 1 else 0 : ℕ) =
        (if C.Y i = a then 1 else 0) + (if C.Y i = m then 1 else 0) + (if C.Y i = z then 1 else 0) := by
      by_cases ha : C.Y i = a
      · simp [ha,ne.1,ne.2.1]
      by_cases hm : C.Y i = m
      · simp [hm,ne.1.symm,ne.2.2]
      simp [ha,hm]
    have length : #S = pop C.Y a + pop C.Y m + pop C.Y z := by
      simpa only [S,pop,sum_add_distrib,sum_boole,Nat.cast_id] using
        sum_congr (s₁:=univ) rfl (fun i _ => eq i)
    rw [length,pa,pm,pz]
  have param (i) (hi : i ∈ S) (j) : C.Y i j = m j + (z j - m j) * v i := by
    have := mid j
    rcases (mem_filter.mp hi).2 with hi|hi|hi
    · simp [v,hi,ne.2.1]; omega
    · simp [v,hi,ne.1.symm,ne.2.2]
    · simp [v,hi,ne.2.1.symm]
  let g : Fin 9 ≃ ↥S := (finCongr size.symm).trans S.equivFin.symm
  let f : Fin 9 ↪ Fin 48 := ⟨fun k => (g k).val,fun _ _ h => g.injective (Subtype.ext h)⟩
  have mem (k) : f k ∈ S := (g k).property
  let W : Fin 9 → Fin 3 → ZMod p := fun k => Fin.cons (v (f k) : ZMod p) (C.Z (f k))
  refine ⟨f,W,?_,fun k => param _ (mem k),fun _ => rfl,?_⟩
  · intro i hi
    let t : ↥S := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact ⟨g.symm t,congrArg Subtype.val (g.apply_symm_apply t)⟩
  apply nine_basis hp (X:=W) (C.line_hollow S g v m z param) (fun k => v (f k))
  · exact ⟨0,fun j => if j = 0 then 1 else 0,fun k => by simp [W]⟩
  · intro k
    unfold v
    split_ifs <;> decide
  intro c
  let T := univ.filter fun k => v (f k) = c
  by_cases ht : T.Nonempty
  · obtain ⟨k,hk⟩ := ht
    have sub : T.map f ⊆ univ.filter fun i => C.Y i = C.Y (f k) := by
      intro i hi
      obtain ⟨l,hl,rfl⟩ := mem_map.mp hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      funext j
      rw [param _ (mem l),param _ (mem k),(mem_filter.mp hl).2,(mem_filter.mp hk).2]
    have eq : pop C.Y (C.Y (f k)) = 3 := by
      rcases (mem_filter.mp (mem k)).2 with h|h|h
      · rwa [h]
      · rwa [h]
      · rwa [h]
    change T.card ≤ 3
    rw [← card_map (f:=f)]
    exact (card_le_card sub).trans eq.le
  · change T.card ≤ 3
    simp [not_nonempty_iff_eq_empty.mp ht]

assert_kernel_only patch
#print axioms Zakharov.Last.patch
end Zakharov.Last
