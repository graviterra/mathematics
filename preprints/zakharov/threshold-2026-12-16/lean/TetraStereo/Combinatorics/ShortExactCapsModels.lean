import TetraStereo.Combinatorics.ShortExactCapsDouble
import TetraStereo.Combinatorics.GeoPyramid

/-!
# The two surviving spatial charts at a common pair of primes

The weighted spatial covers leave the double tetrahedron, the
simplex of side three, and the pyramid of height two. The line
congruence excludes the first and fixes all three layer sizes of
the last, using the same auxiliary prime throughout.
-/
namespace Zakharov.Transport
open Short Last Finset Ten Cover EmptySimplexPacking
open scoped Classical

variable {p q m : ℕ} {K : Type} [Field K] [Finite K]
    [Fact p.Prime] [Algebra (ZMod p) K] [Fact q.Prime]
    {X : Fin m → Fin 5 → K} {Y : Fin m → Fin 5 → ZMod q}

theorem joint_spatial_models (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (lo : 42 < m) (large : 2 * L 4 < m)
    (hx : Readout p X) (hy : Hollow q Y) (tr : RowsTransfer X Y)
    {A : Matrix (Fin (3+1)) (Fin m) ℤ} (hr : Root X A)
    {b : Fin 3 → Row (Fin m)} (hg : Flats b)
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    (hc : Covered (fun i l => b l i)) :
    ∃ P : Configuration (Fin m) 3, ∃ Z : Fin m → Fin 2 → K, ∃ W : Fin m → Fin 2 → ZMod q,
      ((∀ i, P i ∈ model7) ∨ (∀ i, P i ∈ model9)) ∧
      (∀ i j, (P i j).natAbs ≤ 4) ∧ Flats (fun j i => P i j) ∧
      Readout p (Plane.point (reduce p P) Z) ∧ Hollow q (Plane.point (reduce q P) W) ∧
      RowsTransfer (Plane.point (reduce p P) Z) (Plane.point (reduce q P) W) := by
  obtain ⟨P,mem,pull⟩ : ∃ P : Configuration (Fin m) 3,
      ((∀ i, P i ∈ model2) ∨ (∀ i, P i ∈ model7) ∨ (∀ i, P i ∈ model9)) ∧
      ∀ j, Generated P (fun _ => True) (b j) := by
    rcases spatial_window hg hc large lo with ⟨⟨P,h,g⟩,_⟩|⟨⟨P,h,g⟩,_⟩|⟨⟨P,h,g⟩,_⟩
    · exact ⟨P,.inl h,g⟩
    · exact ⟨P,.inr (.inl h),g⟩
    · exact ⟨P,.inr (.inr h),g⟩
  have bd : ∀ i j, (P i j).natAbs ≤ 4 := by
    have small : (model2 ++ model7 ++ model9).all
        (fun a => decide (∀ j, (a j).natAbs ≤ 4)) = true := by decide +kernel
    intro i
    apply of_decide_eq_true (List.all_eq_true.mp small (P i) ?_)
    simp only [List.mem_append]
    rcases mem with h|h|h
    · exact .inl (.inl (h i))
    · exact .inl (.inr (h i))
    · exact .inr (h i)
  have root := model_root hp hr gen pull (fun i j => (bd i j).trans (by decide))
  obtain ⟨Z,W,fl,read,hol,transfer⟩ := joint_model hp hq hx hy tr root
  rcases mem with h|h
  · exact (lo.not_ge (model_two hq fl hol h)).elim
  · exact ⟨P,Z,W,h,bd,fl,read,hol,transfer⟩

variable {P : Configuration (Fin m) 3} {W : Fin m → Fin 2 → ZMod q}

theorem model_nine (hq : 2^1048576 < q) (lo : 42 < m) (large : 2 * L 4 < m)
    (hg : Flats (fun j i => P i j)) (hu : Hollow q (Plane.point (reduce q P) W))
    (mem : ∀ i, P i ∈ model9) :
    m = 43 ∧ L 4 = 21 ∧ bottom P = 21 ∧
    middle (fun j => pop P (site10 j)) = 18 ∧ pop P (site10 2) = 4 ∧
    Occupied (fun j => pop P (site10 j)) := by
  have hb : bottom P ≤ L 4 := by
    refine hg (r:=2) (by decide) _ ![fun i => P i 0, fun i => P i 1] (fun j => ?_)
    refine ⟨1,0,one_ne_zero,![if j = 0 then 1 else 0, if j = 1 then 1 else 0],
      fun i hi => ?_⟩
    fin_cases j <;> simp [Fin.sum_univ_succ,(mem_filter.mp hi).2]
  let w := fun j => pop P (site10 j)
  have tri : Counts.Triangle (w 1) (w 6) (w 16) (w 12) (w 10) (w 4) :=
    ⟨model_pop hg _,model_pop hg _,model_pop hg _,model_pop hg _,model_pop hg _,model_pop hg _,
      midpoint hq hu (site10 6) (site10 12) (site10 16) (by decide +kernel) (by decide +kernel),
      midpoint hq hu (site10 16) (site10 10) (site10 1) (by decide +kernel) (by decide +kernel),
      midpoint hq hu (site10 1) (site10 4) (site10 6) (by decide +kernel) (by decide +kernel)⟩
  have eq : bottom P + (w 1+w 6+w 16+w 4+w 10+w 12) + w 2 = m := count10 mem
  have total : m = bottom P + (w 1+w 6+w 16+w 12+w 10+w 4) + w 2 := by
    exact eq.symm.trans (by ac_rfl)
  obtain ⟨size,l,bot,apex,mid,a,b,c,x,y,z⟩ :=
    Counts.model10 lo large total hb (model_pop hg (site10 2)) tri
  refine ⟨size,l,bot,?_,apex,a,b,c,z,y,x⟩
  change w 1+w 6+w 16+w 4+w 10+w 12 = 18
  exact Eq.trans (by ac_rfl) mid

assert_kernel_only joint_spatial_models
assert_kernel_only model_nine
#print axioms Zakharov.Transport.joint_spatial_models
#print axioms Zakharov.Transport.model_nine
end Zakharov.Transport
