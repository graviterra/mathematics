import TetraStereo.Combinatorics.GeoRestrictLift
import TetraStereo.Combinatorics.GeoPlaneException

/-!
# Only the balanced split survives on a thin side under the dimension-three cap

No classification of the three-dimensional maximizing configurations
is needed here. The upper bound L(3) ≤ 9 is an explicit premise.
-/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 2} {I : Support (Fin n)} {x : Row (Fin n)}

theorem inc_count (I : Support (Fin n)) (x : Row (Fin n)) (t : ℤ) :
    #(univ.filter fun i => x (inc I i) = t) = level I x t := by
  unfold level
  rw [mass_filter]
  apply card_bij (fun i _ => inc I i)
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,inc_mem _ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => (inc I).injective h
  · intro j hj
    obtain ⟨hm,he⟩ := (mem_filter.mp hj).2
    exact ⟨Fintype.equivFin (Subtype I) ⟨j,hm⟩,mem_filter.mpr
      ⟨mem_univ _,by simpa only [inc_equiv] using he⟩,inc_equiv I j hm⟩

theorem Thin.rank (s : Thin B I x) : Nonempty (Base (f.subfamily (inc I)) 2) := by
  obtain ⟨a,m,t,ha,hm,ht,h0,h1,h2⟩ := s.levels
  obtain ⟨r,hr,ng⟩ := s.first
  exact f.rank_two_patch B.b I x r s.linear s.mem hr ng s.missing
    ⟨a,m,t,ha,hm,ht,by omega,by omega⟩

theorem Thin.exact (s : Thin B I x) (cap : L 3 ≤ 9) :
    n = 43 ∧ level I x 0 = 5 ∧ level I x 1 = 8 ∧ level I x 2 = 5 ∧ mass I = 18 ∧
      ∃ r, f.data I r ∧ (∀ k, I k → r k = 0 ∨ r k = 1) ∧
      ∀ t : ℤ, t = 0 ∨ t = 1 → level I r t = 9 ∧
        ∃ i j, I i ∧ I j ∧ r i = t ∧ r j = t ∧ x i ≠ x j := by
  obtain ⟨g,hg⟩ := s.compressed
  obtain ⟨P⟩ := s.rank
  obtain ⟨R⟩ := P.transfer hg
  let X := fun i => x (inc I i)
  have hx : g.Global X := (hg _).mpr ((f.patch_global I x).mpr
    (restrict s.mem fun _ _ => trivial))
  have range (i) : 0 ≤ X i ∧ X i ≤ 2 := s.range _ (inc_mem I i)
  have flip (t : ℤ) : #(univ.filter fun i => X i = t) = level I x t := inc_count I x t
  have le : mass I ≤ 18 := by
    obtain ⟨r,hr,i,j,ne,two⟩ := R.bands_of_mass (e:=2) stable_two hx range
      (fun t h0 h2 => by rw [flip,L_two]; exact s.heavy cap t h0 h2)
    exact (g.two_levels stable_three hr ne two).trans
      ((Nat.mul_le_mul_left 2 cap).trans (by decide))
  obtain ⟨hn,h0,h1,h2⟩ := (s.counts cap).resolve_left (by omega)
  obtain ⟨z,hz,hb,hs⟩ := R.exception hx range ((flip 0).trans h0)
    ((flip 1).trans h1) ((flip 2).trans h2) cap
  have size : mass I = 18 := by
    have hh := (hs 0 (Or.inl rfl)).1
    have hh' := (hs 1 (Or.inr rfl)).1
    have split : #(univ.filter fun i => z i = 0) + #(univ.filter fun i => z i = 1) =
        mass I := by
      have eql (i) : (if z i = 0 then 1 else 0) + (if z i = 1 then 1 else 0) = (1:ℕ) := by
        rcases hb i with h|h <;> simp [h]
      have H := sum_congr (s₁:=univ) rfl (fun i _ => eql i)
      simpa [sum_add_distrib,sum_boole] using H
    omega
  obtain ⟨r,hr,e⟩ := f.patch_extend I ((hg _).mp hz)
  refine ⟨hn,h0,h1,h2,size,r,hr,?_,?_⟩
  · intro k hk
    have eq := e (Fintype.equivFin (Subtype I) ⟨k,hk⟩)
    rw [inc_equiv] at eq
    rw [eq]
    exact hb _
  · intro t ht
    obtain ⟨eq,i,j,hi,hj,ne⟩ := hs t ht
    rw [← inc_count]
    simp only [e]
    exact ⟨eq,inc I i,inc I j,inc_mem _ _,inc_mem _ _,(e i).trans hi,(e j).trans hj,ne⟩

assert_kernel_only inc_count
assert_kernel_only Thin.rank
assert_kernel_only Thin.exact
end Zakharov.Family
