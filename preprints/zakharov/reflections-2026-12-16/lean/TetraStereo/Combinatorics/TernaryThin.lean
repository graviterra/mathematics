import TetraStereo.Combinatorics.TernaryBank

/-! # A short minimal intersection still has two fresh residues -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}
variable {p : ι → ι} {i j : ι} {S : Finset ι}

structure Thin (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α) (C : Finset α) : Prop where
  gv : ∀ i, good (v i)
  hu : UnitConfig v
  cl : Steps v good pat
  base : Bottom good pat C
  cap : (labels v pat C).card ≤ 4
  small : (total v good pat C).card < (labels v pat C).card

theorem Thin.off (t : Thin v good pat C) (e : (labels v pat C).card = 4) : Apart v pat C :=
  unit_apart t.hu (by omega)

theorem Thin.unique (t : Thin v good pat C) (gx : good x) (gy : good y) (ex : pat x = C)
    (e : point 3 x = point 3 y) : x = y :=
  isolated t.cl t.gv t.small t.cap t.off gx gy ex
    (t.base.contains gy (mem_pool.mpr ⟨_,gx,ex,e⟩)) e

theorem Thin.two (t : Thin v good pat C) : 2 ≤ (fresh v good pat C).card := by
  obtain ⟨a,b,ha,hb,ne⟩ := t.base.1.insides t.cl
  have sub (z) (hz : Inside v good pat C z) : point 3 z ∈ fresh v good pat C := by
    refine mem_sdiff.mpr ⟨mem_pool.mpr ⟨_,hz.1,hz.2.1,rfl⟩,?_⟩
    intro m
    obtain ⟨k,_,e⟩ := mem_image.mp m
    exact hz.2.2 k (t.unique hz.1 (t.gv k) hz.2.1 e.symm)
  have diff : point 3 a ≠ point 3 b := fun e => ne (t.unique ha.1 hb.1 ha.2.1 e)
  have pair : {point 3 a,point 3 b} ⊆ fresh v good pat C :=
    insert_subset_iff.mpr ⟨sub a ha,singleton_subset_iff.mpr (sub b hb)⟩
  simpa [diff] using card_le_card pair

theorem Thin.budget (t : Thin v good pat C) (hp : Rooted v p) :
    (kids v pat p C).card ≤ 3 := by
  have b := hp.budget pat C
  have pos : 0 < ((labels v pat C).image (old v)).card :=
    card_pos.mpr ((card_pos.mp (Nat.zero_le _ |>.trans_lt t.small)).image _)
  have c := t.cap
  omega

theorem Thin.exact (t : Thin v good pat C) (hp : Rooted v p) (inj : Function.Injective v)
    (ki : p i ≠ i) (kj : p j ≠ j) (ei : edge v pat p i = C) (ej : edge v pat p j = C) :
    i = j := by
  obtain ⟨_,_,a,b,two⟩ := shortage t.cl t.gv t.small t.cap t.off t.base.1
  let out (u w : Pt) : Pt := fun k => 2 * u k - w k
  have classify (k) (nk : p k ≠ k) (ek : edge v pat p k = C) :
      (v k = out a b ∧ v (p k) = out b a) ∨ (v k = out b a ∧ v (p k) = out a b) := by
    obtain ⟨s,gs,ps,ts,ns⟩ := t.cl (t.gv k) (t.gv _) (inj.ne nk.symm) (hp k).2.symm
    obtain ⟨u,gu,pu,tu,nu⟩ := t.cl (t.gv _) (t.gv k) (inj.ne nk) (hp k).2
    rw [inter_comm] at pu
    have e : v k = out u s := by
      funext l;unfold out;have := ts l;have := tu l;omega
    have f : v (p k) = out s u := by
      funext l;unfold out;have := ts l;have := tu l;omega
    have n := ts.different tu (inj.ne nk.symm)
    rw [e,f]
    rcases two s ⟨gs,ps.trans ek,ns⟩ with rfl | rfl <;>
      rcases two u ⟨gu,pu.trans ek,nu⟩ with rfl | rfl <;> simp_all only [ne_eq,not_true_eq_false,
        true_and,or_true,true_or]
  have nr : v i ≠ v (p j) := inj.ne fun h => ki (by rw [h,(hp j).1])
  rcases classify i ki ei with ⟨f,_⟩|⟨f,_⟩ <;> rcases classify j kj ej with ⟨g,l⟩|⟨g,l⟩
  · exact inj (f.trans g.symm)
  · exact (nr (f.trans l.symm)).elim
  · exact (nr (f.trans l.symm)).elim
  · exact inj (f.trans g.symm)

assert_kernel_only Thin.unique
assert_kernel_only Thin.two
assert_kernel_only Thin.budget
assert_kernel_only Thin.exact
end Zakharov.Lattice.Ternary
