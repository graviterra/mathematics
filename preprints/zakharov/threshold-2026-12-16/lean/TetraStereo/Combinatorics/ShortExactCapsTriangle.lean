import TetraStereo.Combinatorics.ShortExactCapsFrame
import TetraStereo.Combinatorics.ShortExactTrioSums

/-!
# A common triangular frame for the local and hollow arrays

The three corners guarantee that the two coordinates are independent
in each of the two fields. Every level of the three distinguished
directions has at most L(4) labels. Each site has at most nine.
-/
namespace Zakharov.Transport
open Short Last Finset Family Family.Plane
open scoped Classical
variable {m p q : ℕ} {K : Type} [Field K] {B : Configuration (Fin m) 2}

def PlaneCaps (B : Configuration (Fin m) 2) : Prop :=
  let x := fun i => B i 0
  let y := fun i => B i 1
  Triangle x y ∧ (∀ a b, pop x y a b ≤ 9) ∧
    #(univ.filter fun i => x i = 0) ≤ L 4 ∧
    #(univ.filter fun i => y i = 0) ≤ L 4 ∧
    #(univ.filter fun i => x i + y i = 2) ≤ L 4

variable [Fact p.Prime] [Algebra (ZMod p) K] [Fact q.Prime]

private theorem nz_prime (hq : 2^1048576 < q) : (2:ZMod q) ≠ 0 := by
  have hlarge : 2 < q := lt_of_le_of_lt (by decide : 2 ≤ (2:ℕ)^2)
    ((small_cost_prime_bound (by decide : 2 ≤ 1048576)).trans_lt hq)
  intro he
  have e : ((2:ℕ) : ZMod q) = 0 := by simpa using he
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hlarge) ((ZMod.natCast_eq_zero_iff _ _).mp e)

theorem triangle_free (nz : (2:K) ≠ 0)
    (tri : Triangle (fun i => B i 0) (fun i => B i 1)) (c : K) (a : Fin 2 → K)
    (e : ∀ i, c + ∑ j, a j * (B i j : K) = 0) : c = 0 ∧ ∀ j, a j = 0 := by
  obtain ⟨i,ix,iy⟩ := tri.2.1
  obtain ⟨j,jx,jy⟩ := tri.2.2.1
  obtain ⟨l,lx,ly⟩ := tri.2.2.2
  have hc : c = 0 := by simpa [Fin.sum_univ_two,ix,iy] using e i
  refine ⟨hc,fun k => ?_⟩
  fin_cases k
  · simpa [Fin.sum_univ_two,hc,jx,jy,nz] using e j
  · simpa [Fin.sum_univ_two,hc,lx,ly,nz] using e l

theorem plane_caps (hq : 2^1048576 < q) {Y : Fin m → Fin 5 → ZMod q}
    (hy : EmptySimplexPacking.Hollow q Y)
    (tri : Triangle (fun i => B i 0) (fun i => B i 1))
    (af : ∀ j, Short.affine Y (fun i => B i j)) : PlaneCaps B := by
  obtain ⟨i,ix,iy⟩ := tri.2.1
  obtain ⟨j,jx,jy⟩ := tri.2.2.1
  obtain ⟨l,lx,ly⟩ := tri.2.2.2
  have nz := (nz_prime hq).symm
  have side (r : Row (Fin m)) (hr : Short.affine Y r)
      (a b : Fin m) (ea : r a = 0) (eb : r b = 2) (u : ℤ) :
      #(univ.filter fun i => r i = u) ≤ L 4 := by
    rw [← Last.four hq]
    exact level_prime (d:=4) hy hr (i:=a) (j:=b)
      (by simpa [ea,eb] using nz) _ u (fun _ hv => (mem_filter.mp hv).2)
  refine ⟨tri,?_,side _ (af 0) i j ix jx 0,side _ (af 1) i l iy ly 0,?_⟩
  · intro a b
    rw [← Last.three hq]
    refine fiber_prime (k:=2) (d:=3) hy (fun j i => B i j) af (triangle_free nz.symm tri)
      _ ![a,b] ?_
    intro i hi k
    obtain ⟨e,f⟩ := (mem_filter.mp hi).2
    fin_cases k
    · exact e
    · exact f
  · apply side _ _ i j (by simp [ix,iy]) (by simp [jx,jy])
    obtain ⟨c,u,hu⟩ := af 0
    obtain ⟨d,v,hv⟩ := af 1
    refine ⟨c+d,fun k => u k + v k,fun k => ?_⟩
    simp only [Int.cast_add,hu,hv,add_mul,sum_add_distrib]
    ac_rfl

theorem triangle_chart [Finite K] (hp : 2^1048576 < p)
    {X : Fin m → Fin 5 → K} (tri : Triangle (fun i => B i 0) (fun i => B i 1))
    (af : ∀ j, Short.affine X (fun i => B i j)) :
    ∃ Z : Fin m → Fin 3 → K, Carries X (Trio.point (reduce p B) Z) ∧
      Carries (Trio.point (reduce p B) Z) X := by
  have nz : (2:K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap (ZMod p) K)
      (algebraMap (ZMod p) K).injective).mpr (nz_prime hp)
  obtain ⟨Z,h⟩ := exact_chart (t:=2) (d:=3) X (fun j i => (B i j : K))
    af (triangle_free nz tri)
  have eq : Trio.point (reduce p B) Z = fun i => Fin.append (fun j => (B i j : K)) (Z i) := by
    funext i
    simp only [Trio.point, reduce, map_intCast]
  exact ⟨Z,by rw [eq]; exact h⟩

def JointPlane (p q m : ℕ) [Fact p.Prime] [Fact q.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] : Prop :=
  ∃ B : Configuration (Fin m) 2, ∃ Z : Fin m → Fin 3 → K, ∃ W : Fin m → Fin 3 → ZMod q,
    PlaneCaps B ∧ Readout p (Trio.point (reduce p B) Z) ∧
    EmptySimplexPacking.Hollow q (Trio.point (reduce q B) W) ∧
    RowsTransfer (Trio.point (reduce p B) Z) (Trio.point (reduce q B) W)

theorem plane_of_triangle [Finite K] (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    {X : Fin m → Fin 5 → K} {Y : Fin m → Fin 5 → ZMod q}
    (hx : Readout p X) (hy : EmptySimplexPacking.Hollow q Y) (tr : RowsTransfer X Y)
    (tri : Triangle (fun i => B i 0) (fun i => B i 1))
    (af : ∀ j, Short.affine X (fun i => B i j)) : JointPlane p q m K := by
  have aq (j) : Short.affine Y (fun i => B i j) := by
    refine tr _ id _ (fun i => le_trans (b:=2) ?_ (by decide +kernel)) (af j)
    have hi := tri.1 i
    clear hp hq
    dsimp only at hi
    fin_cases j
    · change (B i 0).natAbs ≤ 2
      omega
    · change (B i 1).natAbs ≤ 2
      omega
  obtain ⟨Z,hz,ez⟩ := triangle_chart hp tri af
  obtain ⟨W,hw,_⟩ := triangle_chart hq tri aq
  refine ⟨B,Z,W,plane_caps hq hy tri aq,hx.enlarge hz,
    Carries.hollow (f:=Function.Embedding.refl _) hw hy,?_⟩
  exact fun H _ f r hb hr => hw.affine (tr H f r hb (ez.affine hr))

assert_kernel_only triangle_free
assert_kernel_only plane_caps
assert_kernel_only triangle_chart
assert_kernel_only plane_of_triangle
end Zakharov.Transport
