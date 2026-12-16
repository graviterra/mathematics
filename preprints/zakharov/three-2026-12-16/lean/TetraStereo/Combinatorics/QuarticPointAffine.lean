import TetraStereo.Combinatorics.QuarticPointPair

/-! # Affine readings that remove a pair of off-target points -/
namespace Zakharov.Lattice
open EmptySimplex.Contraction EmptySimplexPacking Finset
variable {ι : Type} {p d : ℕ} [Fact p.Prime]
  {v : ι → Space p d} {i : ι}

namespace PointInterpolation

/-- The line through the target i and x. When x = i the set reduces to {i}
for injective v. -/
def line (v : ι → Space p d) (i x y : ι) : Prop :=
  ∃ a : ZMod p, ∀ j, v y j - v i j = a * (v x j - v i j)

theorem common (inj : Function.Injective v) (a b c : ι) (ne : c ≠ i)
    (ha : line v i a c) (hb : line v i b c) : line v i a b := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  have nz : s ≠ 0 := by
    intro e
    apply ne
    apply inj
    funext j
    exact sub_eq_zero.mp (by rw [hs,e,zero_mul])
  refine ⟨r/s, fun j => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff nz,mul_comm,← hs,hr]

/-- A single affine reading vanishes on the selected point or pair and
is nonzero at the target. The two-coordinate minor is valid in any
characteristic, including two. -/
theorem separate (inj : Function.Injective v) (x y : ι) (hy : y ≠ i)
    (pair : x = y ∨ ¬line v i y x) :
    ∃ (j k : Fin d) (a b : ZMod p),
      a * (v y j - v x j) - b * (v y k - v x k) = 0 ∧
      a * (v i j - v x j) - b * (v i k - v x k) ≠ 0 := by
  obtain ⟨j,nj⟩ := Function.ne_iff.mp (inj.ne hy)
  rcases pair with rfl | col
  · exact ⟨j,j,1,0,by simp,by simpa using (sub_ne_zero.mpr nj.symm)⟩
  have off : ¬∀ k, v x k - v i k =
      (v x j - v i j)/(v y j - v i j) * (v y k - v i k) :=
    fun h => col ⟨_,h⟩
  obtain ⟨k,hk⟩ := not_forall.mp off
  refine ⟨j,k,v y k - v x k,v y j - v x j,by ring,?_⟩
  intro zero
  apply hk
  rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr nj)]
  apply sub_eq_zero.mp
  calc
    _ = (v y k - v x k) * (v i j - v x j) - (v y j - v x j) * (v i k - v x k) := by ring
    _ = 0 := zero

theorem cut [Fintype ι] {w : ι → ZMod p} {s : ℤ} (hw : Kills v w (s+1))
    (x : ι) (j k : Fin d) (a b : ZMod p) :
    Kills v (fun t => w t * (a * (v t j - v x j) - b * (v t k - v x k))) s := by
  intro l hl
  have ex (t) : w t * (a * (v t j - v x j) - b * (v t k - v x k)) * mon l (v t) =
      a * (w t * mon (j::l) (v t)) - b * (w t * mon (k::l) (v t)) +
      (b * v x k - a * v x j) * (w t * mon l (v t)) := by
    simp only [mon,List.map_cons,List.prod_cons]
    ring
  simp only [ex,sum_add_distrib,sum_sub_distrib,←mul_sum,hw l (by omega),
    hw (j::l) (by simp;omega),hw (k::l) (by simp;omega),mul_zero,sub_zero,add_zero]

assert_kernel_only common
assert_kernel_only separate
assert_kernel_only cut
end PointInterpolation
end Zakharov.Lattice
