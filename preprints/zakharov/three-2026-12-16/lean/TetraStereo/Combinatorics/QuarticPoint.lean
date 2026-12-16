import TetraStereo.Combinatorics.QuarticPointAffine

/-! # Interpolation by products of affine readings

For fewer than 2k + 2 points and at most k + 1 points per line,
the moments through degree k distinguish all point weights.
-/
namespace Zakharov.Lattice
open EmptySimplex.Contraction EmptySimplexPacking Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {p d : ℕ} [Fact p.Prime]
  {v : ι → Space p d} {w : ι → ZMod p}

namespace PointInterpolation

theorem isolate (inj : Function.Injective v) (i : ι) (k : ℕ) (S : Finset ι)
    (hn : i ∉ S) (size : S.card ≤ 2*k)
    (width : ∀ x ∈ S, (S.filter (line v i x)).card ≤ k)
    (rest : ∀ t, t ≠ i → t ∉ S → w t = 0) (hw : Kills v w (k+1)) :
    w i = 0 := by
  induction k using Nat.strong_induction_on generalizing S w with
  | h k ih =>
    by_cases pos : S.Nonempty
    · cases k with
      | zero => have := card_pos.mpr pos; omega
      | succ k =>
        obtain ⟨x,hx,y,hy,pair,num,cap⟩ := quartic_pair (line v i) S k
          (fun t => ⟨1,fun j => by simp⟩)
          (fun a b c hc => common inj a b c (fun e => hn (e ▸ hc))) pos size width
        obtain ⟨j,l,a,b,fy,fi⟩ := separate (i := i) inj x y (fun e => hn (e ▸ hy)) pair
        let f (t : ι) := a * (v t j - v x j) - b * (v t l - v x l)
        have killed : Kills v (fun t => w t * f t) (k+1) := by
          rw [Nat.cast_succ] at hw
          exact cut hw x j l a b
        have rem (t : ι) (ne : t ≠ i) (ht : t ∉ (S.erase x).erase y) : w t * f t = 0 := by
          by_cases tx : t = x
          · simp [tx,f]
          by_cases ty : t = y
          · simp [ty,f,fy]
          rw [rest t ne (fun h => ht (mem_erase.mpr ⟨ty,mem_erase.mpr ⟨tx,h⟩⟩)),zero_mul]
        have z := ih k (Nat.lt_succ_self k) _ (by simp [hn]) num cap rem killed
        exact (mul_eq_zero.mp z).resolve_right fi
    · have mass : ∑ t, w t = 0 := by simpa [mon] using hw [] (by simp)
      rw [sum_eq_single i (fun t _ h => rest t h (fun ht => pos ⟨t,ht⟩))
        (fun h => (h (mem_univ i)).elim)] at mass
      exact mass

end PointInterpolation

open PointInterpolation in
theorem interpolation_points (k : ℕ) (inj : Function.Injective v)
    (size : Fintype.card ι ≤ 2*k + 1)
    (cap : ∀ i j, i ≠ j → (univ.filter (line v i j)).card ≤ k + 1)
    (kill : Kills v w (k+1)) : ∀ i, w i = 0 := by
  intro i
  refine isolate inj i k (univ.erase i) (by simp) ?_ ?_
    (fun t ne ht => (ht (mem_erase.mpr ⟨ne,mem_univ _⟩)).elim) kill
  · rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  intro x hx
  have strict : ((univ.erase i).filter (line v i x)).card < (univ.filter (line v i x)).card := by
    apply card_lt_card
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    · intro bad
      have hi : i ∈ univ.filter (line v i x) :=
        mem_filter.mpr ⟨mem_univ _,0,fun j => by simp⟩
      exact (mem_erase.mp (mem_filter.mp (bad hi)).1).1 rfl
  exact Nat.le_of_lt_succ (strict.trans_le (cap i x (mem_erase.mp hx).1.symm))

theorem quartic_point {v : ι → Space p 4} (inj : Function.Injective v)
    (size : Fintype.card ι ≤ 7)
    (line : ∀ i j, i ≠ j → (univ.filter fun t => ∃ a : ZMod p,
      ∀ l, v t l - v i l = a * (v j l - v i l)).card ≤ 5)
    (kill : Kills v w 5) : ∀ i, w i = 0 := by
  apply interpolation_points (w:=w) 4 inj (by omega)
  · intro i j h
    convert line i j h using 2
    exact filter_congr (fun _ _ => Iff.rfl)
  · norm_num
    exact kill

assert_kernel_only PointInterpolation.isolate
assert_kernel_only interpolation_points
assert_kernel_only quartic_point
end Zakharov.Lattice
