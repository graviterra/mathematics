import TetraStereo.Combinatorics.ActiveSquareTransfer
import TetraStereo.Combinatorics.QuarticDim
import TetraStereo.Combinatorics.QuarticPoint

/-! # A site's square cannot be synthesized by four vertex squares

After specialization to a sufficiently large prime, any line through
the site contains at most two vertices. Two affine factors suffice.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}

private theorem line_width {p : ℕ} [Fact p.Prime]
    {v : Option (Fin n) → Space p 5} (hv : Hollow p (fun i => v (some i)))
    (S : Finset (Fin n)) (x : Option (Fin n)) :
    ((S.image some).filter (PointInterpolation.line v none x)).card ≤ 2 := by
  let A := S.filter fun i => PointInterpolation.line v none x (some i)
  have ho : Hollow p (fun i : ↥A => v (some i.val)) :=
    fun a ha i j => Subtype.ext (hv (fun t => (a t).val) ha i j)
  have hh : InHull (fun i : ↥A => v (some i.val)) (![v none,v x] : Fin 2 → Space p 5) := by
    intro i u hu
    have hx : testAffine u (v none) = 0 := hu 0
    have hy : testAffine u (v x) = 0 := hu 1
    obtain ⟨a,ha⟩ := (mem_filter.mp i.property).2
    have e (l) : u (some l) * v (some i.val) l - u (some l) * v none l =
        a * (u (some l) * v x l - u (some l) * v none l) := by
      rw [←mul_sub,ha,←mul_sub,mul_left_comm]
    have g := sum_congr (s₁:=univ) rfl (fun l _ => e l)
    simp only [sum_sub_distrib,←mul_sum] at g
    unfold testAffine at hx hy ⊢
    linear_combination g + (1-a) * hx + a * hy
  obtain ⟨k,hk⟩ := hh.project ho (by decide) (by decide)
  have cap : A.card ≤ 2 := by simpa using line_two hk (hh.drop k)
  refine (card_le_card (t:=A.image some) ?_).trans (card_image_le.trans cap)
  intro i hi
  obtain ⟨hs,hline⟩ := mem_filter.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,hline⟩)

theorem square_escape {q : Fin 5 → ℤ}
    (hu : UnitConfig (fun i j => b j i)) (hq : Site b F q) {w : Fin n → ℚ} {a : ℚ}
    (small : (univ.filter (fun i => w i ≠ 0)).card ≤ 4)
    (rel : a • squareAt q + ∑ i, w i • squareAt (fun j => b j i) = 0) :
    a = 0 := by
  let X (i : Option (Fin n)) := i.elim q (fun i j => b j i)
  let c (i : Option (Fin n)) := i.elim a w
  have eq : ∑ i, c i • squareAt (X i) = 0 := by
    rw [Fintype.sum_option]
    exact rel
  obtain ⟨_,u,_,_,kill,keep⟩ := squareAt.specialize eq
  obtain ⟨M,hM⟩ := eventual_reduction hu
  obtain ⟨N,hN⟩ := hq.eventual hu
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (M+N+(∑ i,(u i).natAbs)+1)
  letI := Fact.mk pr
  have hv := hM p (by omega) pr
  have fresh := hN p (by omega)
  let v := reduce p X
  have inj : Function.Injective v := by
    have inj' := hollow_injective pr.two_le (fun x : Space p 5 => by
      funext j; simp [nsmul_eq_mul]) hv
    intro i j e
    cases i with
    | none => cases j with
      | none => rfl
      | some j => exact (fresh j e.symm).elim
    | some i => cases j with
      | none => exact (fresh i e).elim
      | some j => exact congrArg some (inj' e)
  let S := univ.filter (fun i => w i ≠ 0)
  apply (keep p (by omega) none).mp
  refine PointInterpolation.isolate inj none 2 (S.image some) (by simp)
    (card_image_le.trans small) (fun x _ => line_width (v:=v) hv S x) ?_ (kill p)
  rintro (_|j) ne h
  · exact (ne rfl).elim
  · apply (keep p (by omega) (some j)).mpr
    by_contra bad
    exact h (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,bad⟩,rfl⟩)

assert_kernel_only square_escape
#print axioms Zakharov.Lattice.square_escape
end Zakharov.Lattice
