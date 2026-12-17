import TetraStereo.Combinatorics.ThreeNormal
import TetraStereo.Combinatorics.TwoDropSpan

/-! # Simultaneous reduction and projection of three private sites

Choose a prime retaining the normal, all vertex-to-site differences and
all site-to-site differences. Dropping the coordinate singled out by the
normal preserves hollowness on the vertices and injectivity on the full
marked set. No zero-sum property of the sites is assumed.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)}
  {z : Fin 3 → Fin 5 → ℤ}

private theorem retain_nonzero {t : ℤ} {p : ℕ} (ht : t ≠ 0)
    (lt : t.natAbs < p) : (t : ZMod p) ≠ 0 := by
  intro e
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  exact lt.not_ge (by simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero hd ht)

private theorem retain_sites (hz : Function.Injective z) :
    ∃ M : ℕ, ∀ p ≥ M, Function.Injective (fun i => point p (z i)) := by
  let D (s : Fin 3 × Fin 3 × Fin 5) := (z s.1 s.2.2 - z s.2.1 s.2.2).natAbs
  refine ⟨(∑ s, D s) + 1,fun p hp i j e => ?_⟩
  by_contra ne
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (hz.ne ne)
  have le : D (i,j,k) ≤ ∑ s, D s :=
    single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ _)
  apply retain_nonzero (p := p) (sub_ne_zero.mpr hk) (lt_of_le_of_lt le hp)
  rw [Int.cast_sub,sub_eq_zero]
  exact congrFun e k

theorem three_reduction_above (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hq : ∀ j, Site b F (z j))
    (hz : Function.Injective z) (N : ℕ) :
    ∃ (p : ℕ) (r : Fin 4 → Fin 5), p.Prime ∧ N < p ∧ Hollow p (cloud p b) ∧
      Hollow p (fun i : ↥F => fun j => cloud p b i.val (r j)) ∧
      Function.Injective (Sum.elim (fun i : ↥F => fun j => cloud p b i.val (r j))
        (fun i j => point p (z i) (r j))) := by
  obtain ⟨a,u,k,hk,vert,marks⟩ := three_normal ho hq
  obtain ⟨M,hM⟩ := eventual_reduction hu
  obtain ⟨T,hT⟩ := retain_sites hz
  choose B hB using fun j => (hq j).eventual hu
  obtain ⟨p,hp,pr⟩ :=
    Nat.exists_infinite_primes (N + 1 + (u k).natAbs + M + T + ∑ j, B j)
  letI := Fact.mk pr
  let U : Space p 5 := fun j => (u j : ZMod p)
  let X (i : ↥F) := cloud p b i.val
  let Q (l : Fin 3) := point p (z l)
  have nz : U k ≠ 0 := retain_nonzero hk (by omega)
  have hv : Hollow p (cloud p b) := hM p (by omega) pr
  have sub : Hollow p X :=
    fun t e i j => Subtype.ext (hv (fun l => (t l).val) e i j)
  have vv (i) : (a : ZMod p) + ∑ j, U j * X i j = 0 := by
    simpa [U,X,cloud,reduce] using congrArg (fun t : ℤ => (t : ZMod p)) (vert i.val i.property)
  have qq (l) : (a : ZMod p) + ∑ j, U j * Q l j = 0 := by
    simpa [U,Q,point] using congrArg (fun t : ℤ => (t : ZMod p)) (marks l)
  have disjoint (l) (i : ↥F) : X i ≠ Q l := by
    have le := single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (mem_univ l)
    exact hB l p (by omega) i.val
  have drop (l) := drop_flat sub (disjoint l) nz vv (qq l)
  have hollow := (drop 0).1
  have inj := hollow_injective pr.two_le (fun x : Space p 4 => by
    funext j; simp [nsmul_eq_mul]) hollow
  have zinj : Function.Injective Q := hT p (by omega)
  refine ⟨p,k.succAbove,pr,by omega,hv,hollow,?_⟩
  intro s t e
  cases s with
  | inl i =>
    cases t with
    | inl j => exact congrArg Sum.inl (inj e)
    | inr l => exact False.elim ((drop l).2 i e)
  | inr l =>
    cases t with
    | inl i => exact False.elim ((drop l).2 i e.symm)
    | inr m =>
      apply congrArg Sum.inr
      by_contra ne
      have one : Hollow p (fun _ : Unit => Q l) :=
        fun _ _ _ _ => Subsingleton.elim _ _
      exact (drop_flat one (fun _ => zinj.ne ne) nz (fun _ => qq l) (qq m)).2 () e

theorem three_reduction (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hq : ∀ j, Site b F (z j))
    (hz : Function.Injective z) :
    ∃ (p : ℕ) (r : Fin 4 → Fin 5), p.Prime ∧ 3 < p ∧ Hollow p (cloud p b) ∧
      Hollow p (fun i : ↥F => fun j => cloud p b i.val (r j)) ∧
      Function.Injective (Sum.elim (fun i : ↥F => fun j => cloud p b i.val (r j))
        (fun i j => point p (z i) (r j))) :=
  three_reduction_above ho hu hq hz 3

assert_kernel_only three_reduction_above
assert_kernel_only three_reduction
#print axioms Zakharov.Lattice.three_reduction
end Zakharov.Lattice
