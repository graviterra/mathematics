import TetraStereo.Combinatorics.ShortTransportChartCoding

/-!
# Short charts with a uniform 106-parameter bound

A root of rank at least three modulo constants leaves two field
parameters per label. At rank two the large side of the double
triangle gives two short coordinates on that side in addition to
the two global coordinates. This takes at most 89 parameters at
size 43, and at most 106 throughout the candidate interval.
-/
namespace Zakharov.Transport
open Last Short EmptySimplexPacking Finset

variable {p n k t : ℕ} [Fact p.Prime]

private theorem high (hp : 2^1048576 < p) (hk : 2*n ≤ k)
    {X : Fin n → Fin 5 → ZMod p} (hx : Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (hr : Root X A) (ht : t ≤ 5) (h3 : 3 ≤ t) :
    Side.Fits p n k := by
  let e := Fin.castLEEmb (Nat.succ_le_succ h3)
  let B := A.submatrix e id
  have hi : LinearIndependent (ZMod p) (B.map (Int.castRingHom (ZMod p))).row :=
    (ShortMinors.independent_mod A _ hr.1.bound hr.1.independent
      ((product 126 t).trans_lt (small_cost_prime hp (by omega)))).comp e e.injective
  have one (i) : B 0 i = 1 := hr.1.one i
  obtain ⟨y,back⟩ := Side.finish (d:=3) (e:=2) X (fun j i => (B j.succ i : ZMod p))
    (fun j => hr.2.2 (e j.succ)) (fun c u eq => by
      have zero := Fintype.linearIndependent_iff.mp hi (Fin.cons c u) (by
        funext i
        simpa [Fin.sum_univ_succ,sum_apply,Matrix.row,one] using eq i)
      exact ⟨zero 0,fun l => zero l.succ⟩)
  let Y (i : Fin n) := Fin.append (fun j : Fin 3 => (B j.succ i : ZMod p)) (fun j => y j i)
  have hy : Hollow p Y := by
    intro g eq
    apply hx g
    apply back
    · intro l
      simpa [Y,sum_apply] using congrFun eq (Fin.castAdd 2 l)
    · intro l
      simpa [Y,sum_apply] using congrFun eq (Fin.natAdd 3 l)
  have hc : Fintype.card (Fin 2 × Fin n) ≤ k := by simpa using hk
  let f := (Fintype.equivFin (Fin 2 × Fin n)).toEmbedding.trans (Fin.castLEEmb hc)
  let v : Fin 2 × Fin n → ZMod p := fun x => y x.1 x.2
  refine ⟨Y,hy,Function.extend f v 0,fun i j => ?_⟩
  change Fin (3+2) at j
  cases j using Fin.addCases (m:=3) (n:=2) with
  | left j =>
    refine .inl ⟨B j.succ i,?_,by simp [Y]⟩
    exact (hr.1.small (Fin.castLE h3 j) i).trans
      ((box_mono le_rfl (cost_mono (by decide : 0 < 126) (show j.val ≤ 2 by omega))).trans
        (by decide +kernel))
  | right j =>
    right
    refine ⟨f (j,i),?_⟩
    simp [Y,f.injective.extend_apply,v]

theorem normalized_budget (hp : 2^1048576 < p) (hn : Link.base < n) (hw : n ≤ weak p 5)
    (h₂ : 2*n ≤ k) (h₅ : 5*n+52 ≤ 3*k) :
    ∃ X : Fin n → Fin 5 → ZMod p, Hollow p X ∧ ∃ u : Fin k → ZMod p, ∀ i j,
      (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : ZMod p)) ∨ ∃ l, X i j = u l := by
  obtain ⟨X,hx⟩ := (wSizes_iff (Fact.out : p.Prime)).mpr hw
  have big : 42 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have wide : 2 * L 4 < n := lt_of_le_of_lt (le_max_right _ _) hn
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨t,ht,A,h⟩ := prime_root (d:=4) le_rfl
    (hw.trans (MomentFive.weak_bound_five Fact.out)) hp hx
  by_cases h3 : 3 ≤ t
  · exact high hp h₂ hx h ht h3
  have eq : t = 2 := by
    rcases profile_prime hp big wide hx h (by omega) with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  subst t
  exact Side.low hp hn h₅ hx h

theorem normalized_side (hp : 2^1048576 < p) (hn : Link.base < n) (hw : n ≤ weak p 5)
    (hi : n ≤ 53) :
    ∃ X : Fin n → Fin 5 → ZMod p, Hollow p X ∧ ∃ u : Fin 106 → ZMod p, ∀ i j,
      (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : ZMod p)) ∨ ∃ l, X i j = u l :=
  normalized_budget hp hn hw (by omega) (by omega)

theorem normalized_43 (hp : 2^1048576 < p) (hn : Link.base < 43) (hw : 43 ≤ weak p 5) :
    ∃ X : Fin 43 → Fin 5 → ZMod p, Hollow p X ∧ ∃ u : Fin 89 → ZMod p, ∀ i j,
      (∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ X i j = (z : ZMod p)) ∨ ∃ l, X i j = u l :=
  normalized_budget hp hn hw (by decide) (by decide)

assert_kernel_only normalized_budget
assert_kernel_only normalized_side
assert_kernel_only normalized_43
#print axioms Zakharov.Transport.normalized_side
#print axioms Zakharov.Transport.normalized_43
end Zakharov.Transport
