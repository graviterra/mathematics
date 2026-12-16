import TetraStereo.Combinatorics.ShortTransportChartFace

/-!
# Two extra short directions on the large side

The four-dimensional side has at least three short directions modulo
constants. Preserve a designated nonconstant direction, then augment
it twice from this family by a strict span dimension comparison.
-/
namespace Zakharov.Transport.Side
open Last Short EmptySimplexPacking Finset

variable {p n d t : ℕ} [Fact p.Prime]

private theorem augment {K : Type} [Field K] (U : Fin t → Fin n → K)
    (hu : LinearIndependent K U) {V : Fin d → Fin n → K}
    (hv : LinearIndependent K V) (h : d < t) :
    ∃ j, LinearIndependent K (Fin.cons (α:=fun _ : Fin (d+1) => Fin n → K) (U j) V) := by
  by_contra! bad
  have le : Submodule.span K (Set.range U) ≤ Submodule.span K (Set.range V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_contra out
    exact bad j (linearIndependent_fin_cons.mpr ⟨hv,out⟩)
  have hl := Submodule.finrank_mono le
  rw [finrank_span_eq_card hu,finrank_span_eq_card hv,Fintype.card_fin,Fintype.card_fin] at hl
  exact h.not_ge hl

theorem pair (hp : 2^1048576 < p) (hn : 20 ≤ n)
    {Y : Fin n → Fin 4 → ZMod p} (hy : Hollow p Y)
    (h₀ : ∃ i, Y i 0 = 0) (h₂ : ∃ i, Y i 0 = 2) :
    ∃ a b : Row (Fin n), (∀ i, (a i).natAbs ≤ 2^2685) ∧
      (∀ i, (b i).natAbs ≤ 2^2685) ∧ affine Y a ∧ affine Y b ∧
      LinearIndependent (ZMod p) ![fun i => (a i : ZMod p),fun i => (b i : ZMod p),
        fun i => Y i 0,fun _ => (1 : ZMod p)] := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have capn := ((wSizes_iff Fact.out).mp ⟨Y,hy⟩).trans ((FiveThreshold.field_caps Fact.out).2.trans
    (by decide : _ ≤ 126))
  obtain ⟨t,ht,A,h⟩ := prime_root (d:=3) (by decide) capn hp hy
  have ht3 := small_root_prime hp (three hp).le (two (p:=p)).le hn hy h.1 h.2.1 h.2.2
  have hi := ShortMinors.independent_mod A _ h.1.bound h.1.independent
    ((product 126 t).trans_lt (small_cost_prime hp (by omega)))
  obtain ⟨i,hi0⟩ := h₀
  obtain ⟨j,hj⟩ := h₂
  have base : LinearIndependent (ZMod p) ![fun l => Y l 0,fun _ => (1 : ZMod p)] := by
    apply (LinearIndependent.pair_iff' (x:=fun l => Y l 0) (by
      intro e
      exact nonzero_two hp (hj.symm.trans (congrFun e j)))).mpr
    intro c eq
    have e := congrFun eq i
    simp [hi0] at e
  obtain ⟨u,hu⟩ := augment _ hi base (by omega)
  obtain ⟨v,hv⟩ := augment _ hi hu (by omega)
  have bound (k : Fin (t+1)) (l) : (A k l).natAbs ≤ 2^2685 := by
    cases k using Fin.cases with
    | zero => rw [h.1.one]; decide +kernel
    | succ k =>
      exact (h.1.small k l).trans ((box_mono le_rfl (cost_mono (by decide : 0 < 126)
        (show k.val ≤ 3 by omega))).trans (by decide +kernel))
  exact ⟨A.row v,A.row u,bound v,bound u,h.2.2 v,h.2.2 u,hv⟩

private theorem coefficients {K : Type} [Field K] {a b s : Fin n → K}
    (hi : LinearIndependent K ![a,b,s,fun _ => (1:K)]) (k : K) (x : Fin 3 → K)
    (h : ∀ i, k + (x 0 * a i + x 1 * b i + x 2 * s i) = 0) :
    k = 0 ∧ ∀ j, x j = 0 := by
  have zero := Fintype.linearIndependent_iff.mp hi ![x 0,x 1,x 2,k] (by
    funext i
    simpa [Fin.sum_univ_four,add_comm,add_left_comm,add_assoc] using h i)
  exact ⟨zero 3,fun j => by fin_cases j; exact zero 0; exact zero 1; exact zero 2⟩

theorem two_rows (hp : 2^1048576 < p) {S : Finset (Fin n)} (hn : 20 ≤ S.card)
    (e : Fin S.card ≃ ↥S) (Y : Fin n → Fin 4 → ZMod p)
    (hy : Hollow p (fun i => Y (e i).val))
    (h₀ : ∃ i, Y (e i).val 0 = 0) (h₂ : ∃ i, Y (e i).val 0 = 2) :
    ∃ b : Fin 3 → Fin n → ZMod p,
      (∀ i, b 2 i = Y i 0) ∧
      (∀ i ∈ S, ∀ j : Fin 2, ∃ z : ℤ, z.natAbs ≤ 2^2685 ∧ b (Fin.castSucc j) i = z) ∧
      ∃ y : Fin 1 → Fin n → ZMod p, ∀ g : Fin p → Fin n,
        (∀ j, ∑ q, b j (g q) = 0) → (∀ j, ∑ q, y j (g q) = 0) → ∑ q, Y (g q) = 0 := by
  obtain ⟨u,v,hu,hv,⟨c,a,ha⟩,⟨d,w,hw⟩,li⟩ := pair hp hn hy h₀ h₂
  let b : Fin 3 → Fin n → ZMod p := ![fun i => c + ∑ k, a k * Y i k,
    fun i => d + ∑ k, w k * Y i k,fun i => Y i 0]
  refine ⟨b,fun _ => rfl,?_,finish (d:=3) (e:=1) Y b ?_ ?_⟩
  · intro i hi j
    obtain ⟨t,ht⟩ := e.surjective ⟨i,hi⟩
    have eq : (e t).val = i := congrArg Subtype.val ht
    rw [← eq]
    fin_cases j
    · exact ⟨u t,hu t,(ha t).symm⟩
    · exact ⟨v t,hv t,(hw t).symm⟩
  · intro j
    fin_cases j
    · exact ⟨c,a,fun _ => rfl⟩
    · exact ⟨d,w,fun _ => rfl⟩
    · exact ⟨0,fun k => if k = 0 then 1 else 0,fun i => by simp [b]⟩
  · intro k x eq
    apply coefficients li
    intro i
    rw [ha,hw]
    simpa only [Fin.sum_univ_three,b,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two] using eq (e i).val

assert_kernel_only pair
assert_kernel_only two_rows
end Zakharov.Transport.Side
