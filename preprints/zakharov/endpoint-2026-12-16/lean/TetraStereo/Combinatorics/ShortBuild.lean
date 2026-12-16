import TetraStereo.Combinatorics.ShortTree
import TetraStereo.Combinatorics.ShortDimension

/-!
# Building a whole tree on each hollow source

Choose short tests independently on the restrictions. A marked child
forces the source affine dimension down, so recursion terminates even
when several maximal supports overlap.
-/

namespace Zakharov.Short
open ShortDimension EmptySimplexPacking
open scoped Classical

variable {n d p : ℕ} {ι : Type} [Fintype ι] [Nontrivial ι] {K : Type} [Field K]

private theorem assemble (X : ι → Fin d → K) (inj : Function.Injective X)
    (supply : ∀ {J : Type} [Fintype J] [Nontrivial J] (f : J ↪ ι),
      ∃ t, ∃ A : Matrix (Fin (t+1)) J ℤ, Rows n A ∧ terminal A ∧
        (∀ i, affine (X ∘ f) (A.row i)) ∧
        LinearIndependent K (A.map (Int.castRingHom K)).row) :
    ∃ T : Tree n d ι, T.fits X := by
  have build (k : ℕ) {J : Type} [Fintype J] [Nontrivial J] (f : J ↪ ι)
      (hk : dim (X ∘ f) ≤ k+1) : ∃ T : Tree n k J, T.fits (X ∘ f) := by
    induction k generalizing J with
    | zero =>
      have h := two_le (X ∘ f) (inj.comp f.injective)
      omega
    | succ k ih =>
      obtain ⟨t,A,ha,stop,hf,hi⟩ := supply f
      have ht : t ≤ k+1 := by
        have h := (row_count A (X ∘ f) hi hf).trans hk
        rw [Fintype.card_fin] at h
        omega
      have sub (S : Subtype (child A)) : ∃ U : Tree n k ↥S.val,
          U.fits (fun j => X (f j.val)) := by
        letI : Nontrivial ↥S.val := S.property.1
        let g : ↥S.val ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
        have hdrop := drop A (X ∘ f) g hi hf (child_drop ha stop S)
        apply ih (g.trans f)
        change dim ((X ∘ f) ∘ g) ≤ k+1
        omega
      choose below hbelow using sub
      refine ⟨.node A ht ha stop below, ?_⟩
      rw [Tree.fits]
      exact ⟨hf,hbelow⟩
  exact build d (Function.Embedding.refl ι) (dim_le X)

omit [Fintype ι] [Nontrivial ι] in
private theorem prime_inj [Fact p.Prime] {X : ι → Fin d → ZMod p} (h : Hollow p X) :
    Function.Injective X := by
  apply hollow_injective (Fact.out : p.Prime).two_le _ h
  intro x
  funext i
  simp [Pi.smul_apply, nsmul_eq_mul]

theorem prime_tree [Fact p.Prime] {X : ι → Fin d → ZMod p}
    (h : Hollow p X) (hn : Fintype.card ι ≤ n) (hp : cost n (d+1) < p) :
    ∃ T : Tree n d ι, T.fits X := by
  refine assemble X (prime_inj h) ?_
  intro J _ _ f
  have hj : Fintype.card J ≤ n := (Fintype.card_le_of_injective _ f.injective).trans hn
  have hz : Hollow p (X ∘ f) := fun a he i j => f.injective (h (f ∘ a) he i j)
  obtain ⟨t,ht,A,ha,hf,hstop⟩ := prime_test hz hj hp
  have hc : cost n t < p :=
    (cost_mono (Fintype.card_pos.trans_le hn) (Nat.le_succ_of_le ht)).trans_lt hp
  exact ⟨t,A,ha,hstop,hf,ShortMinors.independent_mod A _ ha.bound ha.independent
    ((product n t).trans_lt hc)⟩

theorem rational_tree {X : Configuration ι d} (h : UnitConfig X) (hn : Fintype.card ι ≤ n) :
    ∃ T : Tree n d ι, T.fits (fun i j => (X i j : ℚ)) := by
  have inj : Function.Injective (fun i j => (X i j : ℚ)) := by
    obtain ⟨M,hM⟩ := finite_eventual_reduction h
    obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes M
    letI : Fact q.Prime := ⟨pr⟩
    intro i j he
    apply prime_inj (hM q hq pr)
    funext k
    exact congrArg (fun a : ℤ => (a : ZMod q)) (Int.cast_injective (α := ℚ) (congrFun he k))
  refine assemble _ inj ?_
  intro J _ _ f
  have hj : Fintype.card J ≤ n := (Fintype.card_le_of_injective _ f.injective).trans hn
  obtain ⟨t,_,A,ha,hf,hstop⟩ := rational_test (unit_reindex h f) hj
  exact ⟨t,A,ha,hstop,hf,ha.independent⟩

theorem prime_iff [Fact p.Prime] (X : ι → Fin d → ZMod p)
    (hn : Fintype.card ι ≤ n) (hp : cost n (d+1) < p) :
    Hollow p X ↔ ∃ T : Tree n d ι, T.fits X := by
  refine ⟨fun h => prime_tree h hn hp,?_⟩
  rintro ⟨T,hT⟩
  have hpos := Fintype.card_pos.trans_le hn
  exact T.hollow X hT hpos ((cost_mono hpos (Nat.le_succ d)).trans_lt hp)

theorem unit_iff (X : Configuration ι d) (hn : Fintype.card ι ≤ n) :
    UnitConfig X ↔ ∃ T : Tree n d ι, T.fits (fun i j => (X i j : ℚ)) := by
  exact ⟨fun h => rational_tree h hn,fun ⟨T,hT⟩ => T.unit X hT⟩

assert_kernel_only prime_iff
assert_kernel_only unit_iff
#print axioms Zakharov.Short.prime_iff
#print axioms Zakharov.Short.unit_iff
end Zakharov.Short
