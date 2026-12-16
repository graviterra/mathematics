import TetraStereo.Combinatorics.LiftSection
import TetraStereo.Combinatorics.ThreePrivate

/-! # A common quartic section for all private sites at a good prime -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {κ : Type}
  {z : κ → Fin 5 → ℤ} {F : κ → Finset (Fin n)}

def fieldQuartic [Fact p.Prime] (x : Space p 5) (l : Tests 5) : ZMod p := evalTest l x

theorem quartic_dim (K : Type) [Field K] : finrank K (Tests 5 → K) = 126 := by
  rw [Module.finrank_fintype_fun_eq_card]
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  decide

variable [Fact p.Prime]

theorem quartic_old_independent {X : Fin n → Space p 5}
    (hv : Hollow p X) (hn : 42 < n) :
    LinearIndependent (ZMod p) (fun i => fieldQuartic (X i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have kill : Kills X w 5 := by
    intro l hl
    have he := congrFun hw (padded l (by omega))
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,fieldQuartic,eval_padded,Pi.zero_apply] at he
    exact he
  by_contra ne
  exact hn.not_ge (MomentFive.relation_bound hv kill (fun e => ne (congrFun e i)))

theorem local_three_weights (hp : 3 < p) (ho : HollowImage b)
    (hv : Hollow p (cloud p b)) (hn : 113 ≤ n)
    (sites : ∀ j, Site b (F j) (z j))
    [Fintype κ] (size : Fintype.card κ ≤ 3) {w : Fin n ⊕ κ → ZMod p}
    (hw : Kills (marked (cloud p b) z) w 5) (i : Fin n) (off : ∀ j, i ∉ F j) :
    w (.inl i) = 0 := by
  letI : NeZero n := ⟨by omega⟩
  cases isEmpty_or_nonempty κ with
  | inl hem =>
    letI := hem
    have kill : Kills (cloud p b) (fun i => w (.inl i)) 5 := by
      intro l hl
      simpa [Fintype.sum_sum_type,marked] using hw l hl
    by_contra ne
    have := MomentFive.relation_bound hv kill (fun e => ne (congrFun e i))
    omega
  | inr hne =>
    letI := hne
    let e : κ ↪ Fin 3 := (Fintype.equivFin κ).toEmbedding.trans (Fin.castLEEmb size)
    let a := Function.invFun e
    let U := F (a 0) ∪ F (a 1) ∪ F (a 2)
    have cover (j) : F j ⊆ U := by
      have h (t : Fin 3) : F (a t) ⊆ U := by
        intro k hk
        fin_cases t <;> simp only [U,mem_union]
        · exact .inl (.inl hk)
        · exact .inl (.inr hk)
        · exact .inr hk
      exact (Function.leftInverse_invFun e.injective j : a (e j) = j) ▸ h (e j)
    have keep (j) : Carried b U (z j) := by
      obtain ⟨A,hA,inc⟩ := (sites j).carried
      exact ⟨A,hA,fun T ht sub => (inc T ht sub).trans (cover j)⟩
    exact three_113 hp ho hv hn (sites (a 0)).peak (sites (a 1)).peak (sites (a 2)).peak
      keep hw i (by simp [off])

theorem private_section_prime (hp : 3 < p) (ho : HollowImage b)
    (hv : Hollow p (cloud p b)) (hn : 124 ≤ n) (sites : ∀ j, Site b (F j) (z j)) :
    SupportedSection (ZMod p) (fun i => fieldQuartic (cloud p b i))
      (fun j => fieldQuartic (point p (z j))) F := by
  refine simultaneous_section (F:=F) (Z:=fun j => fieldQuartic (point p (z j))) (d:=2)
    (quartic_old_independent hv (by omega))
    (by rw [quartic_dim,Fintype.card_fin]; omega) ?_
  intro i α _ small a off w c rel
  let u := Sum.elim w (fun j => -c j)
  have kill : Kills (marked (cloud p b) (z ∘ a)) u 5 := by
    intro l hl
    have he := congrFun rel (padded l (by omega))
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,fieldQuartic,eval_padded] at he
    simp only [Fintype.sum_sum_type,u,marked,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
      neg_mul,sum_neg_distrib,he,add_neg_cancel]
  exact local_three_weights hp ho hv (by omega) (fun j => sites (a j)) small kill i off

assert_kernel_only quartic_old_independent
assert_kernel_only local_three_weights
assert_kernel_only private_section_prime
#print axioms Zakharov.Lattice.private_section_prime
end Zakharov.Lattice
