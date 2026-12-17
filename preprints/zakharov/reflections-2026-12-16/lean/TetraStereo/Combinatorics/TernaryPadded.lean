import TetraStereo.Combinatorics.TernaryFifteen

/-! # A single extra point among parallel chords

A forbidden projected word needs only p-1 doubled slots.  A projected
four-term identity and a two-term identity supply such a word for
every sufficiently large prime, even when the heights vary freely.
-/
namespace Zakharov.Lattice.Ternary
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι σ : Type} {p d : ℕ}

theorem prescribed_sum [Fact p.Prime] [Fintype σ] (hc : Fintype.card σ + 1 = p)
    (f : σ → Bool → ZMod p) (nf : ∀ i, f i true ≠ f i false) (s : ZMod p) :
    ∃ g : σ → Bool, ∑ i, f i (g i) = s := by
  let diff (i) := f i true - f i false
  have b := options_size diff (fun i => sub_ne_zero.mpr (nf i)) univ
  have all : options diff univ = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,ZMod.card]
    rw [card_univ] at b
    omega
  have m : s - (∑ i, f i false) ∈ options diff univ := all.symm ▸ mem_univ _
  obtain ⟨_,A,_,e⟩ := mem_filter.mp m
  let g (i : σ) := decide (i ∈ A)
  have eq (i) : f i (g i) = f i false + if i ∈ A then diff i else 0 := by
    by_cases hi : i ∈ A <;> simp [g,hi,diff]
  refine ⟨g,?_⟩
  simp_rw [eq]
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,e]
  abel

theorem one_extra [Fact p.Prime] [Fintype σ] (hc : Fintype.card σ + 1 = p)
    {X : ι → Fin d → ZMod p} (hx : Hollow p X) (k : Fin d) (q : ι)
    (a : σ → Bool → ι) (ne : ∀ i, a i true ≠ a i false)
    (shared : ∀ i j, j ≠ k → X (a i true) j = X (a i false) j)
    (total : ∀ j, j ≠ k → X q j + ∑ i, X (a i false) j = 0) :
    ∀ i, ∃ t, q = a i t := by
  have inj := hollow_injective (Fact.out : p.Prime).two_le (fun x : Fin d → ZMod p => by
    funext l
    rw [Pi.smul_apply,Pi.zero_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]) hx
  have diff (i : σ) : X (a i true) k ≠ X (a i false) k := by
    intro eq
    apply ne i
    apply inj
    funext j
    by_cases h : j = k
    · rwa [h]
    exact shared i j h
  obtain ⟨g,hg⟩ := prescribed_sum hc (fun i t => X (a i t) k) diff (-X q k)
  let v : Option σ → ι := fun x => x.elim q (fun i => a i (g i))
  have sum : ∑ i, X (v i) = 0 := by
    funext j
    rw [sum_apply,Pi.zero_apply,Fintype.sum_option]
    change X q j + (∑ i, X (a i (g i)) j) = 0
    by_cases h : j = k
    · rw [h,hg,add_neg_cancel]
    have e (i) : X (a i (g i)) j = X (a i false) j := by
      cases g i
      · rfl
      exact shared i j h
    simp_rw [e]
    exact total j h
  let e := Fintype.equivFinOfCardEq (α:=Option σ) (by simpa using hc : Fintype.card (Option σ) = p)
  have eq : ∑ i, X (v (e.symm i)) = 0 := (e.symm.sum_comp (fun j => X (v j))).trans sum
  intro i
  have h := hx (v ∘ e.symm) eq (e none) (e (some i))
  exact ⟨g i,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h⟩

theorem padded_obstruction [Fintype ι] {X : Configuration ι d} (hx : UnitConfig X)
    (k : Fin d) (q : ι) (a : Fin 4 → Bool → ι) (b : Fin 2 → Bool → ι)
    (na : ∀ i, a i true ≠ a i false) (nb : ∀ i, b i true ≠ b i false)
    (sa : ∀ i j, j ≠ k → X (a i true) j = X (a i false) j)
    (sb : ∀ i j, j ≠ k → X (b i true) j = X (b i false) j)
    (u : Fin d → ℤ)
    (four : ∀ j, j ≠ k → X q j + ∑ i, X (a i false) j = 5 * u j)
    (two : ∀ j, j ≠ k → ∑ i, X (b i false) j = 2 * u j) :
    ∀ i, ∃ t, q = a i t := by
  obtain ⟨N,good⟩ := finite_eventual_reduction hx
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max N 5)
  letI := Fact.mk pr
  have odd := pr.eq_two_or_odd.resolve_left (by omega)
  let n := (p-5)/2
  have count : 5 + n * 2 = p := by unfold n; omega
  let v : (Fin 4 ⊕ (Fin n × Fin 2)) → Bool → ι :=
    Sum.elim a (fun z => b z.2)
  have hc : Fintype.card (Fin 4 ⊕ (Fin n × Fin 2)) + 1 = p := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  have ne (i) : v i true ≠ v i false := by
    cases i with
    | inl l => exact na l
    | inr l => exact nb l.2
  have shared (i j) (h : j ≠ k) :
      reduce p X (v i true) j = reduce p X (v i false) j := by
    unfold reduce
    congr 1
    cases i with
    | inl l => exact sa l j h
    | inr l => exact sb l.2 j h
  have total (j) (h : j ≠ k) :
      reduce p X q j + ∑ i, reduce p X (v i false) j = 0 := by
    have int : X q j + ∑ i, X (v i false) j = (p : ℤ) * u j := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      change X q j + ((∑ i, X (a i false) j) + ∑ _ : Fin n, ∑ i, X (b i false) j) = _
      rw [←add_assoc,four j h,two j h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←count]
      push_cast
      ring
    simp only [reduce,←Int.cast_sum,←Int.cast_add,int,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_self,zero_mul]
  intro i
  exact one_extra hc (good p (by omega) pr) k q v ne shared total (Sum.inl i)

assert_kernel_only prescribed_sum
assert_kernel_only one_extra
assert_kernel_only padded_obstruction
#print axioms Zakharov.Lattice.Ternary.padded_obstruction
end Zakharov.Lattice.Ternary
