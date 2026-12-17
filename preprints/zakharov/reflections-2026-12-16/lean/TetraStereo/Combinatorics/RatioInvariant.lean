import TetraStereo.Combinatorics.RatioAction

/-! # The ratios separate labels and rule out markers in proper spans -/
namespace Zakharov.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q : Space p 4} {w h : ι → ZMod p}

theorem Eval.distinct (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 4) (full : ∀ i, h i ≠ 0) (t : ZMod p)
    {i j : ι} (hi : w i = t * h i) (hj : w j = t * h j) : i = j := by
  let r (k) := w k - t * h k
  have he : Eval v q r := hw.sub kill t
  choose c a ha using he.action hv kill full
  have vanish (k) (hk : w k = t * h k) (b) : c b + read (a b) (v k) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (full k)
    rw [ha]
    simp [r,hk]
  have inj : Function.Injective a := by
    intro b d e
    have cd : c b = c d := by
      have hvb := vanish i hi b
      rw [e] at hvb
      exact add_right_cancel (hvb.trans (vanish i hi d).symm)
    apply sub_eq_zero.mp
    apply he.span hv fresh (c:=read (b-d) q)
    intro k hk
    have eq := ha b k
    rw [e,cd,ha d k] at eq
    have eq' := mul_left_cancel₀ hk eq.symm
    simp only [read,Pi.sub_apply,sub_mul,sum_sub_distrib]
    unfold read at eq'
    rw [← sub_add_cancel (∑ l, b l * v k l) (∑ l, b l * q l),eq']
    ring
  apply hollow_injective (Fact.out : p.Prime).two_le (fun x : Space p 4 => by
    funext k; simp [nsmul_eq_mul]) hv
  funext k
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective inj (fun l => if l = k then 1 else 0)
  have eq := add_left_cancel ((vanish i hi b).trans (vanish j hj b).symm)
  simpa [read,hb] using eq

/-- If a family of labels spans the marker affinely then it spans the entire
ambient space. The two hypotheses on readings express the corresponding
containments directly, without a choice of basis for the span. -/
theorem Eval.spans_all (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 4) (full : ∀ i, h i ≠ 0) (S : ι → Prop)
    (contains : ∀ b c, (∀ i, S i → read b (v i) = c) → read b q = c)
    {d : Space p 4} {e : ZMod p} (flat : ∀ i, S i → read d (v i) = e) : d = 0 := by
  by_contra nz
  let supp (b : Space p 4) := univ.filter fun i => read b (v i) ≠ read b q
  let A := univ.filter fun b : Space p 4 => b ≠ 0 ∧ ∀ i, S i → read b (v i) = read b q
  have mem : d ∈ A := mem_filter.mpr ⟨mem_univ _,nz,fun i si =>
    (flat i si).trans (contains _ _ flat).symm⟩
  obtain ⟨b,hb,least⟩ := A.exists_min_image (fun u => (supp u).card) ⟨d,mem⟩
  obtain ⟨ne,zero⟩ := (mem_filter.mp hb).2
  obtain ⟨j,hj⟩ : ∃ i, read b (v i) ≠ read b q := by
    by_contra! E
    exact ne (hw.span hv fresh (c:=read b q) (fun i _ => E i))
  let t := w j / h j
  obtain ⟨c,a,ha⟩ := (hw.sub kill t).action hv kill full b
  have inherit (i) (hi : read b (v i) = read b q) : read a (v i) = -c := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact (mul_eq_zero.mp (by rw [ha,hi,sub_self,mul_zero])).resolve_left (full i)
  have old (i) (si : S i) := inherit i (zero i si)
  have atq := contains _ _ old
  have nonzero : a ≠ 0 := by
    intro eq
    have hc : c = 0 := by simpa [eq,read] using atq.symm
    apply ne
    apply hw.ratio_span hv fresh kill t (c:=read b q)
    intro i
    rw [← ha]
    simp [hc,eq,read]
  have mem' : a ∈ A := mem_filter.mpr ⟨mem_univ _,nonzero,fun i si =>
    (old i si).trans atq.symm⟩
  have strict : supp a ⊂ supp b := by
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,fun bad =>
      (mem_filter.mp hi).2 ((inherit i bad).trans atq.symm)⟩,?_⟩
    intro sub
    have aj : c + read a (v j) = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (full j)
      rw [ha]
      simp [t,div_mul_cancel₀ _ (full j)]
    apply (mem_filter.mp (sub (show j ∈ supp b from mem_filter.mpr ⟨mem_univ _,hj⟩))).2
    rw [atq]
    exact eq_neg_of_add_eq_zero_right aj
  exact (card_lt_card strict).not_ge (least a mem')

assert_kernel_only Eval.distinct
assert_kernel_only Eval.spans_all
#print axioms Zakharov.Ratio.Eval.spans_all
end Zakharov.Ratio
