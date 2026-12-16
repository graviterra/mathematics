import TetraStereo.Combinatorics.TwoOutside
import TetraStereo.Combinatorics.TwoSmall

/-! # Relations on pairs of lattice marks

Encode a quartic identity as a relation on two additional labels.
Keeping the coefficients explicit also permits subtraction when
the first mark occurs in two normalized identities.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

variable [NeZero n] [Fact p.Prime]

def Rel (v : Fin n → Space p 5) (x y : Space p 5) (w : Fin n → ZMod p)
    (a d : ZMod p) : Prop :=
  ∀ l : List (Fin 5), l.length ≤ 4 →
    ∑ i, w i * mon l (v i) = a * mon l x + d * mon l y

theorem site_size_bound (ho : HollowImage b) (hv : Hollow p (cloud p b))
    (hq : Site b F q) : F.card ≤ 36 := by
  obtain ⟨z,rep⟩ := hq.peak.1
  obtain ⟨_,hr⟩ := project ho rep hv
  simpa using small_cap hr le_rfl

theorem Rel.outside (ho : HollowImage b) (hv : Hollow p (cloud p b))
    (hn : 125 ≤ n) (hq : Site b F q) (hr : Site b G r)
    {w : Fin n → ZMod p} {a d : ZMod p}
    (rel : Rel (cloud p b) (point p q) (point p r) w a d)
    (i : Fin n) (hi : i ∉ F ∪ G) : w i = 0 := by
  let V := pairCloud (cloud p b) (point p q) (point p r)
  let W (x : Option (Option (Fin n))) := x.elim (-a) (fun z => z.elim (-d) w)
  have kill : Kills V W 5 := by
    intro l hl
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [W,V,pairCloud,extend,Option.elim]
    rw [rel l (by omega)]
    ring
  let T := (F ∪ G)ᶜ
  have size : 42 < T.card := by
    have := site_size_bound ho hv hq
    have := site_size_bound ho hv hr
    have := card_union_le F G
    unfold T
    rw [card_compl,Fintype.card_fin]
    omega
  let c (l : Fin T.card) : Option (Option (Fin n)) := some (some (T.equivFin.symm l).val)
  have inj : Function.Injective c := fun _ _ e =>
    T.equivFin.symm.injective (Subtype.ext (Option.some.inj (Option.some.inj e)))
  have saf (l) : Safe V (c l) :=
    pair_safe hq hr hv (mem_compl.mp (T.equivFin.symm l).property)
  exact localize kill c inj saf size (pair_safe hq hr hv hi)

theorem single_independent (ho : HollowImage b) (hv : Hollow p (cloud p b))
    (hn : 125 ≤ n) (hq : Site b F q)
    (ne : ∀ i, cloud p b i ≠ point p q)
    {w : Fin n → ZMod p} {a : ZMod p}
    (rel : ∀ l : List (Fin 5), l.length ≤ 4 →
      ∑ i, w i * mon l (cloud p b i) = a * mon l (point p q)) :
    (∀ i, w i = 0) ∧ a = 0 := by
  have both : Rel (cloud p b) (point p q) (point p q) w a 0 := by
    intro l hl
    simp [rel l hl]
  have hz (i) (hi : i ∉ F) : w i = 0 := both.outside ho hv hn hq hq i (by simpa)
  let W (x : Option (Fin n)) := x.elim (-a) w
  have kill : Kills (extend (cloud p b) (point p q)) W 5 := by
    intro l hl
    rw [Fintype.sum_option]
    simp only [W,extend,Option.elim,rel l (by omega),neg_mul,neg_add_cancel]
  obtain ⟨z,rep⟩ := hq.peak.1
  obtain ⟨t,ht⟩ := project ho rep hv
  have sub : Hollow p (fun i : ↥F => cloud p b i.val) :=
    fun u e i j => Subtype.ext (hv (fun l => (u l).val) e i j)
  have zero (i : Fin n) : w i = 0 := by
    by_cases h : i ∈ F
    · exact flat_elimination_small sub (fun i => ne i.val) t ht
        (w:=fun x => w x.val) (cut kill hz t) ⟨i,h⟩
    · exact hz i h
  exact ⟨zero,by simpa [zero,mon,eq_comm] using rel [] (by simp)⟩

assert_kernel_only Rel.outside
assert_kernel_only single_independent
end Zakharov.Lattice
