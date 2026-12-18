import TetraStereo.Combinatorics.GeoClassFew

/-! # Tetrahedral localization and the four deficient facets -/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {n : ℕ} {f : Family 5 n}

def facet (c : Fin n → Fin 4 → Fin 4) (j : Fin 4) : Support (Fin n) := fun i => c i j = 0
def tetraCoord (c : Fin n → Fin 4 → Fin 4) (i : Fin n) (j : Fin 4) : ℤ := (c i j).val

variable (B : Base f 3) (c : Fin n → Fin 4 → Fin 4)
  (mass : ∀ i, ∑ j, (c i j).val = 3)
  (gen : ∀ j, Generated (fun i k => B.b k i) (fun _ => True) (fun i => tetraCoord c i j))

include mass gen in
theorem Base.facet_cover (w : Comparison (Fin n)) (hw : ∀ j, w.agrees (B.b j)) :
    ∃ j, w.On (facet c j) := by
  by_contra! hn
  have lower (j : Fin 4) : (w.len : ℤ) ≤ ∑ i, tetraCoord c (w.left i) j := by
    obtain ⟨z,hz⟩ := ((gen j).agrees (w := w) (fun _ => trivial) hw).integral
    have nonneg (i : Fin w.len) : 0 ≤ tetraCoord c (w.left i) j := Int.natCast_nonneg _
    have h := hn j
    unfold Comparison.On facet at h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    have hp : 0 < tetraCoord c (w.left i) j := by unfold tetraCoord; omega
    have hsum : 0 < ∑ i, tetraCoord c (w.left i) j :=
      sum_pos' (fun i _ => nonneg i) ⟨i,mem_univ _,hp⟩
    dsimp only at hz
    rw [hz] at hsum ⊢
    have hz' : 1 ≤ z := Int.add_one_le_of_lt (pos_of_mul_pos_right hsum (Int.natCast_nonneg _))
    simpa using mul_le_mul_of_nonneg_left hz' (Int.natCast_nonneg w.len)
  have ht := sum_le_sum (s := univ) (fun j _ => lower j)
  have hm (i : Fin n) : ∑ j, tetraCoord c i j = 3 := by
    unfold tetraCoord
    exact_mod_cast mass i
  rw [sum_comm (f := fun j i => tetraCoord c (w.left i) j)] at ht
  simp only [hm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  obtain ⟨i,_,_⟩ := w.mixed
  have hp : (0 : ℤ) < w.len := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  linarith

include mass gen in
theorem Base.facet_deficient (big : L 5 < n)
    (gain : ∀ j, ∃ r, f.data (facet c j) r ∧ ¬ Generated (fun i k => B.b k i) (facet c j) r) :
    ∀ j, ¬ f.TwoGain B.b (facet c j) := by
  intro j hj
  exact big.not_ge (f.fourPatches B.b B.mem B.free (facet c)
    (B.facet_cover c mass gen) (fun k _ => gain k) ⟨j,hj⟩)

def Corners (c : Fin n → Fin 4 → Fin 4) :=
  ∀ k : Fin 4, ∃ i, ∀ l, (c i l).val = if k = l then 3 else 0

/-- A signed representation of the facet center. Occupancy of the
center is a special case. -/
def InLattice (c : Fin n → Fin 4 → Fin 4) (j : Fin 4) :=
  ∃ a : Subtype (facet c j) → ℤ, (∑ i, a i) = 1 ∧
    ∀ k, ∑ i, a i * tetraCoord c i.val k = if k = j then 0 else 1

include mass in
/-- Three copies of each label, supplemented by its deficits in the
three corner coordinates, give a uniform center of mass on the facet. -/
theorem facet_comparison (j : Fin 4) (hc : Corners c) (hq : InLattice c j) :
    ∃ w : Comparison (Fin n), w.imageSupport = facet c j ∧
      ∀ k, w.agrees (fun i => tetraCoord c i k) := by
  choose v hv using hc
  let I := Subtype (facet c j)
  let d (k : Fin 4) := if k = j then 0 else ∑ i : I, (3 - (c i.val k).val)
  let Ω := (I × Fin 3) ⊕ (Σ k, Fin (d k))
  let A : Ω → Fin n := Sum.elim (fun i => i.1.val) (fun t => v t.1)
  have mem (t : Ω) : facet c j (A t) := by
    cases t with
    | inl i => exact i.1.property
    | inr t =>
      have hn : t.1 ≠ j := by
        have hp := t.2.isLt
        intro he
        simp [d,he] at hp
      apply Fin.ext
      exact (hv t.1 j).trans (if_neg hn)
  have sums (k : Fin 4) : ∑ t, tetraCoord c (A t) k =
      9 * (Fintype.card I : ℤ) * (if k = j then 0 else 1) := by
    by_cases hk : k = j
    · subst k
      have hz (t : Ω) : tetraCoord c (A t) j = 0 := by
        have e : c (A t) j = 0 := mem t
        simp [tetraCoord,e]
      simp [hz]
    have hd : (d k : ℤ) = ∑ i : I, (3 - tetraCoord c i.val k) := by
      unfold d
      rw [if_neg hk,Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      rw [Nat.cast_sub (by have := (c i.val k).isLt; omega)]
      simp [tetraCoord]
    have hv' (l : Fin 4) : tetraCoord c (v l) k = if l = k then 3 else 0 := by
      simp [tetraCoord,hv]
    dsimp only [Ω]
    have corr (l : Fin 4) :
        (∑ _ : Fin (d l), tetraCoord c (v l) k) = if l = k then (d k : ℤ) * 3 else 0 := by
      by_cases e : l = k
      · subst l; simp [hv']
      · simp [e,hv']
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
    change (∑ i : I, ∑ _ : Fin 3, tetraCoord c i.val k) +
      (∑ l, ∑ _ : Fin (d l), tetraCoord c (v l) k) = _
    simp only [corr]
    simp [hk,hd,sum_sub_distrib,←mul_sum]
    ring
  have hm (i : Fin n) : ∑ k, tetraCoord c i k = 3 := by
    unfold tetraCoord
    exact_mod_cast mass i
  have len : (Fintype.card Ω : ℤ) = 9 * (Fintype.card I : ℤ) := by
    have ht := sum_comm (s := univ) (t := univ)
      (f := fun k t => tetraCoord c (A t) k)
    have eq (k : Fin 4) : (if k = j then (0:ℤ) else 1) = 1 - (if k = j then 1 else 0) := by
      split <;> simp
    simp only [sums,hm,eq,←mul_sum,sum_sub_distrib] at ht
    simp at ht
    linarith
  obtain ⟨a,ha,he⟩ := hq
  let e := (Fintype.equivFin Ω).symm
  have onto (i : I) : ∃ t, A (e t) = i.val :=
    ⟨e.symm (.inl (i,0)),by rw [e.apply_symm_apply]; rfl⟩
  have mix : ∃ t u, A (e t) ≠ A (e u) := by
    obtain ⟨k,hk⟩ := exists_ne j
    have third : ∀ j k : Fin 4, ∃ l, l ≠ j ∧ l ≠ k := by decide
    obtain ⟨l,hl⟩ := third j k
    have m (r : Fin 4) (h : r ≠ j) : facet c j (v r) := Fin.ext ((hv r j).trans (if_neg h))
    obtain ⟨t,ht⟩ := onto ⟨v k,m k hk⟩
    obtain ⟨u,hu⟩ := onto ⟨v l,m l hl.1⟩
    refine ⟨t,u,?_⟩
    change A (e t) = v k at ht
    change A (e u) = v l at hu
    rw [ht,hu]
    intro h
    have h₀ := hv k k
    rw [h,hv,if_neg hl.2,if_pos rfl] at h₀
    contradiction
  let w : Comparison (Fin n) :=
    ⟨Fintype.card Ω,fun i => A (e i),mix,I,Subtype.val,onto,a,ha⟩
  refine ⟨w,?_,?_⟩
  · funext i
    apply propext
    constructor
    · rintro ⟨t,rfl⟩
      exact mem (e t)
    · intro hi
      exact onto ⟨i,hi⟩
  · intro k
    change (∑ i, tetraCoord c (A (e i)) k) =
      (Fintype.card Ω : ℤ) * ∑ i : I, a i * tetraCoord c i.val k
    rw [e.sum_comp (fun t => tetraCoord c (A t) k),sums,len,he]

theorem lattice_of_center (j : Fin 4)
    (hq : ∃ i, ∀ k, (c i k).val = if k = j then 0 else 1) : InLattice c j := by
  obtain ⟨i,hi⟩ := hq
  have hf : facet c j i := Fin.ext ((hi j).trans (if_pos rfl))
  let q : Subtype (facet c j) := ⟨i,hf⟩
  refine ⟨fun x => if x = q then 1 else 0,by simp,fun k => ?_⟩
  simp [q,tetraCoord,hi]

include mass in
theorem Base.facet_gain (j : Fin 4) (hc : Corners c) (hq : InLattice c j)
    (back : ∀ k, Generated (tetraCoord c) (facet c j) (B.b k)) :
    ∃ r, f.data (facet c j) r ∧ ¬ Generated (fun i k => B.b k i) (facet c j) r := by
  obtain ⟨w,hI,hw⟩ := facet_comparison c mass j hc hq
  have onFace : w.On (facet c j) := by
    rw [← hI]
    exact fun i => ⟨i,rfl⟩
  rw [← hI]
  exact f.forced_gain w (fun k => (back k).agrees onFace hw)

assert_kernel_only Base.facet_gain
assert_kernel_only lattice_of_center
assert_kernel_only facet_comparison
assert_kernel_only Base.facet_cover
assert_kernel_only Base.facet_deficient
end Zakharov.Family
