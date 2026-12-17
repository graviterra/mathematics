import TetraStereo.Combinatorics.NarrowAlign
import TetraStereo.Combinatorics.InteriorProject

/-! # At most 33 labels in dimension four

Three nontrivial supports give two compatible cubic comparisons. Their
quadratic consequences force intersections to have at most one vertex
and prohibit any private marker at a midpoint. Equal parity then supplies
just such a midpoint.
-/

namespace Zakharov.Lattice.Narrow
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 4 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 4 → ℤ}

theorem site_test [NeZero n] (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 34 ≤ n)
    (hq : Site b F q) (hr : Site b G r) (fg : F ≠ G) :
    (∀ i ∈ F, ∀ j ∈ F, i ∈ G → j ∈ G → i = j) ∧
    (∀ i ∈ F, ∀ j ∈ F, (∀ l, b l i + b l j = q l + q l) → False) := by
  obtain ⟨H,s,hs,hf,hg⟩ := next_site ho hu hn F G
  obtain ⟨f,fa,fF,fq,fr,fs⟩ := site_expose hq.lifted hr.lifted hs.lifted fg.symm hf
  obtain ⟨g,ga,gG,gr,gq,gs⟩ := site_expose hr.lifted hq.lifted hs.lifted fg hg
  obtain ⟨k,ka,kH,ks,kq,kr⟩ := site_expose hs.lifted hq.lifted hr.lifted hf.symm hg.symm
  obtain ⟨D,hD⟩ := two_prime fa ga ka fF gG kH fq gr ks fr fs gq gs kq kr
  obtain ⟨N,hN⟩ := eventual_reduction hu
  obtain ⟨A,hA⟩ := hq.eventual hu
  obtain ⟨B,hB⟩ := hr.eventual hu
  obtain ⟨C,hC⟩ := hs.eventual hu
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (3 + D + N + A + B + C)
  letI := Fact.mk pr
  have hv := hN p (by omega) pr
  obtain ⟨f',g',k',af,ag,ak,fV,gV,kV,fq',gr',ks',gq',kq',fr',det⟩ := hD p (by omega)
  let lF (x : Space p 4) := f' (pad x)
  let lG (x : Space p 4) := g' (pad x)
  let lH (x : Space p 4) := k' (pad x)
  have gg (i) (h : i ∈ G) : lG (cloud p b i) = 0 := by
    unfold lG
    rw [pad_cloud]
    exact gV i h
  have kk (i) (h : i ∈ H) : lH (cloud p b i) = 0 := by
    unfold lH
    rw [pad_cloud]
    exact kV i h
  have gr0 : lG (point p r) = 0 := by unfold lG; rw [pad_point]; exact gr'
  have ks0 : lH (point p s) = 0 := by unfold lH; rw [pad_point]; exact ks'
  have gq1 : lG (point p q) = 1 := by unfold lG; rw [pad_point]; exact gq'
  have kq1 : lH (point p q) = 1 := by unfold lH; rw [pad_point]; exact kq'
  obtain ⟨c,eg,ek⟩ := two_weights ho hu hv hn hq hr hs (hB p (by omega)) (hC p (by omega))
    (restrict_form ag) (restrict_form ak) gg kk gr0 ks0 gq1 kq1
  have sub : Hollow p (fun i : ↥F => cloud p b i.val) :=
    fun u e i j => Subtype.ext (hv (fun l => (u l).val) e i j)
  have ff (i : ↥F) : lF (cloud p b i.val) = 0 := by
    unfold lF
    rw [pad_cloud]
    exact fV i.val i.property
  have fq0 : lF (point p q) = 0 := by unfold lF; rw [pad_point]; exact fq'
  have fr0 : lF (point p r) ≠ 0 := by unfold lF; rw [pad_point]; exact fr'
  have non : lF (point p r) * lG (point p s) + lF (point p s) * lH (point p r) ≠ 0 := by
    simp only [lF,lG,lH,pad_point]
    exact det
  obtain ⟨share,mid⟩ := two_drop (f:=lF) (g:=lG) (k:=lH) (c:=c)
    sub (fun i => hA p (by omega) i.val) (restrict_form af) (restrict_form ag)
    (restrict_form ak) ff fq0 fr0 gr0 ks0 gq1 kq1 non eg ek
  constructor
  · intro i hi j hj gi gj
    exact congrArg Subtype.val (share ⟨i,hi⟩ ⟨j,hj⟩ (gg i gi) (gg j gj))
  · intro i hi j hj eq
    have two : (2 : ZMod p) ≠ 0 := by
      have lt : 2 < p := by omega
      simpa using (show ((2 : ℕ) : ZMod p) ≠ 0 from
        fun h => lt.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h)))
    apply mid two ⟨i,hi⟩ ⟨j,hj⟩
    funext l
    change (b l i : ZMod p) + (b l j : ZMod p) = (q l : ZMod p) + (q l : ZMod p)
    rw [←Int.cast_add,←Int.cast_add,eq]

theorem exclude_34 [NeZero n] (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) : n ≤ 33 := by
  by_contra! hn
  have share {F G} (hf : Peak b F) (hg : Peak b G) (fg : F ≠ G) :
      ∀ i ∈ F, ∀ j ∈ F, i ∈ G → j ∈ G → i = j := by
    intro i hi j hj gi gj
    by_contra ne
    obtain ⟨q,hq⟩ := hf.1
    obtain ⟨r,hr⟩ := hg.1
    have qf := full_site hf hq (one_lt_card_iff.mpr ⟨i,j,hi,hj,ne⟩)
    have rg := full_site hg hr (one_lt_card_iff.mpr ⟨i,j,gi,gj,ne⟩)
    exact ne ((site_test ho hu hn qf rg fg).1 i hi j hj gi gj)
  obtain ⟨F,q,hq,i,hi,j,hj,eq⟩ := pair_site share hn
  obtain ⟨G,r,hr,gf,_⟩ := next_site ho hu hn F F
  exact (site_test ho hu hn hq hr gf.symm).2 i hi j hj eq

theorem finite_cap {X : Configuration (Fin n) 4} (hu : UnitConfig X) : n ≤ 33 := by
  by_contra! many
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨f,hf⟩ := Last.family_of_integral hu
  obtain ⟨k,⟨B⟩⟩ := f.integral_base ⟨0,by omega⟩
  have h : UnitConfig (fun i j => B.b j i) := by
    intro w hw
    apply hu w
    intro j
    have g : f.Global (fun i => X i j) :=
      hf _ ⟨0,fun t => if t = j then 1 else 0,fun i => by simp⟩
    obtain ⟨c,a,ha⟩ := B.span _ g
    have gen : Generated (fun i j => B.b j i) (fun _ => True) (fun i => X i j) :=
      ⟨1,c,one_ne_zero,a,fun i _ => by rw [one_mul]; exact ha i⟩
    exact gen.agrees (fun _ => trivial) hw
  have le := B.free.dim_le B.mem
  have hk : k = 4 := by
    by_contra ne
    obtain ⟨M,hM⟩ := eventual_reduction h
    obtain ⟨p,ph,pr⟩ := Nat.exists_infinite_primes M
    letI := Fact.mk pr
    have size := cap (hM p ph pr)
    unfold Tests at size
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin,Fintype.card_fin] at size
    have small : k ≤ 3 := by omega
    interval_cases k <;> norm_num [Nat.choose] at size <;> omega
  subst k
  letI : NeZero n := ⟨by omega⟩
  exact many.not_ge (exclude_34 B.hollow h)

assert_kernel_only site_test
assert_kernel_only exclude_34
assert_kernel_only finite_cap
end Zakharov.Lattice.Narrow

namespace Zakharov.Lattice
open Finset Family
variable {n : ℕ}
theorem small_cap_33 {ι : Type} [Fintype ι] {X : Configuration ι 4} (hu : UnitConfig X) :
    Fintype.card ι ≤ 33 :=
  Narrow.finite_cap (unit_reindex hu (Fintype.equivFin ι).symm.toEmbedding)

theorem upper_four_33 : L 4 ≤ 33 := by
  obtain ⟨_,hu⟩ := lAttained 4
  exact Narrow.finite_cap hu

theorem peak_cap_33 {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)}
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hf : Peak b F) :
    F.card ≤ 33 := by
  by_cases large : 1 < F.card
  · obtain ⟨q,rep⟩ := hf.1
    obtain ⟨_,h,_⟩ := interior_project ho hu (full_site hf rep large)
    simpa using small_cap_33 h
  omega

assert_kernel_only small_cap_33
assert_kernel_only upper_four_33
assert_kernel_only peak_cap_33
#print axioms Zakharov.Lattice.upper_four_33
#print axioms Zakharov.Lattice.peak_cap_33
end Zakharov.Lattice
