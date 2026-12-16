import TetraStereo.Combinatorics.TwoPrime
import TetraStereo.Combinatorics.TwoExposeSite
import TetraStereo.Combinatorics.TwoAlign
import TetraStereo.Combinatorics.TwoDrop
import TetraStereo.Combinatorics.TwoCover

/-! # Excluding 125 labels in dimension five

Three maximal carriers yield two comparisons with a common reference.
Their cubic consequences first make every pair of vertices private to
at most one carrier. The midpoint of two labels of the same parity can
then serve as the reference, contradicting cubic separation.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

theorem site_test [NeZero n] (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 125 ≤ n)
    (hq : Site b F q) (hr : Site b G r) (fg : F ≠ G) :
    (∀ i ∈ F, ∀ j ∈ F, i ∈ G → j ∈ G → i = j) ∧
    (∀ i ∈ F, ∀ j ∈ F, (∀ l, b l i + b l j = q l + q l) → False) := by
  obtain ⟨H,s,hs,hf,hg⟩ := next_site ho hu hn F G
  obtain ⟨f,fa,fF,fq,fr,fs⟩ := site_expose hq hr hs fg.symm hf
  obtain ⟨g,ga,gG,gr,gq,gs⟩ := site_expose hr hq hs fg hg
  obtain ⟨k,ka,kH,ks,kq,kr⟩ := site_expose hs hq hr hf.symm hg.symm
  obtain ⟨D,hD⟩ := two_prime fa ga ka fF gG kH fq gr ks fr fs gq gs kq kr
  obtain ⟨N,hN⟩ := eventual_reduction hu
  obtain ⟨A,hA⟩ := hq.eventual hu
  obtain ⟨B,hB⟩ := hr.eventual hu
  obtain ⟨C,hC⟩ := hs.eventual hu
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (3 + D + N + A + B + C)
  letI := Fact.mk pr
  have hv := hN p (by omega) pr
  obtain ⟨f',g',k',af,ag,ak,fV,gV,kV,fq',gr',ks',gq',kq',fr',det⟩ := hD p (by omega)
  obtain ⟨c,eg,ek⟩ := two_weights ho hv hn hq hr hs (hB p (by omega)) (hC p (by omega))
    ag ak gV kV gr' ks' gq' kq'
  have sub : Hollow p (fun i : ↥F => cloud p b i.val) :=
    fun u e i j => Subtype.ext (hv (fun l => (u l).val) e i j)
  obtain ⟨share,mid⟩ := two_drop (c:=c) sub (fun i => hA p (by omega) i.val)
    af ag ak (fun i => fV i.val i.property) fq' fr' gr' ks' gq' kq' det eg ek
  constructor
  · intro i hi j hj gi gj
    exact congrArg Subtype.val (share ⟨i,hi⟩ ⟨j,hj⟩ (gV i gi) (gV j gj))
  · intro i hi j hj eq
    have two : (2 : ZMod p) ≠ 0 := by
      have lt : 2 < p := by omega
      simpa using (show ((2 : ℕ) : ZMod p) ≠ 0 from
        fun h => lt.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h)))
    apply mid two ⟨i,hi⟩ ⟨j,hj⟩
    funext l
    change (b l i : ZMod p) + (b l j : ZMod p) = (q l : ZMod p) + (q l : ZMod p)
    rw [←Int.cast_add,←Int.cast_add,eq]

theorem exclude_125 [NeZero n] (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) : n ≤ 124 := by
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

theorem upper_124 : L 5 ≤ 124 := by
  by_contra! hn
  letI : NeZero (L 5) := ⟨by omega⟩
  obtain ⟨X,h⟩ := lAttained 5
  obtain ⟨b,ho,hu⟩ := normalize h (by omega)
  exact hn.not_ge (exclude_125 ho hu)

theorem interval_124 : 42 ≤ L 5 ∧ L 5 ≤ 124 := ⟨edel,upper_124⟩

assert_kernel_only site_test
assert_kernel_only exclude_125
assert_kernel_only upper_124
assert_kernel_only interval_124
#print axioms Zakharov.Lattice.interval_124
end Zakharov.Lattice
