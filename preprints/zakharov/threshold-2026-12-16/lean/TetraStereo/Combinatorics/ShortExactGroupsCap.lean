import TetraStereo.Combinatorics.ShortExactGroupsRow

/-!
# The site cap follows from local readings alone

On a single site the entire fiber can be visited by one silent mixed
list whenever such a list exists. There is therefore only one maximal
support and all its essential directions agree up to scaling. Project
and then discard the three constant coordinates.
-/
namespace Zakharov.Transport.Plane
open Finset Short EmptySimplexPacking

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {B : ι → Fin 3 → ZMod p} {X : ι → Fin 2 → K} [Fintype ι]

theorem Essential.constant [DecidableEq ι] (size : Fintype.card ι ≤ p)
    (b : Fin 3 → ZMod p) (same : ∀ i, B i = b) {u : Fin 2 → K}
    (h : Essential B X u) : Forced B X univ u := by
  obtain ⟨_,S,⟨⟨f,_,_,a,c,ne⟩,maximal⟩,forced⟩ := h
  letI : Nonempty ι := ⟨f a⟩
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size)
  let g := Function.invFun e
  have hg : Function.LeftInverse g e := Function.leftInverse_invFun e.injective
  have act : Active B univ := by
    refine ⟨g,?_,?_,e (f a),e (f c),?_⟩
    · ext i
      exact iff_of_true (mem_image.mpr ⟨e i,mem_univ _,hg i⟩) (mem_univ _)
    · intro j
      simp [same,nsmul_eq_mul]
    · rwa [hg,hg]
  exact maximal _ (subset_univ _) act ▸ forced

theorem constant_cap [Finite K] (hp : 3 * 2 ^ Fintype.card ι < p)
    (b : Fin 3 → ZMod p) (same : ∀ i, B i = b) (h : Readout p (point B X)) :
    Fintype.card ι ≤ weak p 2 := by
  classical
  have size : Fintype.card ι ≤ p := by
    have hpow := Nat.lt_two_pow_self (n := Fintype.card ι)
    omega
  have hc : Compatible B X := by
    intro x _ z _ hx _ hz _ ne
    exact (ne ((hx.constant size b same).2 z (hz.constant size b same).1)).elim
  obtain ⟨U,φ,_,hY⟩ := direct hp h hc
  let Y := projected B X U φ
  let e := (Fintype.equivFin ι).symm
  refine (wSizes_iff Fact.out).mp ⟨fun i j => Y (e i) (Fin.natAdd 3 j),?_⟩
  intro f zero i j
  apply e.injective
  apply hY (e ∘ f) _ i j
  funext k
  cases k using Fin.addCases (m:=3) (n:=2) with
  | left k => simp [sum_apply,projected,same,nsmul_eq_mul]
  | right k =>
    simpa only [Function.comp_apply,Y,sum_apply,Pi.zero_apply] using congrFun zero k

theorem site_cap [Finite K] (hp : 3 * 2 ^ Fintype.card ι < p)
    (h : Readout p (point B X)) (b : Fin 3 → ZMod p) :
    (univ.filter fun i => B i = b).card ≤ weak p 2 := by
  let S := univ.filter fun i => B i = b
  let e : S ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  have hs : 3 * 2 ^ Fintype.card S < p := (Nat.mul_le_mul_left _ (Last.power
    (Fintype.card_le_of_injective e e.injective))).trans_lt hp
  have hc := constant_cap (B:=B ∘ e) (X:=X ∘ e) hs b
    (fun i => (mem_filter.mp i.property).2) (h.restrict e)
  rw [Fintype.card_coe] at hc
  exact hc

assert_kernel_only Essential.constant
assert_kernel_only constant_cap
assert_kernel_only site_cap
#print axioms Zakharov.Transport.Plane.site_cap
end Zakharov.Transport.Plane
