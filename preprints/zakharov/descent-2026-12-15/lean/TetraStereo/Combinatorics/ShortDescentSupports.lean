import TetraStereo.Combinatorics.ShortDescentSlopeRatio
import TetraStereo.Combinatorics.ShortDescentRay

/-!
# Directions forced by the actual list sums

A list is silent when all three base coordinates sum to zero.
On a support, test a direction against every silent list using a
subset of the support. If two independent directions give prime
values, a two-by-two determinant will suffice. Otherwise an active
support forces a unique projective direction.
-/
namespace Zakharov.Transport.Plane
open Finset

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def point (B : ι → Fin 3 → ZMod p) (X : ι → Fin 2 → K) (i : ι) : Fin 5 → K :=
  Fin.append (fun j => algebraMap (ZMod p) K (B i j)) (X i)

def Silent (B : ι → Fin 3 → ZMod p) (f : Fin p → ι) : Prop :=
  ∀ j, ∑ i, B (f i) j = 0

def pair (u v : Fin 2 → K) : K := u 0 * v 0 + u 1 * v 1

def total (X : ι → Fin 2 → K) (f : Fin p → ι) (j : Fin 2) : K :=
  ∑ i, X (f i) j

def On (B : ι → Fin 3 → ZMod p) (X : ι → Fin 2 → K) (S : Finset ι)
    (u : Fin 2 → K) : Prop :=
  ∀ g : Fin p → ι, (∀ i, g i ∈ S) → Silent B g →
    ∃ r : ZMod p, pair u (total X g) = algebraMap (ZMod p) K r

def Forced (B : ι → Fin 3 → ZMod p) (X : ι → Fin 2 → K) (S : Finset ι)
    (u : Fin 2 → K) : Prop :=
  On B X S u ∧ ∀ v, On B X S v → wedge u v = 0

variable {B : ι → Fin 3 → ZMod p} {X : ι → Fin 2 → K} {S T : Finset ι}
  {u v : Fin 2 → K}

theorem On.restrict (h : On B X S u) (hT : T ⊆ S) : On B X T u :=
  fun g hg => h g (fun i => hT (hg i))

theorem Forced.incomparable (hu : Forced B X S u) (hv : Forced B X T v)
    (ne : wedge u v ≠ 0) : ¬ S ⊆ T ∧ ¬ T ⊆ S := by
  refine ⟨fun le => ne (hu.2 _ (hv.1.restrict le)),fun le => ne ?_⟩
  have h := hv.2 _ (hu.1.restrict le)
  unfold wedge at *
  linear_combination -h

omit [Fact p.Prime] [Algebra (ZMod p) K] in
theorem pair_sum (u : Fin 2 → K) (X : ι → Fin 2 → K) (f : Fin p → ι) :
    ∑ i, pair u (X (f i)) = pair u (total X f) := by
  simp [pair,total,sum_add_distrib,mul_sum]

variable [DecidableEq ι]

def Active (B : ι → Fin 3 → ZMod p) (S : Finset ι) : Prop :=
  ∃ f : Fin p → ι, univ.image f = S ∧ Silent B f ∧ ∃ i j, f i ≠ f j

theorem obtain_direction (h : Readout p (point B X)) (f : Fin p → ι)
    (hf : univ.image f = S) (hz : Silent B f) (mix : ∃ i j, f i ≠ f j) :
    ∃ u, On B X S u ∧ pair u (total X f) ≠ 0 := by
  obtain ⟨r,⟨c,t,e⟩,ne⟩ := h f mix
  let u (j : Fin 2) := t (Fin.natAdd 3 j)
  let v (j : Fin 3) := t (Fin.castAdd 2 j)
  have hr (i) : algebraMap (ZMod p) K (r i) = c +
      (∑ j, v j * algebraMap (ZMod p) K (B (f i) j)) + 1 * pair u (X (f i)) := by
    rw [e,Fin.sum_univ_add (a:=3) (b:=2)]
    simp [v,u,pair,point,Fin.sum_univ_two,add_assoc]
  have sums (g : Fin p → ι) (hg : ∀ i, g i ∈ S) (hs : Silent B g) :
      ∃ a : ZMod p, pair u (total X g) = algebraMap (ZMod p) K a := by
    have pre (i) : ∃ j, f j = g i := by
      obtain ⟨j,_,hj⟩ := mem_image.mp (show g i ∈ univ.image f by rw [hf]; exact hg i)
      exact ⟨j,hj⟩
    choose k hk using pre
    have he := Ray.read_sum (x:=fun i => pair u (X i)) (a:=1) (c:=c) (v:=v) (r:=r ∘ k) hs
      (fun i => by simpa only [Function.comp_apply,hk] using hr (k i))
    rw [one_mul,pair_sum] at he
    exact ⟨_,he.symm⟩
  refine ⟨u,sums,fun bad => ne ?_⟩
  apply (algebraMap (ZMod p) K).injective
  rw [Ray.read_sum (x:=fun i => pair u (X i)) hz hr,one_mul,pair_sum,bad,map_zero]

theorem nonvanishing (h : Readout p (point B X)) (f : Fin p → ι)
    (hz : Silent B f) (mix : ∃ i j, f i ≠ f j) : total X f ≠ 0 := by
  obtain ⟨u,_,ne⟩ := obtain_direction h f rfl hz mix
  intro e
  exact ne (by simp [e,pair])

theorem Forced.detects (h : Readout p (point B X)) (hu : Forced B X S u) (nu : u ≠ 0)
    (f : Fin p → ι) (hf : univ.image f = S) (hz : Silent B f) (mix : ∃ i j, f i ≠ f j) :
    ∃ r : ZMod p, r ≠ 0 ∧ pair u (total X f) = algebraMap (ZMod p) K r := by
  obtain ⟨r,hr⟩ := hu.1 f (fun i => hf ▸ mem_image_of_mem _ (mem_univ i)) hz
  refine ⟨r,fun e => ?_,hr⟩
  obtain ⟨v,hv,nv⟩ := obtain_direction h f hf hz mix
  have el := hu.2 _ hv
  rw [e,map_zero] at hr
  apply nu
  funext j
  apply (mul_eq_zero.mp (show u j * pair v (total X f) = 0 from ?_)).resolve_right nv
  unfold pair at *
  unfold wedge at el
  fin_cases j
  · change u 0 * _ = _
    linear_combination v 0 * hr + total X f 1 * el
  · change u 1 * _ = _
    linear_combination v 1 * hr - total X f 0 * el

assert_kernel_only Forced.incomparable
assert_kernel_only obtain_direction
assert_kernel_only nonvanishing
assert_kernel_only Forced.detects
end Zakharov.Transport.Plane
