import TetraStereo.Combinatorics.ShortDescentObstruction

/-!
# Replacing isolated sites

Choose separate prime-field realizations for each fixed site. Keep
the residual coordinates unchanged on each specified group that
contains two different sites. Outside these groups, the new coordinates
detect every mixed silent list and carry two independent directions.
-/
namespace Zakharov.Transport.Plane
open Finset

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {B : ι → Fin 3 → ZMod p} {X Y : ι → Fin 2 → K} {S : Finset ι}

def Spread (B : ι → Fin 3 → ZMod p) (S : Finset ι) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, B i ≠ B j

/-- Each group contains every label at any site it meets. -/
def Saturated (B : ι → Fin 3 → ZMod p) (G : Finset ι → Prop) : Prop :=
  ∀ T, G T → ∀ i ∈ T, ∀ j, B i = B j → j ∈ T

theorem On.agree {u : Fin 2 → K} (hx : On B X S u)
    (he : ∀ i ∈ S, X i = Y i) : On B Y S u := by
  intro f hf hs
  have eq : total Y f = total X f := by
    funext j
    exact sum_congr rfl fun i _ => congrFun (he _ (hf i)).symm j
  rw [eq]
  exact hx f hf hs

theorem Forced.agree {u : Fin 2 → K} (hx : Forced B X S u)
    (he : ∀ i ∈ S, X i = Y i) : Forced B Y S u :=
  ⟨hx.1.agree he,fun v hv => hx.2 v (hv.agree fun i hi => (he i hi).symm)⟩

private theorem two_of_site (R : ι → Fin 2 → ZMod p)
    (he : ∀ i ∈ S, ∀ j, Y i j = algebraMap (ZMod p) K (R i j)) :
    ∃ u v, On B Y S u ∧ On B Y S v ∧ wedge u v ≠ 0 := by
  have h (j : Fin 2) (f : Fin p → ι) (hf : ∀ i, f i ∈ S) :
      total Y f j = algebraMap (ZMod p) K (∑ i, R (f i) j) := by
    rw [map_sum]
    exact sum_congr rfl fun i _ => he _ (hf i) j
  exact ⟨![1,0],![0,1],fun f hf _ => ⟨∑ i, R (f i) 0,by simpa [pair] using h 0 f hf⟩,
    fun f hf _ => ⟨∑ i, R (f i) 1,by simpa [pair] using h 1 f hf⟩,by simp [wedge]⟩

variable [Fintype ι]

omit [Algebra (ZMod p) K] in
theorem site_values
    (cap : ∀ b, (univ.filter fun i => B i = b).card ≤ weak p 2) :
    ∃ R : ι → Fin 2 → ZMod p, ∀ f : Fin p → ι,
      (∃ i j, f i ≠ f j) → (∀ i j, B (f i) = B (f j)) →
      ∃ j, ∑ i, R (f i) j ≠ 0 := by
  let A (b : Fin 3 → ZMod p) := univ.filter fun i => B i = b
  have good (b) : ∃ Z : A b → Fin 2 → ZMod p, EmptySimplexPacking.Hollow p Z := by
    let e := Fintype.equivFin (A b)
    have h : Fintype.card (A b) ≤ weak p 2 := by rw [Fintype.card_coe]; exact cap b
    obtain ⟨Z,hZ⟩ := (Short.wSizes_iff Fact.out).mpr h
    exact ⟨Z ∘ e,fun f hf i j => e.injective (hZ (e ∘ f) hf i j)⟩
  choose Z hz using good
  have mem (i b) (h : B i = b) : i ∈ A b := mem_filter.mpr ⟨mem_univ _,h⟩
  let R (i : ι) := Z (B i) ⟨i,mem i (B i) rfl⟩
  have eq (i b) (h : B i = b) : R i = Z b ⟨i,mem i b h⟩ := by subst b; rfl
  refine ⟨R,?_⟩
  rintro f ⟨s,t,ne⟩ same
  let g (i : Fin p) : A (B (f s)) := ⟨f i,mem (f i) _ (same i s)⟩
  have hn : ∑ i, Z (B (f s)) (g i) ≠ 0 :=
    fun e => ne (congrArg Subtype.val (hz _ g e s t))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  refine ⟨j,fun h => hj ?_⟩
  rw [sum_apply]
  exact (sum_congr rfl fun i _ => congrFun (eq (f i) _ (same i s)).symm j).trans h

variable [DecidableEq ι]

def CoversSpread (B : ι → Fin 3 → ZMod p) (G : Finset ι → Prop) : Prop :=
  ∀ S, Apex B S → Spread B S → ∃ T, G T ∧ S ⊆ T

theorem replace_sites (h : Readout p (point B X))
    (cap : ∀ b, (univ.filter fun i => B i = b).card ≤ weak p 2)
    (G : Finset ι → Prop) (cover : CoversSpread B G) (closed : Saturated B G) :
    ∃ Y : ι → Fin 2 → K, Readout p (point B Y) ∧
      (∀ T, G T → Spread B T → ∀ i ∈ T, X i = Y i) ∧
      ∀ u, Essential B Y u → ∃ S T, Apex B S ∧ Forced B X S u ∧
        G T ∧ Spread B T ∧ S ⊆ T := by
  classical
  obtain ⟨R,hr⟩ := site_values cap
  let fixed (i : ι) := ∃ T, G T ∧ Spread B T ∧ i ∈ T
  let Y (i : ι) := if fixed i then X i else fun j => algebraMap (ZMod p) K (R i j)
  have keep (T) (ht : G T) (sp : Spread B T) (i) (hi : i ∈ T) : X i = Y i :=
    (if_pos (show fixed i from ⟨T,ht,sp,hi⟩)).symm
  have cases (S) (hs : Apex B S) :
      (∃ T, G T ∧ Spread B T ∧ S ⊆ T) ∨
      (∀ i ∈ S, ∀ j ∈ S, B i = B j) ∧
        (∀ i ∈ S, ∀ j, Y i j = algebraMap (ZMod p) K (R i j)) := by
    by_cases sp : Spread B S
    · obtain ⟨T,ht,le⟩ := cover S hs sp
      obtain ⟨i,hi,j,hj,ne⟩ := sp
      exact .inl ⟨T,ht,⟨i,le hi,j,le hj,ne⟩,le⟩
    unfold Spread at sp
    push Not at sp
    by_cases hit : ∃ i ∈ S, fixed i
    · obtain ⟨i,hi,T,ht,ht',hit⟩ := hit
      exact .inl ⟨T,ht,ht',fun j hj => closed T ht i hit j (sp i hi j hj)⟩
    push Not at hit
    exact .inr ⟨sp,fun i hi j => by simp [Y,hit i hi]⟩
  refine ⟨Y,?_,keep,?_⟩
  · intro f mixed
    by_cases hz : Silent B f
    · have act : Active B (univ.image f) := ⟨f,rfl,hz,mixed⟩
      obtain ⟨S,sub,hs⟩ := act.extend
      have mem (i) : f i ∈ S := sub (mem_image_of_mem _ (mem_univ _))
      rcases cases S hs with ⟨T,ht,sp,le⟩ | ⟨same,eq⟩
      · obtain ⟨r,⟨c,u,e⟩,ne⟩ := h f mixed
        refine ⟨r,⟨c,u,fun i => ?_⟩,ne⟩
        have he : point B Y (f i) = point B X (f i) := by
          unfold point
          rw [keep T ht sp _ (le (mem i))]
        rw [he,e]
      · obtain ⟨j,hj⟩ := hr f mixed (fun i k => same _ (mem i) _ (mem k))
        refine ⟨fun i => R (f i) j,⟨0,fun l => if l = Fin.natAdd 3 j then 1 else 0,
          fun i => ?_⟩,hj⟩
        simp [point,eq _ (mem i)]
    · unfold Silent at hz
      push Not at hz
      obtain ⟨j,hj⟩ := hz
      refine ⟨fun i => B (f i) j,⟨0,fun l => if l = Fin.castAdd 2 j then 1 else 0,
        fun i => ?_⟩,hj⟩
      simp [point]
  · rintro u ⟨nu,S,hs,hu⟩
    rcases cases S hs with ⟨T,ht,sp,le⟩ | ⟨_,eq⟩
    · exact ⟨S,T,hs,hu.agree (fun i hi => (keep T ht sp _ (le hi)).symm),ht,sp,le⟩
    · obtain ⟨a,b,ha,hb,hd⟩ := two_of_site (B:=B) R eq
      exact (hd (wedge_zero_of_common nu (hu.2 a ha) (hu.2 b hb))).elim

assert_kernel_only site_values
assert_kernel_only replace_sites
#print axioms Zakharov.Transport.Plane.replace_sites
end Zakharov.Transport.Plane
