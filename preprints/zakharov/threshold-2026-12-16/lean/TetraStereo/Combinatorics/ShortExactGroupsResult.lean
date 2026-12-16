import TetraStereo.Combinatorics.ShortExactGroupsCap

/-!
# The obstruction on the maximal intrinsic groups of any bounded chart

No covering or site-size assumption is needed here. Four positive-
dimensional maximal groups carry incompatible forced directions.
One additional positive-dimensional maximal group admitting two
independent directions raises the required count to five.
-/
namespace Zakharov.Transport.Plane
open Finset
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] [Fact p.Prime] [Algebra (ZMod p) K] [Finite K]
    {X : Fin m → Fin 2 → K}

theorem intrinsic_above (hp : 2^1048576 < p) (hi : m ≤ 126)
    (P : Fin m → Fin 3 → ℤ) (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    (h : Readout p (point (reduce p P) X)) (gap : weak p 5 < m) :
    ∃ T : Fin 4 → Finset (Fin m), ∃ v : Fin 4 → Fin 2 → K,
      (∀ i, MaxGroup P (T i) ∧ Spread (reduce p P) (T i) ∧ v i ≠ 0 ∧
        Forced (reduce p P) X (T i) (v i) ∧
        ∃ S, S ⊆ T i ∧ Apex (reduce p P) S ∧ Forced (reduce p P) X S (v i)) ∧
      (∀ i j, i ≠ j → wedge (v i) (v j) ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ T i ⊆ T j) ∧
      (¬∃ r : ZMod p, wedge (v 0) (v 3) * wedge (v 2) (v 1) =
        algebraMap (ZMod p) K r * (wedge (v 0) (v 2) * wedge (v 3) (v 1))) := by
  have big : 3 * 2 ^ m < p := by
    refine (Nat.mul_le_mul_left 3 (Last.power hi)).trans_lt ?_
    have hm : 3 * (2:ℕ)^126 ≤ 2^128 := by decide +kernel
    exact hm.trans_lt ((Last.power (by decide : 128 ≤ 1048576)).trans_lt hp)
  exact groups_above big h gap (site_cap (by simpa using big) h) _
    (covers_intrinsic hp hb) (saturated_intrinsic hp hb)
    (fun _ hg => hg.on hp (by simpa using hi) hb h)

/-- This count depends only on the integer configuration. -/
noncomputable def positiveGroups {ι : Type} [Fintype ι] (P : ι → Fin 3 → ℤ) :
    Finset (Finset ι) :=
  univ.filter fun S => MaxGroup P S ∧ ∃ i ∈ S, ∃ j ∈ S, P i ≠ P j

omit [Algebra (ZMod p) K] [Fact p.Prime] [Finite K] in
theorem positiveGroups_mem {ι : Type} [Fintype ι] (P : ι → Fin 3 → ℤ) (S : Finset ι) :
    S ∈ positiveGroups P ↔ MaxGroup P S ∧ ∃ i ∈ S, ∃ j ∈ S, P i ≠ P j := by
  simp [positiveGroups]

theorem four_groups (hp : 2^1048576 < p) (hi : m ≤ 126)
    (P : Fin m → Fin 3 → ℤ) (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    (h : Readout p (point (reduce p P) X)) (gap : weak p 5 < m) :
    ∃ A : Finset (Finset (Fin m)), A ⊆ positiveGroups P ∧ A.card = 4 ∧
      ∀ S ∈ A, ∃ v, v ≠ 0 ∧ Forced (reduce p P) X S v := by
  obtain ⟨T,v,hs,_,inc,_⟩ := intrinsic_above hp hi P hb h gap
  have inj : Function.Injective T := fun i j e =>
    by_contradiction fun ne => inc i j ne (by rw [e])
  refine ⟨univ.image T,?_,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    obtain ⟨a,ha,b,hb',ne⟩ := (hs i).2.1
    exact (positiveGroups_mem _ _).mpr ⟨(hs i).1,a,ha,b,hb',
      fun e => ne (by unfold reduce; rw [e])⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    exact ⟨v i,(hs i).2.2.1,(hs i).2.2.2.1⟩

theorem five_groups (hp : 2^1048576 < p) (hi : m ≤ 126)
    (P : Fin m → Fin 3 → ℤ) (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    (h : Readout p (point (reduce p P) X)) (gap : weak p 5 < m)
    {S : Finset (Fin m)} (hs : S ∈ positiveGroups P)
    {u v : Fin 2 → K} (hu : On (reduce p P) X S u) (hv : On (reduce p P) X S v)
    (hd : wedge u v ≠ 0) : 5 ≤ (positiveGroups P).card := by
  obtain ⟨A,sub,n,forced⟩ := four_groups hp hi P hb h gap
  have absent : S ∉ A := by
    intro ha
    obtain ⟨w,nw,hw⟩ := forced S ha
    exact hd (wedge_zero_of_common nw (hw.2 _ hu) (hw.2 _ hv))
  have bound := card_le_card (insert_subset hs sub)
  rwa [card_insert_of_notMem absent,n] at bound

assert_kernel_only intrinsic_above
assert_kernel_only four_groups
assert_kernel_only five_groups
#print axioms Zakharov.Transport.Plane.intrinsic_above
#print axioms Zakharov.Transport.Plane.five_groups
end Zakharov.Transport.Plane
