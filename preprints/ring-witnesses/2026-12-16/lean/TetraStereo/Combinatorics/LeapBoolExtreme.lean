import TetraStereo.Combinatorics.LeapBoolSaving
import TetraStereo.Combinatorics.LeapBoolFibres

/-! # The entire extremal family for overlapping and disjoint Boolean cubes -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

def Extreme (A : Region b) :=
  (∃ P : Prop, ∀ x, (phase x ↔ P) → A x) ∧ ¬ HasSquare A

variable {A B : Region b}

theorem save_unless_extreme (h : ¬ Extreme A) : Packs A (2^(b-1)-1) := by
  by_cases square : HasSquare A
  · obtain ⟨s,sz,x,full⟩ := square
    simpa [face_univ] using square_saving (subset_univ s) sz full
  have no : ¬ ∃ P : Prop, ∀ x, (phase x ↔ P) → A x := fun a => h ⟨a,square⟩
  push Not at no
  obtain ⟨x,px,nx⟩ := no True
  obtain ⟨y,py,ny⟩ := no False
  have opp : ¬ (phase x ↔ phase y) := by simp [px,py]
  have hy : inFace univ x y := by simp [inFace]
  simpa [face_univ] using opposite_saving hy nx ny opp

theorem forced_square (box : Box B) {x y : Word b} (hx : B x) (hy : B y)
    (ne : x ≠ y) (same : phase x ↔ phase y) : HasSquare B := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! e
    exact ne (funext e)
  obtain ⟨j,ji,hj⟩ : ∃ j, j ≠ i ∧ x j ≠ y j := by
    by_contra! e
    have eq : put x i (y i) = y := by
      funext k
      by_cases hk : k = i
      · simp [hk]
      simp [put,hk,e k hk]
    exact phase_change x i (y i) hi (by rw [eq];exact same)
  refine ⟨{i,j},card_pair ji.symm,x,fun z hz => ?_⟩
  have sub (k : Fin b) (hk : x k ≠ y k) (u : Word b) (hu : B u) : B (put u k (z k)) := by
    by_cases e : z k = x k
    · rw [e]
      exact box u x hu hx k
    rw [show z k = y k from (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne hk.symm).symm]
    exact box u y hu hy k
  have eq : put (put x i (z i)) j (z j) = z := by
    funext k
    by_cases a : k = j
    · simp [a]
    by_cases c : k = i
    · simp [put,c,ji.symm]
    simpa [put,a,c] using (hz k (by simp [a,c])).symm
  exact eq ▸ sub j hj _ (sub i hi x hx)

open scoped Classical in
noncomputable def color (b : ℕ) (P : Prop) :=
  univ.filter fun x : Word b => phase x ↔ P

theorem color_size (hb : 0 < b) (P : Prop) : 2^(b-1) ≤ (color b P).card := by
  classical
  let i : Fin b := ⟨0,hb⟩
  have ex (u : Tail i) : ∃ x ∈ color b P, cut i x = u := by
    let x := glue i u false
    have c : cut i x = u := by funext j; simp [cut,x,glue,j.property]
    by_cases e : phase x ↔ P
    · exact ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩,c⟩
    have v : phase (toggle x i) ↔ P := by
      have := toggle_phase x i
      grind
    refine ⟨toggle x i,mem_filter.mpr ⟨mem_univ _,v⟩,?_⟩
    funext j
    exact (toggle_ne x j.property).trans (congrFun c j)
  have a : (univ : Finset (Tail i)).card ≤ (color b P).card :=
    card_le_card_of_surjOn (cut i) (fun u _ => ex u)
  simpa [Tail] using a

/-- A row may be repeated or overlap other rows. Only the lower bound on each
positive multiplicity and absence of false positives matter. -/
theorem extreme_lower (hb : 0 < b) (h : Extreme A) {I : Type} (S : Finset I)
    (R : I → Region b) (box : ∀ u ∈ S, Box (R u)) (good : ∀ u ∈ S, ∀ x, R u x → A x)
    [DecidableRel R] (pos : ∀ x, A x → d ≤ (S.filter fun u => R u x).card) :
    2^(b-1)*d ≤ S.card := by
  classical
  obtain ⟨⟨P,all⟩,no⟩ := h
  let T (x : Word b) := S.filter fun u => R u x
  have dis : (↑(color b P) : Set (Word b)).PairwiseDisjoint T := by
    intro x hx y hy ne
    have px : phase x ↔ P := (mem_filter.mp (show x ∈ color b P from hx)).2
    have py : phase y ↔ P := (mem_filter.mp (show y ∈ color b P from hy)).2
    apply disjoint_left.mpr
    intro u a c
    obtain ⟨hu,bx⟩ := mem_filter.mp a
    obtain ⟨t,sz,z,sq⟩ := forced_square (box u hu) bx (mem_filter.mp c).2 ne (px.trans py.symm)
    exact no ⟨t,sz,z,fun v hv => good u hu v (sq v hv)⟩
  have sub : (color b P).biUnion T ⊆ S := by
    intro u hu
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp a).1
  have c := card_le_card sub
  rw [card_biUnion dis] at c
  have z : ∑ _ ∈ color b P, d ≤ ∑ x ∈ color b P, (T x).card :=
    sum_le_sum fun x hx => pos x (all x (mem_filter.mp hx).2)
  rw [sum_const,smul_eq_mul] at z
  exact (Nat.mul_le_mul_right _ (color_size hb P)).trans (z.trans c)

theorem extreme_packs (hb : 0 < b) (h : Extreme A) {r : ℕ} (p : Packs A r) :
    2^(b-1) ≤ r := by
  classical
  obtain ⟨S,c,box,eq,_⟩ := p
  have a : 2^(b-1)*1 ≤ S.card := by
    refine extreme_lower hb h S (fun B => B) box
      (fun B hB x hx => (eq x).mpr ⟨B,hB,hx⟩) ?_
    intro x hx
    obtain ⟨B,hB,t⟩ := (eq x).mp hx
    exact one_le_card.mpr ⟨B,mem_filter.mpr ⟨hB,t⟩⟩
  simpa using a.trans c

theorem extremizers (hb : 0 < b) (A : Region b) :
    IsLeast {r | Packs A r} (2^(b-1)) ↔ Extreme A := by
  refine ⟨fun h => ?_,fun a => ⟨universal_partition hb A,fun _ p => extreme_packs hb a p⟩⟩
  by_contra no
  have := h.2 (save_unless_extreme no)
  have := Nat.two_pow_pos (b-1)
  omega

assert_kernel_only save_unless_extreme
assert_kernel_only forced_square
assert_kernel_only color_size
assert_kernel_only extreme_lower
assert_kernel_only extreme_packs
assert_kernel_only extremizers

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
