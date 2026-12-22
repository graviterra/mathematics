import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportSigns

/-! # Constructive marginal identities and sign certificates -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

structure Atoms (R : ℝ) where
  s : Finset ℝ
  f : ℝ → ℝ
  pos : ∀ x ∈ s, 0 < f x
  box : ∀ x ∈ s, 0 ≤ x ∧ x ≤ R

variable {R : ℝ}

def Atoms.val (μ : Atoms R) (g : ℝ → ℝ) := ∑ x ∈ μ.s, μ.f x * g x
def Atoms.mass (μ : Atoms R) := μ.val (fun _ => 1)

theorem Atoms.zero (μ : Atoms R) (he : μ.s = ∅) (g : ℝ → ℝ) :
    μ.val g = 0 := by simp [val,he]

theorem Atoms.pos_mass (μ : Atoms R) (hne : μ.s.Nonempty) : 0 < μ.mass :=
  Finset.sum_pos (fun x hx => mul_pos (μ.pos x hx) one_pos) hne

theorem Atoms.take (μ : Atoms R) {a w : ℝ} (ha : a ∈ μ.s) (hw : w ≤ μ.f a) :
    ∃ ν : Atoms R, ν.s ⊆ μ.s ∧
      (w = μ.f a → ν.s.card < μ.s.card) ∧ (a ∈ ν.s → ν.s = μ.s) ∧
      (∀ g, μ.val g = w * g a + ν.val g) := by
  rcases hw.eq_or_lt with e | h
  · refine ⟨⟨μ.s.erase a,μ.f,fun x hx => μ.pos x (Finset.mem_of_mem_erase hx),
      fun x hx => μ.box x (Finset.mem_of_mem_erase hx)⟩,Finset.erase_subset _ _,
      fun _ => Finset.card_erase_lt_of_mem ha,fun ha' => (Finset.notMem_erase _ _ ha').elim,
      fun g => ?_⟩
    rw [e]
    exact (Finset.add_sum_erase _ (fun x => μ.f x * g x) ha).symm
  · have hp : ∀ x ∈ μ.s, 0 < (if x = a then μ.f a - w else μ.f x) := by
      intro x hx
      split
      · exact sub_pos.mpr h
      · exact μ.pos x hx
    refine ⟨⟨μ.s,_,hp,μ.box⟩,Finset.Subset.refl _,fun e => (h.ne e).elim,fun _ => rfl,?_⟩
    intro g
    simp only [val]
    rw [← Finset.add_sum_erase _ _ ha,← Finset.add_sum_erase _ (fun x =>
      (if x = a then μ.f a - w else μ.f x) * g x) ha,if_pos rfl]
    have e : ∑ x ∈ μ.s.erase a, (if x = a then μ.f a - w else μ.f x) * g x =
        ∑ x ∈ μ.s.erase a, μ.f x * g x :=
      Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1]
    rw [e]
    ring

def tally (l : List Move) (g : Move → ℝ) := (l.map fun p => p.w * g p).sum

@[simp] theorem tally_cons (l : List Move) (p : Move) (g : Move → ℝ) :
    tally (p::l) g = p.w * g p + tally l g := by simp [tally]

structure Match (μ ν : Atoms R) (l : List Move) : Prop where
  legal : ∀ p ∈ l, 0 < p.w ∧ p.a ∈ μ.s ∧ p.b ∈ ν.s
  src : ∀ g, tally l (fun p => g p.a) = μ.val g
  dst : ∀ g, tally l (fun p => g p.b) = ν.val g

theorem greedy (μ ν : Atoms R) (h : μ.mass = ν.mass)
    (hs : μ.s.Nonempty) (hu : ν.s.Nonempty) :
    ∃ l t, Match μ ν l ∧ Pattern (μ.s.min' hs) (ν.s.min' hu) R μ.s.card ν.s.card l t := by
  let a := μ.s.min' hs
  let b := ν.s.min' hu
  have ha : a ∈ μ.s := Finset.min'_mem _ _
  have hb : b ∈ ν.s := Finset.min'_mem _ _
  let w := min (μ.f a) (ν.f b)
  have hw : 0 < w := lt_min (μ.pos _ ha) (ν.pos _ hb)
  obtain ⟨U,hU,cU,eU,vU⟩ := μ.take ha (min_le_left _ (ν.f b))
  obtain ⟨V,hV,cV,eV,vV⟩ := ν.take hb (min_le_right (μ.f a) _)
  have eq : U.mass = V.mass := by
    unfold Atoms.mass at *
    rw [vU,vV] at h
    exact add_left_cancel h
  have extend (l : List Move) (hl : Match U V l) : Match μ ν (⟨a,b,w⟩::l) := by
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hw,ha,hb⟩
      exact ⟨(hl.legal _ hp).1,hU (hl.legal _ hp).2.1,hV (hl.legal _ hp).2.2⟩
    · intro g; rw [tally_cons,hl.src,vU]
    · intro g; rw [tally_cons,hl.dst,vV]
  have cs := Finset.card_le_card hU
  have cu := Finset.card_le_card hV
  have dec : U.s.card + V.s.card < μ.s.card + ν.s.card := by
    rcases min_choice (μ.f a) (ν.f b) with i | i
    · have := cU i; omega
    · have := cV i; omega
  by_cases i : U.s.Nonempty
  · have j : V.s.Nonempty := by
      by_contra hj
      have hz := U.pos_mass i
      rw [eq,Atoms.mass,V.zero (Finset.not_nonempty_iff_eq_empty.mp hj)] at hz
      exact lt_irrefl _ hz
    obtain ⟨l,t,hl,ht⟩ := greedy U V eq i j
    have inc {A B : Finset ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (sub : B ⊆ A) :
        A.min' hA ≤ B.min' hB := Finset.min'_le _ _ (sub (Finset.min'_mem _ _))
    have drop {A B : Finset ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (sub : B ⊆ A)
        (hlt : A.min' hA < B.min' hB) : B.card < A.card := by
      refine Finset.card_lt_card ⟨sub,fun e => ?_⟩
      exact (not_le.mpr hlt) (Finset.min'_le _ _ (e (Finset.min'_mem _ _)))
    obtain ⟨v,hv⟩ := ht.step (w := w) (inc hs i hU) (inc hu j hV)
      (μ.box _ ha).2 (ν.box _ hb).2 cs cu (drop hs i hU) (drop hu j hV)
    exact ⟨_,v,extend _ hl,hv⟩
  · have eu := Finset.not_nonempty_iff_eq_empty.mp i
    have ev : V.s = ∅ := by
      by_contra hj
      have hz := V.pos_mass (Finset.nonempty_iff_ne_empty.mpr hj)
      rw [← eq,Atoms.mass,U.zero eu] at hz
      exact lt_irrefl _ hz
    have nil : Match U V [] := ⟨by simp,fun g => by simp [tally,U.zero eu],
      fun g => by simp [tally,V.zero ev]⟩
    have ms := Finset.card_pos.mpr hs
    have ns := Finset.card_pos.mpr hu
    refine ⟨_,[],extend [] nil,?_,?_,?_,?_,?_⟩
    · simp [a,b]
    · simp
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact first_fits (by simp)
    all_goals simp only [List.length_nil]; split <;> omega
termination_by μ.s.card + ν.s.card

assert_kernel_only greedy
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
