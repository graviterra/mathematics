import TetraStereo.Combinatorics.UniversalChordCompact

/-! # Common directions over arbitrary families at a fixed positive margin

The allowed poses may be correlated, infinite, or cut out by strict inequalities.
Compactness is needed only for the sphere of candidate directions. A fixed
positive squared margin makes each individual condition on that sphere closed.
The conclusions below do not interchange separate strict margins with a
uniform one.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip Twist
open scoped InnerProductSpace

variable {ι : Type} {axis : V} {U : ι → V} {t : ℝ}

/-- Every finite restriction suffices even if the pose family has no limit
points included. The same positive lower bound must hold on every restriction. -/
theorem finite_restrictions [Nonempty ι] (h : 0 < t)
    (g : ∀ s : Finset ι, s.Nonempty → Align axis (fun i : s => U i) t) :
    Align axis U t := by
  classical
  let C (i : ι) := {d : V | 0 ≤ ⟪d,U i⟫_ℝ} ∩ {d : V | t ≤ ⟪d,U i⟫_ℝ^2}
  let P := Metric.sphere (0 : V) 1 ∩ {d : V | ⟪axis,d⟫_ℝ = 0}
  have cl (i) : IsClosed (C i) :=
    (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  have compact : IsCompact P :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have finite (s : Finset ι) : (P ∩ ⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨k⟩ := ‹Nonempty ι›
    obtain ⟨d,od,nd,ok⟩ := g (insert k s) (Finset.insert_nonempty k s)
    refine ⟨d,⟨by simpa using nd,od⟩,Set.mem_iInter.mpr fun i =>
      Set.mem_iInter.mpr fun hi => ?_⟩
    have a := ok ⟨i,Finset.mem_insert_of_mem hi⟩
    exact ⟨a.1.le,a.2⟩
  obtain ⟨d,⟨nd,od⟩,ok⟩ := compact.inter_iInter_nonempty C cl finite
  refine ⟨d,od,by simpa using nd,fun i => ?_⟩
  obtain ⟨l,r⟩ := Set.mem_iInter.mp ok i
  change 0 ≤ ⟪d,U i⟫_ℝ at l
  change t ≤ ⟪d,U i⟫_ℝ^2 at r
  refine ⟨lt_of_le_of_ne l ?_,r⟩
  intro e
  rw [← e,zero_pow (by decide : 2 ≠ 0)] at r
  exact h.not_ge r

variable [Nonempty ι]

theorem indexed_triples (ne : axis ≠ 0) (norm : ∀ i, ‖U i‖ = 1)
    (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) (h : 0 < t) :
    Align axis U t ↔ ∀ i j k, Align axis ![U i,U j,U k] t := by
  constructor
  · rintro ⟨d,od,nd,f⟩ i j k
    refine ⟨d,od,nd,?_⟩
    intro a
    fin_cases a <;> apply f
  intro g
  apply finite_restrictions h
  intro s hs
  obtain ⟨⟨x,y⟩,_,least⟩ := Finset.univ.exists_min_image
    (fun z : s × s => ⟪U z.1,U z.2⟫_ℝ)
    ⟨(⟨hs.choose,hs.choose_spec⟩,⟨hs.choose,hs.choose_spec⟩),Finset.mem_univ _⟩
  have w : Worst (fun a : s => U a) x y := fun i j => least (i,j) (Finset.mem_univ _)
  exact (Chord.local_iff w ne (fun i => norm i) (fun i => orth i)).mpr
    (fun i => g x y i)

theorem indexed_pairs (ne : axis ≠ 0) (norm : ∀ i, ‖U i‖ = 1)
    (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) (h : 1/4 < t) :
    Align axis U t ↔ ∀ i j, 2*t-1 ≤ ⟪U i,U j⟫_ℝ := by
  refine ⟨fun a i j => (a.pairs norm i j).2,?_⟩
  intro f
  apply finite_restrictions (by linarith)
  intro s hs
  letI : Nonempty s := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  exact (pairs_iff (U := fun i : s => U i) ne (fun i => norm i) (fun i => orth i) h).mpr (fun i j => f i j)

variable {S : Set V}

theorem arbitrary_triples (ne : axis ≠ 0) (n : S.Nonempty)
    (norm : ∀ i ∈ S, ‖i‖ = 1) (orth : ∀ i ∈ S, ⟪axis,i⟫_ℝ = 0) (h : 0 < t) :
    Chord.Uniform axis S t ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Align axis ![x,y,z] t := by
  letI : Nonempty S := n.to_subtype
  rw [Chord.Uniform,indexed_triples (U := fun i : S => i.val) ne (fun i : S => norm i.val i.2) (fun i : S => orth i.val i.2) h]
  simp only [Subtype.forall]

theorem arbitrary_pairs (ne : axis ≠ 0) (n : S.Nonempty)
    (norm : ∀ i ∈ S, ‖i‖ = 1) (orth : ∀ i ∈ S, ⟪axis,i⟫_ℝ = 0) (h : 1/4 < t) :
    Chord.Uniform axis S t ↔ ∀ x ∈ S, ∀ y ∈ S, 2*t-1 ≤ ⟪x,y⟫_ℝ := by
  letI : Nonempty S := n.to_subtype
  rw [Chord.Uniform,indexed_pairs (U := fun i : S => i.val) ne (fun i : S => norm i.val i.2) (fun i : S => orth i.val i.2) h]
  simp only [Subtype.forall]

assert_kernel_only finite_restrictions
assert_kernel_only indexed_triples
assert_kernel_only indexed_pairs
assert_kernel_only arbitrary_triples
assert_kernel_only arbitrary_pairs
end TetraStereo.Combinatorics.Universal.Pose
