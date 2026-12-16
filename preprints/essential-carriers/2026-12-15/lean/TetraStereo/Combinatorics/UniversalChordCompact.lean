import TetraStereo.Combinatorics.UniversalTwistCenter

/-! # Exact uniform margins over a continuum of directions

If one worst pair is attained, every three-point test through that pair
has the same optimal bisector. Compact families always attain a worst pair.
-/
namespace TetraStereo.Combinatorics.Universal.Chord
open HexagonStrip Twist
open scoped InnerProductSpace

variable {ι : Type} {axis : V} {U : ι → V} {x y : ι} {t : ℝ}

def Local (axis : V) (U : ι → V) (x y : ι) (t : ℝ) : Prop :=
  ∀ i, Align axis ![U x,U y,U i] t

theorem local_iff (w : Worst U x y) (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) :
    Align axis U t ↔ Local axis U x y t := by
  constructor
  · rintro ⟨m,o,n,h⟩ i
    refine ⟨m,o,n,?_⟩
    intro k
    fin_cases k <;> apply h
  intro h
  have atPoint (i) : At axis ![U x,U y,U i]
      ((1+⟪U x,U y⟫_ℝ)/2) (unit (U x+U y)) := by
    have p : Worst ![U x,U y,U i] 0 1 := by
      intro j k
      fin_cases j <;> fin_cases k <;> apply w
    exact (p.center ne (by intro j; fin_cases j <;> apply norm)
      (by intro j; fin_cases j <;> apply orth) (h i).support).1
  have g : Align axis U ((1+⟪U x,U y⟫_ℝ)/2) :=
    ⟨_,(atPoint x).1,(atPoint x).2.1,fun i => (atPoint i).2.2 2⟩
  have b : 2*t-1 ≤ ⟪U x,U y⟫_ℝ :=
    ((h x).pairs (by intro i; fin_cases i <;> apply norm) 0 1).2
  exact g.weaken (by linarith)

variable {S : Set V}

theorem attainment (c : IsCompact S) (n : S.Nonempty) :
    ∃ x y : S, Worst (fun k : S => k.val) x y := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,least⟩ := (c.prod c).exists_isMinOn (n.prod n)
    (show Continuous (fun p : V × V => ⟪p.1,p.2⟫_ℝ) by fun_prop).continuousOn
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun i j => least (show (i.val,j.val) ∈ S ×ˢ S from ⟨i.2,j.2⟩)⟩

def Uniform (axis : V) (S : Set V) (t : ℝ) :=
  Align axis (fun i : S => i.val) t

theorem finite_triples (ne : axis ≠ 0) (c : IsCompact S) (n : S.Nonempty)
    (norm : ∀ i ∈ S, ‖i‖ = 1) (orth : ∀ i ∈ S, ⟪axis,i⟫_ℝ = 0) :
    Uniform axis S t ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Align axis ![x,y,z] t := by
  constructor
  · rintro ⟨m,o,h,g⟩ x hx y hy z hz
    refine ⟨m,o,h,?_⟩
    intro i
    fin_cases i
    · exact g ⟨x,hx⟩
    · exact g ⟨y,hy⟩
    exact g ⟨z,hz⟩
  obtain ⟨x,y,w⟩ := attainment c n
  intro f
  exact (local_iff w ne (fun i => norm i i.2) (fun i => orth i i.2)).mpr
    (fun i => f x x.2 y y.2 i i.2)

theorem finite_pairs (ne : axis ≠ 0) (c : IsCompact S) (n : S.Nonempty)
    (norm : ∀ i ∈ S, ‖i‖ = 1) (orth : ∀ i ∈ S, ⟪axis,i⟫_ℝ = 0) (h : 1/4 < t) :
    Uniform axis S t ↔ ∀ x ∈ S, ∀ y ∈ S, 2*t-1 ≤ ⟪x,y⟫_ℝ := by
  refine ⟨fun g x hx y hy => (Align.pairs g (fun i => norm i i.2) ⟨x,hx⟩ ⟨y,hy⟩).2,?_⟩
  rw [finite_triples ne c n norm orth]
  intro f x hx y hy z hz
  have u (k : Fin 3) : ![x,y,z] k ∈ S := by fin_cases k <;> assumption
  exact (pairs_iff ne (fun k => norm _ (u k)) (fun k => orth _ (u k)) h).mpr
    (fun j k => f _ (u j) _ (u k))

theorem uniform_strict (ne : axis ≠ 0) (c : IsCompact S) (n : S.Nonempty)
    (norm : ∀ i ∈ S, ‖i‖ = 1) (orth : ∀ i ∈ S, ⟪axis,i⟫_ℝ = 0) :
    (∃ t, 1/2 < t ∧ Uniform axis S t) ↔ ∀ x ∈ S, ∀ y ∈ S, 0 < ⟪x,y⟫_ℝ := by
  constructor
  · rintro ⟨t,h,g⟩ x hx y hy
    linarith [(finite_pairs ne c n norm orth (by linarith : 1/4 < t)).mp g x hx y hy]
  intro f
  obtain ⟨x,y,w⟩ := attainment c n
  have p := f _ x.2 _ y.2
  refine ⟨(1+⟪x.val,y.val⟫_ℝ)/2,by linarith,?_⟩
  apply (finite_pairs ne c n norm orth (by linarith : 1/4 < (1+⟪x.val,y.val⟫_ℝ)/2)).mpr
  intro a ha b hb
  have l : ⟪x.val,y.val⟫_ℝ ≤ ⟪a,b⟫_ℝ := w ⟨a,ha⟩ ⟨b,hb⟩
  linarith only [l]

assert_kernel_only local_iff
assert_kernel_only finite_triples
assert_kernel_only finite_pairs
assert_kernel_only uniform_strict
end TetraStereo.Combinatorics.Universal.Chord
