import TetraStereo.Combinatorics.ZakharovSixGlue
import TetraStereo.Combinatorics.ZakharovSixReadings

/-!
# Tests on the overlaps of relation spaces

One group may use the current frame without any condition. For the
others only the height vectors of cancelling relations matter. Each such
group can use its own rational basis for them, or the triangular test
can be applied when just the second coordinate is rational.
-/

noncomputable section
namespace Zakharov.Six
variable {K : Type} [Field K] [CharZero K] {G : Type} [Fintype G]
  {n : ℕ} {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}

def Three (X : Fin n → Fin 4 → ℚ) (Y : Fin n → Fin 2 → K)
    (group : Supports X → G) (g : G) : Prop :=
  ∃ p q r : Row K, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
    ∀ s : Supports X, group s = g → Reads (OnBase X s.val) Y p ∨
      Reads (OnBase X s.val) Y q ∨ Reads (OnBase X s.val) Y r

/-- Unlike a condition on shared labels, this condition is imposed only
on the components of linear dependencies across groups. -/
def Boundary (Y : Fin n → Fin 2 → K) (V : G → Submodule ℚ (Fin n → ℚ)) (g : G) : Prop :=
  ∃ a b : Row K, det a b ≠ 0 ∧ ∀ z : ∀ i, V i, (∑ i, (z i).val) = 0 →
    RationalIn a b (weight Y (z g).val)

/-- Three different ways to handle a group. In the first, all supports
are already aligned. In the second, three directions are allowed. In
the third, two directions suffice with one rational coordinate. -/
def Compatible (X : Fin n → Fin 4 → ℚ) (Y : Fin n → Fin 2 → K)
    (V : G → Submodule ℚ (Fin n → ℚ)) (group : Supports X → G) (g : G) : Prop :=
  (∀ s : Supports X, group s = g → Primary (OnBase X s.val) Y) ∨
  (Three X Y group g ∧ Boundary Y V g) ∨
  ((∃ p q : Row K, p ≠ 0 ∧ q ≠ 0 ∧ ∀ s : Supports X, group s = g →
      Reads (OnBase X s.val) Y p ∨ Reads (OnBase X s.val) Y q) ∧
    ∀ z : ∀ i, V i, (∑ i, (z i).val) = 0 → ∃ r : ℚ, weight Y (z g).val 1 = (r : K))

private theorem compatible_frame {V : G → Submodule ℚ (Fin n → ℚ)}
    {group : Supports X → G} {g : G} (hc : Compatible X Y V group g) :
    ∃ u v : Row K, det u v ≠ 0 ∧ Fits Y V g u v ∧
      ∀ s : Supports X, group s = g → Primary (OnBase X s.val) (frame u v ∘ Y) := by
  rcases hc with h|⟨⟨p,q,r,hp,hq,hr,read⟩,a,b,hab,h⟩|⟨⟨p,q,hp,hq,read⟩,h⟩
  · have idf (x : Fin 2 → K) : frame (1,0) (0,1) x = x := by
      ext j
      fin_cases j <;> simp [frame, read]
    have hi : det ((1,0) : Row K) (0,1) ≠ 0 := by simp [det]
    refine ⟨_, _, hi, ?_, fun s hs => ?_⟩
    · refine ⟨_, _, _, _, hi, hi, fun z _ f hf hd => ?_⟩
      rw [frame_back hd, idf]
    · rw [show frame (1,0) (0,1) ∘ Y = Y from funext fun i => idf (Y i)]
      exact h s hs
  · obtain ⟨u,v,hd,ha,hb,hc⟩ := frame_three hp hq hr
    refine ⟨u,v,hd,fits_rational hd hab h, fun s hs => ?_⟩
    rcases read s hs with h'|h'|h'
    · exact h'.primary ha
    · exact h'.primary hb
    · exact h'.primary hc
  · obtain ⟨a,b,hd,ha,hb⟩ := triangular_pair hp hq
    refine ⟨_,_,hd,fits_triangular a b hd h, fun s hs => ?_⟩
    rcases read s hs with h'|h'
    · exact h'.primary ha
    · exact h'.primary hb

theorem six_interactions (adm : Admissible X Y)
    (V : G → Submodule ℚ (Fin n → ℚ)) (group : Supports X → G)
    (hv : ∀ w : Comparison (Fin n), ∀ hw : weight X (delta w) = 0,
      delta w ∈ V (group ⟨used w, w, rfl, hw⟩))
    (hc : ∀ g, Compatible X Y V group g) : n ≤ L 6 := by
  choose u v hd fit hp using fun g => compatible_frame (hc g)
  obtain ⟨_, hz⟩ := glue_frames adm.localTest V group hv u v hd (fun s => hp _ s rfl) fit
  exact bound_pair hz

theorem Boundary.transform {V : G → Submodule ℚ (Fin n → ℚ)} {g : G}
    {u v : Row K} (hd : det u v ≠ 0) (h : Boundary Y V g) :
    Boundary (frame u v ∘ Y) V g := by
  obtain ⟨a,b,hab,hr⟩ := h
  refine ⟨rowComp u a b, rowComp v a b, by rw [det_comp]; exact mul_ne_zero hd hab,
    fun z hz => ?_⟩
  obtain ⟨q,hq⟩ := hr z hz
  exact ⟨q, by rw [reweight, ← hq, frame_comp]⟩

omit [Fintype G] in
theorem Three.transform {group : Supports X → G} {g : G}
    {u v : Row K} (hd : det u v ≠ 0) (h : Three X Y group g) :
    Three X (frame u v ∘ Y) group g := by
  obtain ⟨p,q,r,hp,hq,hr,hs⟩ := h
  obtain ⟨p',hp',ep⟩ := transform_row hd hp
  obtain ⟨q',hq',eq⟩ := transform_row hd hq
  obtain ⟨r',hr',er⟩ := transform_row hd hr
  refine ⟨p',q',r',hp',hq',hr', fun s he => ?_⟩
  exact (hs s he).imp (fun t => t.transform ep)
    (fun h' => h'.imp (fun t => t.transform eq) (fun t => t.transform er))

/-- A group using at most three directions whose cancellation vectors
admit rational coordinates in some basis can be ignored when aligning the remaining groups. -/
theorem six_boundary (adm : Admissible X Y)
    (V : G → Submodule ℚ (Fin n → ℚ)) (group : Supports X → G)
    (hv : ∀ w : Comparison (Fin n), ∀ hw : weight X (delta w) = 0,
      delta w ∈ V (group ⟨used w, w, rfl, hw⟩))
    {u v : Row K} (hd : det u v ≠ 0)
    (hc : ∀ g, (Three X Y group g ∧ Boundary Y V g) ∨
      ∀ s : Supports X, group s = g → Primary (OnBase X s.val) (frame u v ∘ Y)) :
    n ≤ L 6 := by
  apply six_interactions (adm.localTest.frame hd).admissible V group hv
  intro g
  rcases hc g with ⟨ht,hb⟩|h
  · exact .inr (.inl ⟨ht.transform hd, hb.transform hd⟩)
  · exact .inl h

/-- The canonical spaces contain only differences of actual comparisons,
closed under rational linear combinations within the assigned group. -/
def differences (X : Fin n → Fin 4 → ℚ) (group : Supports X → G)
    (g : G) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ {d | ∃ (w : Comparison (Fin n)) (hw : weight X (delta w) = 0),
    group ⟨used w, w, rfl, hw⟩ = g ∧ delta w = d}

/-- Any three directions miss a support in a group where cancelling
relations have no simultaneous rational coordinates. -/
theorem escaping_group (hn : L 6 < n) (adm : Admissible X Y)
    (group : Supports X → G) (ht : ∀ g, Three X Y group g)
    {p q r : Row K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    ∃ s : Supports X, ¬ Boundary Y (differences X group) (group s) ∧
      ¬ Reads (OnBase X s.val) Y p ∧ ¬ Reads (OnBase X s.val) Y q ∧
      ¬ Reads (OnBase X s.val) Y r := by
  obtain ⟨u,v,hd,ap,aq,ar⟩ := frame_three hp hq hr
  by_contra! no
  apply hn.not_ge
  apply six_boundary adm (differences X group) group
    (fun w hw => Submodule.subset_span ⟨w, hw, rfl, rfl⟩) hd
  intro g
  by_cases hb : Boundary Y (differences X group) g
  · exact .inl ⟨ht g, hb⟩
  right
  rintro s rfl
  by_cases a : Reads (OnBase X s.val) Y p
  · exact a.primary ap
  by_cases b : Reads (OnBase X s.val) Y q
  · exact b.primary aq
  exact (no s hb a b).primary ar

end Zakharov.Six
