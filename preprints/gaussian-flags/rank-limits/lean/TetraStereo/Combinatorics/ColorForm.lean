import TetraStereo.Combinatorics.PassageContinuum

/-! # Simultaneous supports for expressions on colored streams

Recover the finite set of underlying streams before separating the two
families. Cancellations and zero coefficients need no special handling.
-/
namespace Graviterra.Passage.Streams
open Filter RankForcing GridMetric SignedOrbit
open scoped NNReal
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S}

inductive built (color : World → ℕ) (b : Finset ℕ) : Sample h → Prop
  | zero : built color b (evaluate .zero)
  | stream {w : World} : color w ∈ b → built color b (sample h w)
  | scale {a : Sample h} (c : ℝ≥0) : built color b a →
      built color b (evaluate (.scaleBy c (.read a)))
  | add {a e : Sample h} : built color b a → built color b e →
      built color b (evaluate (.add (.read a) (.read e)))

variable {color : World → ℕ} {b : Finset ℕ}

theorem built.support {a : Sample h} (u : built color b a) :
    ∃ W : Finset World, (∀ w ∈ W, color w ∈ b) ∧
      ∀ k s, (∀ w ∈ W, slot w k ∈ s) → Based s (a.atStage k) := by
  classical
  induction u with
  | zero =>
    refine ⟨∅,by simp,fun k s _ t => ?_⟩
    change Block s (if t ≤ 0 then ⊤ else ⊥ : (Term.universal S).seqTable.family 1)
    split
    · exact blockFull
    · exact blockZero
  | @stream w m =>
    refine ⟨{w},by simpa using m,fun k s p => ?_⟩
    exact basedPrimitive h (mark_supported (p w (Finset.mem_singleton_self _)) _ _)
  | scale c _ l =>
    obtain ⟨W,w,v⟩ := l
    exact ⟨W,w,fun k s p => (v k s p).scale c⟩
  | add _ _ l r =>
    obtain ⟨U,u,x⟩ := l
    obtain ⟨V,v,y⟩ := r
    exact ⟨U ∪ V,fun w e => (Finset.mem_union.mp e).elim (u w) (v w),
      fun k s p => (x k s (fun w e => p w (Finset.mem_union_left _ e))).plus
        (y k s (fun w e => p w (Finset.mem_union_right _ e)))⟩

theorem form_support (I : Finset (Sample h)) (l : ∀ a ∈ I, built color b a) :
    ∃ W : Finset World, (∀ w ∈ W, color w ∈ b) ∧
      ∀ k s, (∀ w ∈ W, slot w k ∈ s) → ∀ a ∈ I, Based s (a.atStage k) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert a I _ ih =>
    obtain ⟨U,u,x⟩ := (l a (Finset.mem_insert_self _ _)).support
    obtain ⟨V,v,y⟩ := ih (fun z e => l z (Finset.mem_insert_of_mem e))
    refine ⟨U ∪ V,fun w e => (Finset.mem_union.mp e).elim (u w) (v w),?_⟩
    intro k s p z e
    rcases Finset.mem_insert.mp e with rfl|m
    · exact x k s (fun w t => p w (Finset.mem_union_left _ t))
    exact y k s (fun w t => p w (Finset.mem_union_right _ t)) z m

theorem placed_form (h : SignedSelection.Output S) (color : World → ℕ) :
    ∀ b c : Finset ℕ, Disjoint b c → ∀ I J : Finset (Sample h),
      (∀ i ∈ I, built color b i) → (∀ j ∈ J, built color c j) →
      ∀ᶠ k in along, ∃ s t : Finset ℕ, Disjoint s t ∧
        (∀ i ∈ I, Based s (i.atStage k)) ∧ (∀ j ∈ J, Based t (j.atStage k)) := by
  intro b c d I J l r
  obtain ⟨U,u,x⟩ := form_support I l
  obtain ⟨V,v,y⟩ := form_support J r
  have sep : ∀ᶠ k in atTop, ∀ w ∈ U, ∀ z ∈ V, slot w k ≠ slot z k := by
    refine (eventually_all_finset U).mpr fun w hw =>
      (eventually_all_finset V).mpr fun z hz => separate ?_
    rintro rfl
    exact Finset.disjoint_left.mp d (u w hw) (v w hz)
  filter_upwards [sep.filter_mono refines] with k z
  let pos := fun w => slot w k
  refine ⟨U.image pos,V.image pos,Finset.disjoint_left.mpr ?_,
    x k _ (fun _ e => Finset.mem_image_of_mem pos e),
    y k _ (fun _ e => Finset.mem_image_of_mem pos e)⟩
  intro i hi hj
  obtain ⟨p,hp,f⟩ := Finset.mem_image.mp hi
  obtain ⟨q,hq,g⟩ := Finset.mem_image.mp hj
  exact z p hp q hq (f.trans g.symm)

#print axioms built.support
#print axioms form_support
#print axioms placed_form
end
end Graviterra.Passage.Streams
