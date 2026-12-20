import TetraStereo.Combinatorics.CutSpace
import TetraStereo.Combinatorics.ReplicationGrid

/-! Construct finite measures with the prescribed grid ranks by peeling
off the lowest threshold. A row has the difference of two nested ranks.
Modularity makes these differences antitone in the other coordinate. -/
namespace Graviterra.CutLaw
open MeasureTheory Set Replication
noncomputable section
open Classical

def before (a : ℚ) : Cuts :=
  ⟨fun p => decide (p < a), by
    intro i j hij
    by_cases h : j < a
    · simp [h,hij.trans_lt h]
    · simp [h]⟩
def full : Cuts := ⟨fun _ => true,antitone_const⟩

def atom (x : Cuts) (m : ℝ) := ENNReal.ofReal m • Measure.dirac x

instance atomFinite (x : Cuts) (m : ℝ) : IsFiniteMeasure (atom x m) := by
  constructor
  simp [atom]

lemma atom_yes (x : Cuts) {s : Set Cuts} (hx : x ∈ s) {m : ℝ} (h : 0 ≤ m) :
    (atom x m).real s = m := by
  simp [atom,measureReal_def,Measure.dirac_apply_of_mem hx,ENNReal.toReal_ofReal h]

lemma atom_no (x : Cuts) {s : Set Cuts} (hs : MeasurableSet s) (hx : x ∉ s) (m : ℝ) :
    (atom x m).real s = 0 := by
  simp [atom,measureReal_def,Measure.dirac_apply' _ hs,hx]

theorem line (f : ℚ → ℝ) (anti : Antitone f) (nn : ∀ p, 0 ≤ f p) (s : Finset ℚ)
    (m : ℝ) (hm : 0 ≤ m) (le : ∀ p ∈ s, f p ≤ m) :
    ∃ ν : Measure Cuts, IsFiniteMeasure ν ∧ ν.real univ = m ∧
      (∀ p ∈ s, ν.real (hit p) = f p) ∧
      (∀ p, (∀ t ∈ s, p < t) → ν.real (hit p) = m) := by
  induction s using Finset.induction_on_min generalizing m with
  | h0 =>
    exact ⟨atom full m,inferInstance,atom_yes full (mem_univ _) hm,by simp,
      fun p _ => atom_yes full (s := hit p) rfl hm⟩
  | step p s hp ih =>
    obtain ⟨ν,fnv,ht,hs,ha⟩ := ih (f p) (nn p) (fun i hi => anti (hp i hi).le)
    have h := sub_nonneg.mpr (le p (Finset.mem_insert_self _ _))
    refine ⟨atom (before p) (m-f p) + ν,inferInstance,?_,?_,?_⟩
    · rw [measureReal_add_apply,atom_yes _ (mem_univ _) h,ht,sub_add_cancel]
    · intro i hi
      have pi : p ≤ i := (Finset.mem_insert.mp hi).elim (fun e => e.ge) fun t => (hp _ t).le
      have nh : before p ∉ hit i := by simp [hit,before,not_lt.mpr pi]
      rw [measureReal_add_apply,atom_no _ (measurable_hit i) nh,zero_add]
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ha _ hp
      exact hs _ hi
    · intro i hi
      have hh : before p ∈ hit i := by simp [hit,before,hi p (Finset.mem_insert_self _ _)]
      rw [measureReal_add_apply,atom_yes _ hh h,ha i (fun t ht => hi t (Finset.mem_insert_of_mem ht)),
        sub_add_cancel]

abbrev Board := Cuts × Cuts

def row (x : Cuts) (ν : Measure Cuts) := ν.map (fun y => (x,y))
instance rowFinite (x : Cuts) (ν : Measure Cuts) [IsFiniteMeasure ν] :
    IsFiniteMeasure (row x ν) := by unfold row; infer_instance

lemma rowGet (x : Cuts) (ν : Measure Cuts) {S T : Set Cuts}
    (hs : MeasurableSet S) (ht : MeasurableSet T) :
    (row x ν).real (S ×ˢ T) = if x ∈ S then ν.real T else 0 := by
  rw [row,measureReal_def,Measure.map_apply (by fun_prop) (hs.prod ht)]
  by_cases h : x ∈ S
  · rw [if_pos h]
    have e : (fun y => (x,y)) ⁻¹' (S ×ˢ T) = T := by ext; simp [h]
    rw [e]; rfl
  · rw [if_neg h]
    have e : (fun y => (x,y)) ⁻¹' (S ×ˢ T) = ∅ := by ext; simp [h]
    rw [e]; simp

variable {L : Type*} [Lattice L] [OrderTop L] (R : Rank L)
def Cell (Y : ℚ → L) (t : Finset ℚ) (T : Set Cuts) (Z : L) :=
  (T = univ ∧ Z = ⊤) ∨ ∃ q ∈ t, T = hit q ∧ Z = Y q

lemma measurableCell {Y : ℚ → L} {t T Z} (h : Cell Y t T Z) : MeasurableSet T := by
  rcases h with ⟨rfl,_⟩|⟨q,_,rfl,_⟩
  · exact MeasurableSet.univ
  exact measurable_hit _

lemma rowLaw (F : L → ℝ) (mono : Monotone F) (nn : ∀ z, 0 ≤ F z)
    (Y : ℚ → L) (hy : Antitone Y) (t : Finset ℚ) :
    ∃ ν : Measure Cuts, IsFiniteMeasure ν ∧ ∀ T Z, Cell Y t T Z → ν.real T = F Z := by
  obtain ⟨ν,hν,hu,hs,_⟩ := line (fun p => F (Y p)) (mono.comp_antitone hy)
    (fun p => nn _) t (F ⊤) (nn _) (fun _ _ => mono le_top)
  refine ⟨ν,hν,?_⟩
  rintro T Z (⟨rfl,rfl⟩|⟨q,hq,rfl,rfl⟩)
  · exact hu
  exact hs q hq

omit [OrderTop L] in
lemma strip {P Q : L} (h : Q ≤ P) :
    Monotone (fun Z => R.r (P ⊓ Z) - R.r (Q ⊓ Z)) := by
  intro a b he
  have e := R.restrict (inf_le_inf h (le_refl b)) a
  rwa [inf_assoc,inf_assoc,inf_eq_right.mpr he] at e

theorem grid (X Y : ℚ → L) (hx : Antitone X) (hy : Antitone Y) (s t : Finset ℚ)
    (P : L) (le : ∀ p ∈ s, X p ≤ P) :
    ∃ ν : Measure Board, IsFiniteMeasure ν ∧
      ∀ T Z, Cell Y t T Z →
      ν.real (univ ×ˢ T) = R.r (P ⊓ Z) ∧
      (∀ p ∈ s, ν.real (hit p ×ˢ T) = R.r (X p ⊓ Z)) ∧
      (∀ p, (∀ i ∈ s, p < i) → ν.real (hit p ×ˢ T) = R.r (P ⊓ Z)) := by
  induction s using Finset.induction_on_min generalizing P with
  | h0 =>
    obtain ⟨ν,hν,eq⟩ := rowLaw (fun z => R.r (P ⊓ z))
      (fun _ _ e => R.mono (inf_le_inf le_rfl e)) (fun _ => R.nonneg _) Y hy t
    refine ⟨row full ν,inferInstance,fun T Z h => ⟨?_,by simp,?_⟩⟩
    · rw [rowGet _ _ MeasurableSet.univ (measurableCell h),if_pos (mem_univ _),eq _ _ h]
    · intro p _
      rw [rowGet _ _ (measurable_hit _) (measurableCell h),
        if_pos (show full ∈ hit p from rfl),eq _ _ h]
  | step p s hp ih =>
    obtain ⟨ν,hν,eq⟩ := ih (X p) fun i hi => hx (hp i hi).le
    have b := le p (Finset.mem_insert_self _ _)
    obtain ⟨w,hw,ew⟩ := rowLaw _ (strip R b)
      (fun _ => sub_nonneg.mpr (R.mono (inf_le_inf b le_rfl))) Y hy t
    refine ⟨row (before p) w + ν,inferInstance,fun T Z h => ?_⟩
    obtain ⟨u,v,d⟩ := eq T Z h
    have plus := ew T Z h
    refine ⟨?_,?_,?_⟩
    · rw [measureReal_add_apply,rowGet _ _ MeasurableSet.univ (measurableCell h),
        if_pos (mem_univ _),plus,u,sub_add_cancel]
    · intro i hi
      have pi : p ≤ i := (Finset.mem_insert.mp hi).elim (fun e => e.ge) fun j => (hp _ j).le
      have nh : before p ∉ hit i := by simp [hit,before,not_lt.mpr pi]
      rw [measureReal_add_apply,rowGet _ _ (measurable_hit _) (measurableCell h),
        if_neg nh,zero_add]
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact d _ hp
      exact v _ hi
    · intro i hi
      have hh : before p ∈ hit i := by simp [hit,before,hi p (Finset.mem_insert_self _ _)]
      rw [measureReal_add_apply,rowGet _ _ (measurable_hit _) (measurableCell h),
        if_pos hh,plus,d _ (fun j hj => hi j (Finset.mem_insert_of_mem hj)),sub_add_cancel]

#print axioms line
#print axioms grid
end
end Graviterra.CutLaw
