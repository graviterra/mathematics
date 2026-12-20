import TetraStereo.Combinatorics.AlphabetPlacementCodes

/-!
# Paths through padded alphabets

A general path may have unequal cell sizes. At a negative first loss the
active hidden index disappears, but the padding is still visible through
zero. The two clocks must be kept separate. No entropy comparison or
probability bound is needed for the path identities.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet Real
noncomputable section
variable {A B X Y : Type}

/-- Equality at the threshold still sees the information about to be lost. -/
structure LossPath (v : ℝ → A → X) (first : ℝ) : Prop where
  grows : ∀ {t u}, t ≤ u → ∀ a b, v t a = v t b → v u a = v u b
  early : Function.Injective (v first)
  late : ∃ u, ∀ a b, v u a = v u b
  left : ∀ t a b, v t a = v t b → ∃ u < t, v u a = v u b

theorem LossPath.injective {v : ℝ → A → X} {first t : ℝ} (h : LossPath v first)
    (ht : t ≤ first) : Function.Injective (v t) :=
  fun _ _ he => h.early (h.grows ht _ _ he)

/-- One earlier instant works for the whole finite word, even with
simultaneous jumps. No continuity from the right is used. -/
theorem LossPath.earlier {v : ℝ → A → X} {first : ℝ} (h : LossPath v first)
    {ι : Type} [Finite ι] {t : ℝ} (a b : ι → A) (eq : ∀ i, v t (a i) = v t (b i)) :
    ∃ u < t, ∀ i, v u (a i) = v u (b i) := by
  classical
  letI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ u < t, ∀ i ∈ s, v u (a i) = v u (b i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨t-1,by linarith,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu,ea⟩ := h.left _ _ _ (eq i)
    obtain ⟨w,hw,eb⟩ := ih
    refine ⟨max u w,max_lt hu hw,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h.grows (le_max_left _ _) _ _ ea
    · exact h.grows (le_max_right _ _) _ _ (eb j hj)

theorem LossPath.pull {v : ℝ → A → X} {first : ℝ} (h : LossPath v first) (f : B ≃ A) :
    LossPath (fun t => v t ∘ f) first :=
  ⟨fun le a b => h.grows le (f a) (f b),h.early.comp f.injective,
    h.late.imp fun _ e a b => e (f a) (f b),fun t a b => h.left t (f a) (f b)⟩

theorem LossPath.normalize {v : ℝ → A → X} {first c : ℝ} (h : LossPath v first)
    (hc : 0 < c) : LossPath (fun t => v (t*c)) (first/c) := by
  refine ⟨fun le => h.grows (mul_le_mul_of_nonneg_right le hc.le),?_,?_,?_⟩
  · simpa only [div_mul_cancel₀ _ hc.ne'] using
      (show Function.Injective (v first) from h.early)
  · obtain ⟨u,e⟩ := h.late
    exact ⟨u/c,by simpa only [div_mul_cancel₀ _ hc.ne'] using e⟩
  · intro t a b e
    obtain ⟨u,hu,eq⟩ := h.left _ _ _ e
    exact ⟨u/c,(div_lt_iff₀ hc).mpr hu,by simpa only [div_mul_cancel₀ _ hc.ne'] using eq⟩

private def keep (a t : ℝ) (x : A) := if t ≤ a then some x else none

private lemma keep_eq (a t : ℝ) (x y : A) :
    keep a t x = keep a t y ↔ (t ≤ a → x = y) := by
  by_cases h : t ≤ a <;> simp [keep,h]

/-- Earliest active detail and padding are kept on different intervals. -/
def detail (first t : ℝ) (v : X) (a : A × B) :=
  (v,keep (min first 0) t a.1,keep 0 t a.2)

theorem detail_eq (first t : ℝ) (x y : X) (a b : A × B) :
    detail first t x a = detail first t y b ↔
      x = y ∧ (t ≤ min first 0 → a.1 = b.1) ∧ (t ≤ 0 → a.2 = b.2) := by
  simp only [detail,Prod.mk.injEq,keep_eq]

theorem spectator {first t : ℝ} (he : min first 0 < t) (ht : t ≤ 0)
    (x y : X) (a b : A × B) :
    detail first t x a = detail first t y b ↔ x = y ∧ a.2 = b.2 := by
  simp [detail_eq,not_le.mpr he,ht]

/-- A genuine zero observation retains all bits through zero and none
afterwards. A constant score requires no atomlessness argument. -/
theorem zero_detail (t : ℝ) (x y : X) (a b : A × B)
    (late : 0 < t → x = y) (same : a = b → x = y) :
    detail 0 t x a = detail 0 t y b ↔ (t ≤ 0 → a = b) := by
  rw [detail_eq,min_self]
  by_cases e : t ≤ 0
  · exact ⟨fun h _ => Prod.ext (h.2.1 e) (h.2.2 e),
      fun h => ⟨same (h e),fun _ => congrArg Prod.fst (h e),fun _ => congrArg Prod.snd (h e)⟩⟩
  · simp [e,late (lt_of_not_ge e)]

namespace Format
variable (C : Format) (n w : ℕ)

def coded (v : ℝ → C.space → X) (first t : ℝ) (a : C.storage n w) :=
  detail first t (observeCode C.pos (v t) n a.1) a

theorem codedPath {v : ℝ → C.space → X} {first : ℝ} (h : LossPath v first) :
    LossPath (C.coded n w v first) (min first 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t u le a b e
    rw [coded, coded, detail_eq] at e ⊢
    exact ⟨funext fun i => h.grows le _ _ (congrFun e.1 i),
      fun z => e.2.1 (le.trans z),fun z => e.2.2 (le.trans z)⟩
  · intro a b e
    rw [coded,coded,detail_eq] at e
    exact Prod.ext (e.2.1 le_rfl) (e.2.2 (min_le_right _ _))
  · obtain ⟨u,hu⟩ := h.late
    refine ⟨max u 1,fun a b => ?_⟩
    rw [coded,coded,detail_eq]
    exact ⟨funext fun i => h.grows (le_max_left _ _) _ _ (hu _ _),
      fun h' => False.elim (by linarith [min_le_right first 0,le_max_right u 1]),
      fun h' => False.elim (by linarith [le_max_right u 1])⟩
  · intro t a b e
    rw [coded,coded,detail_eq] at e
    let word (a : C.storage n w) (i : Fin n) : C.space := fun j =>
      (block C.pos n).read a.1 j i
    obtain ⟨u,hu,all⟩ := h.earlier (t := t) (word a) (word b) (fun i => congrFun e.1 i)
    have after (d : ℝ) : ∃ r < t, (r ≤ d → t ≤ d) := by
      by_cases l : t ≤ d
      · exact ⟨u,hu,fun _ => l⟩
      · exact ⟨(t+d)/2,by linarith,fun z => by linarith⟩
    obtain ⟨r,hr,pr⟩ := after (min first 0)
    obtain ⟨s,hs,ps⟩ := after 0
    refine ⟨max u (max r s),max_lt hu (max_lt hr hs),?_⟩
    rw [coded,coded,detail_eq]
    exact ⟨funext fun i => h.grows (le_max_left _ _) _ _ (all i),
      fun z => e.2.1 (pr ((le_max_left _ _).trans ((le_max_right _ _).trans z))),
      fun z => e.2.2 (ps ((le_max_right _ _).trans ((le_max_right _ _).trans z)))⟩

theorem scaledPath {v : ℝ → C.space → X} {first : ℝ} (h : LossPath v first) (hn : 0 < n) :
    LossPath (fun t => C.coded n w v first (t*√(n:ℝ))) (min first 0 / √(n:ℝ)) :=
  (C.codedPath n w h).normalize (by positivity)
end Format

#print axioms spectator
#print axioms zero_detail
#print axioms Format.codedPath
#print axioms Format.scaledPath
end
end Graviterra.AlphabetPlacement
