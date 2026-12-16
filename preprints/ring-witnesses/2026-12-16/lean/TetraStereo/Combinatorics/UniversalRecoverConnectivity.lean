import TetraStereo.Combinatorics.UniversalRecoverSparse
import Mathlib.Logic.Relation

/-! # A deletion criterion for separation of nonconstant words -/
namespace TetraStereo.Combinatorics.Universal.Recover.Sparse
open Finset

variable {m p q d : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

/-- Every vertex on this side has an incident reading outside F. -/
def Covered (L : Fin m → Fin p) (F : Finset (Fin m)) : Prop :=
  ∀ a, ∃ x, x ∉ F ∧ L x = a

/-- A step between readings must use a common endpoint and avoid F. -/
def Adjacent (L : Fin m → Fin p) (R : Fin m → Fin q) (F : Finset (Fin m))
    (x y : Fin m) : Prop := x ∉ F ∧ y ∉ F ∧ (L x = L y ∨ R x = R y)

/-- The retained edges lie in a single component. This does not require
isolated vertices to be connected, and permits an empty set of edges. -/
def EdgeConnected (L : Fin m → Fin p) (R : Fin m → Fin q) (F : Finset (Fin m)) : Prop :=
  ∀ x y, x ∉ F → y ∉ F → Relation.EqvGen (Adjacent L R F) x y

variable {F : Finset (Fin m)}

/-- No two varying words can agree everywhere outside an erasure set
strictly smaller than the required distance. -/
theorem Separates.no_agree (h : Separates d L R) (small : F.card < d)
    (u : Fin p → Bool) (v : Fin q → Bool)
    (hu : ∃ i j, u i ≠ u j) (hv : ∃ i j, v i ≠ v j)
    (agree : ∀ x, x ∉ F → u (L x) = v (R x)) : False := by
  apply small.not_ge
  refine (h u v hu hv).trans (card_le_card ?_)
  intro x hx
  by_contra keep
  exact (mem_filter.mp hx).2 (agree x keep)

/-- Missing a vertex on each side would hide both singleton patterns. -/
theorem Separates.covered (h : Separates d L R) (small : F.card < d)
    (hp : 1 < p) (hq : 1 < q) : Covered L F ∨ Covered R F := by
  by_contra! bad
  obtain ⟨a,b⟩ := bad
  unfold Covered at a b
  push Not at a b
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  apply h.no_agree small _ _ (varies (proper_single hp i)) (varies (proper_single hq j))
  intro x hx
  simp [hi x hx,hj x hx]

/-- If two retained edges cannot reach each other, color every vertex of
the first component true and the rest false. Both sides then vary. -/
theorem Separates.connected (h : Separates d L R) (small : F.card < d) :
    EdgeConnected L R F := by
  classical
  intro a b ha hb
  by_contra bad
  let reach (x : Fin m) := Relation.EqvGen (Adjacent L R F) a x
  have yes : reach a := Relation.EqvGen.refl a
  have no : ¬ reach b := bad
  let label {t : ℕ} (P : Fin m → Fin t) (i : Fin t) :=
    decide (∃ x, x ∉ F ∧ reach x ∧ P x = i)
  have same {t : ℕ} (P : Fin m → Fin t)
      (edge : ∀ x y, P x = P y → L x = L y ∨ R x = R y)
      (x : Fin m) (hx : x ∉ F) : label P (P x) = decide (reach x) := by
    unfold label
    apply decide_eq_decide.mpr
    refine ⟨fun e => ?_,fun r => ⟨x,hx,r,rfl⟩⟩
    obtain ⟨y,hy,yr,eq⟩ := e
    exact Relation.EqvGen.trans _ _ _ yr
      (Relation.EqvGen.rel _ _ ⟨hy,hx,edge _ _ eq⟩)
  have left := same L (fun _ _ => Or.inl)
  have right := same R (fun _ _ => Or.inr)
  exact h.no_agree small (label L) (label R)
    ⟨L a,L b,by simp [left a ha,left b hb,yes,no]⟩
    ⟨R a,R b,by simp [right a ha,right b hb,yes,no]⟩
    (fun x hx => (left x hx).trans (right x hx).symm)

/-- Agreement on retained edges forces a single common label there. -/
theorem constant_reachable {u : Fin p → Bool} {v : Fin q → Bool}
    (agree : ∀ x, x ∉ F → u (L x) = v (R x)) {x y : Fin m}
    (walk : Relation.EqvGen (Adjacent L R F) x y) : u (L x) = u (L y) := by
  induction walk with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel a b h =>
    obtain ⟨ha,hb,eq|eq⟩ := h
    · exact congrArg _ eq
    · rw [agree a ha,agree b hb,eq]

/-- Sharp graph criterion, including schedules with isolated residues.
Deleting fewer than d edges must leave one edge component and cover
at least one part of the bipartition in full. -/
theorem separates_iff_delete (hp : 1 < p) (hq : 1 < q) :
    Separates d L R ↔ ∀ F : Finset (Fin m), F.card < d →
      EdgeConnected L R F ∧ (Covered L F ∨ Covered R F) := by
  refine ⟨fun h _ small => ⟨h.connected small,h.covered small hp hq⟩,?_⟩
  rintro h u v ⟨i,i',hu⟩ ⟨j,j',hv⟩
  let F := univ.filter fun x => u (L x) ≠ v (R x)
  by_contra! small
  have agree (x : Fin m) (hx : x ∉ F) : u (L x) = v (R x) := by simpa [F] using hx
  obtain ⟨conn,cov|cov⟩ := h F small
  · obtain ⟨a,ha,rfl⟩ := cov i
    obtain ⟨b,hb,rfl⟩ := cov i'
    exact hu (constant_reachable agree (conn a b ha hb))
  · obtain ⟨a,ha,rfl⟩ := cov j
    obtain ⟨b,hb,rfl⟩ := cov j'
    exact hv ((agree a ha).symm.trans ((constant_reachable agree (conn a b ha hb)).trans
      (agree b hb)))

assert_kernel_only Separates.no_agree
assert_kernel_only Separates.covered
assert_kernel_only Separates.connected
assert_kernel_only constant_reachable
assert_kernel_only separates_iff_delete
end TetraStereo.Combinatorics.Universal.Recover.Sparse
