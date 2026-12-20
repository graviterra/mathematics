import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! Conservativity for adjoining witnesses in a rank geometry.
    C consists of finite linear constraints on formal rational variables.
    The smaller constraint is the stronger one. -/
namespace Graviterra.RankForcing
noncomputable section
variable {C : Type*} [SemilatticeInf C]

/-- h measures codimension. Submodularity in this form expresses that adding
a fixed constraint can only cost less in a more restricted context. -/
structure Cost (C : Type*) [SemilatticeInf C] where
  h : C → ℝ
  anti : Antitone h
  diminish : ∀ {a b : C}, a ≤ b → ∀ c, h (a ⊓ c) - h a ≤ h (b ⊓ c) - h b

namespace Cost
variable (R : Cost C)
def gap (a b : C) := R.h (a ⊓ b) - R.h a

lemma nonneg (a b : C) : 0 ≤ R.gap a b := sub_nonneg.mpr (R.anti inf_le_left)
lemma zero {a b : C} (h : a ≤ b) : R.gap a b = 0 := by
  simp [gap, inf_eq_left.mpr h]
lemma mono {a b : C} (h : a ≤ b) (c : C) : R.gap a c ≤ R.gap b c :=
  R.diminish h c
lemma chain (a b c : C) :
    R.gap a (b ⊓ c) = R.gap a b + R.gap (a ⊓ b) c := by
  unfold gap
  rw [← inf_assoc]
  linarith
lemma split (a b c : C) : R.gap a (b ⊓ c) ≤ R.gap a b + R.gap a c := by
  rw [R.chain]
  exact add_le_add le_rfl (R.mono inf_le_left c)
lemma triangle (a b c : C) : R.gap a c ≤ R.gap a b + R.gap (a ⊓ b) c := by
  rw [← R.chain]
  exact sub_le_sub_left_aux (R.anti (inf_le_inf_left a inf_le_right))
  where
    sub_le_sub_left_aux {x y : ℝ} (h : x ≤ y) : x - R.h a ≤ y - R.h a := by linarith

variable [OrderTop C]
/-- D is a base of finite constraints, closed under conjunction. -/
structure Base (C : Type*) [SemilatticeInf C] [OrderTop C] where
  mem : C → Prop
  empty : mem ⊤
  pair : ∀ {a b}, mem a → mem b → mem (a ⊓ b)

def Holds (D : Base C) (c : C) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a, D.mem a ∧ R.gap a c < ε

theorem holds_base {D : Base C} {c} (hc : D.mem c) : R.Holds D c :=
  fun _ he => ⟨c,hc,by rw [R.zero le_rfl]; exact he⟩
theorem follows {D : Base C} {b c : C} (hb : R.Holds D b)
    (hc : R.gap b c = 0) : R.Holds D c := by
  intro ε he
  obtain ⟨a,ha,h⟩ := hb ε he
  refine ⟨a,ha,?_⟩
  linarith [R.triangle a b c, R.mono (inf_le_right (a := a) (b := b)) c]
theorem both {D : Base C} {b c} (hb : R.Holds D b) (hc : R.Holds D c) :
    R.Holds D (b ⊓ c) := by
  intro ε he
  obtain ⟨a,ha,h⟩ := hb (ε/2) (half_pos he)
  obtain ⟨d,hd,k⟩ := hc (ε/2) (half_pos he)
  refine ⟨a ⊓ d,D.pair ha hd,?_⟩
  linarith [R.split (a ⊓ d) b c, R.mono (show a ⊓ d ≤ a from inf_le_left) b,
    R.mono (show a ⊓ d ≤ d from inf_le_right) c]
theorem allOf {I : Type*} {D : Base C} (s : Finset I) (p : I → C)
    (h : ∀ i ∈ s, R.Holds D (p i)) : R.Holds D (s.inf p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R.holds_base D.empty
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    exact R.both (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Cost
open Cost
variable [OrderTop C]

/-- Jobs i request witnesses for pre i. Post i includes the defining
equation and all required memberships. The projected cost formula only
involves one fresh block at a time. -/
structure Scheme (R : Cost C) where
  init : Base C
  old : ℕ → C → Prop
  initOld : ∀ c, init.mem c → old 0 c
  grow : ∀ n c, old n c → old (n+1) c
  top : ∀ n, old n ⊤
  meet : ∀ n a b, old n a → old n b → old n (a ⊓ b)
  Job : ℕ → Type
  pre : ∀ n, Job n → C
  post : ∀ n, Job n → C
  before : ∀ n i, old n (pre n i)
  after : ∀ n i, old (n+1) (post n i)
  fiber : ∀ n, Job n → ℝ
  project : ∀ n (i : Job n) (s : Finset (Job n)), i ∉ s → ∀ a, old n a →
    R.h ((a ⊓ s.inf (post n)) ⊓ post n i) =
    R.h ((a ⊓ s.inf (post n)) ⊓ pre n i) + fiber n i

namespace Scheme
variable {R : Cost C} (S : Scheme R)
open Classical

def extend (n : ℕ) (D : Base C) : Base C where
  mem c := ∃ a, D.mem a ∧ ∃ s : Finset (S.Job n),
    (∀ i ∈ s, R.Holds D (S.pre n i)) ∧ c = a ⊓ s.inf (S.post n)
  empty := ⟨⊤,D.empty,∅,by simp,by simp⟩
  pair := by
    rintro _ _ ⟨a,ha,s,hs,rfl⟩ ⟨b,hb,t,ht,rfl⟩
    refine ⟨a ⊓ b,D.pair ha hb,s ∪ t,?_,?_⟩
    · intro i hi
      exact (Finset.mem_union.mp hi).elim (hs i) (ht i)
    · rw [Finset.inf_union]; ac_rfl

def stage (S : Scheme R) : ℕ → Base C
  | 0 => S.init
  | n+1 => S.extend n (S.stage n)

lemma oldStage (n : ℕ) (a : C) (ha : (S.stage n).mem a) : S.old n a := by
  induction n generalizing a with
  | zero => exact S.initOld _ ha
  | succ n ih =>
    obtain ⟨b,hb,s,hs0,rfl⟩ := ha
    refine S.meet _ _ _ (S.grow _ _ (ih b hb)) ?_
    clear hb hs0
    induction s using Finset.induction_on with
    | empty => simpa using S.top (n+1)
    | @insert i s _ hs =>
      rw [Finset.inf_insert]
      exact S.meet _ _ _ (S.after n i) hs

lemma persists {n : ℕ} {c : C} (h : R.Holds (S.stage n) c) :
    R.Holds (S.stage (n+1)) c := by
  intro ε he
  obtain ⟨a,ha,ea⟩ := h ε he
  exact ⟨a,⟨a,ha,∅,by simp,by simp⟩,ea⟩

lemma admitJob {n} (i : S.Job n) (h : R.Holds (S.stage n) (S.pre n i)) :
    R.Holds (S.stage (n+1)) (S.post n i) := by
  apply R.holds_base
  exact ⟨⊤,(S.stage n).empty,{i},by simpa using h,by simp⟩

lemma eliminate (n : ℕ) (s : Finset (S.Job n)) (a b : C) (ha : S.old n a) (hb : S.old n b) :
    R.gap (a ⊓ s.inf (S.post n)) b = R.gap (a ⊓ s.inf (S.pre n)) b := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    have p := S.project n i s hi a ha
    have q := S.project n i s hi (a ⊓ b) (S.meet n _ _ ha hb)
    rw [Finset.inf_insert,Finset.inf_insert,
      show a ⊓ (S.pre n i ⊓ s.inf (S.pre n)) = a ⊓ S.pre n i ⊓ s.inf (S.pre n) by ac_rfl,
      ← ih (a ⊓ S.pre n i) (S.meet n _ _ ha (S.before n i))]
    unfold Cost.gap
    simp only [inf_assoc, inf_left_comm, inf_comm] at p q ⊢
    linarith

theorem conservative {n} {b : C} (hb : S.old n b) (h : R.Holds (S.stage (n+1)) b) :
    R.Holds (S.stage n) b := by
  intro ε he
  obtain ⟨_,⟨a,ha,s,hs,rfl⟩,k⟩ := h (ε/2) (half_pos he)
  rw [S.eliminate n s a b (S.oldStage n a ha) hb] at k
  obtain ⟨d,hd,v⟩ := R.allOf s _ hs (ε/2) (half_pos he)
  let p := s.inf (S.pre n)
  refine ⟨a ⊓ d,(S.stage n).pair ha hd,?_⟩
  have left := R.mono (show a ⊓ d ≤ d from inf_le_right) p
  have right := R.mono (show (a ⊓ d) ⊓ p ≤ a ⊓ p from inf_le_inf_right _ inf_le_left) b
  have tri := R.triangle (a ⊓ d) p b
  change R.gap (a ⊓ p) b < _ at k
  change R.gap d p < _ at v
  linarith

def forced (c : C) := ∃ n, R.Holds (S.stage n) c

theorem later {c : C} {n m : ℕ} (h : R.Holds (S.stage n) c) (le : n ≤ m) :
    R.Holds (S.stage m) c := by
  induction le with
  | refl => exact h
  | step _ ih => exact S.persists ih

theorem restrict {c : C} {n : ℕ} (hc : S.old n c) (h : S.forced c) :
    R.Holds (S.stage n) c := by
  obtain ⟨m,hm⟩ := h
  rcases le_total m n with l|l
  · exact S.later hm l
  suffices ∀ j, R.Holds (S.stage (n+j)) c → R.Holds (S.stage n) c by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    exact this j hm
  have future (j : ℕ) : S.old (n+j) c := by
    induction j with
    | zero => exact hc
    | succ _ ih => exact S.grow _ _ ih
  intro j
  induction j with
  | zero => exact id
  | succ j ih => exact fun e => ih (S.conservative (future j) e)

theorem realize {n} (i : S.Job n) (h : S.forced (S.pre n i)) : S.forced (S.post n i) :=
  ⟨n+1,S.admitJob i (S.restrict (S.before n i) h)⟩

theorem implies {a b : C} (ha : S.forced a) (h : R.gap a b = 0) : S.forced b :=
  let ⟨n,hn⟩ := ha
  ⟨n, R.follows hn h⟩

theorem weaken {a b : C} (ha : S.forced a) (h : a ≤ b) : S.forced b :=
  S.implies ha (R.zero h)

theorem true_top : S.forced ⊤ := ⟨0,R.holds_base S.init.empty⟩

theorem and_iff {a b : C} : S.forced (a ⊓ b) ↔ S.forced a ∧ S.forced b := by
  refine ⟨fun e => ⟨S.weaken e inf_le_left, S.weaken e inf_le_right⟩, ?_⟩
  rintro ⟨⟨n,hn⟩,⟨m,hm⟩⟩
  exact ⟨max n m,R.both (S.later hn (le_max_left _ _)) (S.later hm (le_max_right _ _))⟩

/-- An initial strictly positive obstruction is never lost. -/
theorem separates {c : C} (hc : S.old 0 c) {d : ℝ} (hd : 0 < d)
    (lo : ∀ a, S.init.mem a → d ≤ R.gap a c) : ¬ S.forced c := by
  intro h
  obtain ⟨a,ha,e⟩ := S.restrict hc h d hd
  exact (lo a ha).not_gt e

end Scheme
#print axioms Scheme.conservative
#print axioms Scheme.realize
#print axioms Scheme.separates
end
end Graviterra.RankForcing
