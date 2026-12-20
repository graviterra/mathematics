import TetraStereo.Combinatorics.TermTable
import TetraStereo.Combinatorics.BoxClosed
import Mathlib.Tactic.DeriveCountable

/-!
A countable polynomial specification for the syntax of TermTable.
The numerical hypotheses concern finite lists of tests. The conclusion
is a single rank table and its rational realization. Coordinates of
unrelated terms may additionally satisfy prescribed product equations.
-/
namespace Graviterra.BoxTerms
open BoxTree RankForcing RankForcing.Term Filter Topology
noncomputable section
open Classical

deriving instance Countable for Poly
deriving instance Countable for Term

variable {Λ : Type} {n m : ℕ}
abbrev AnyTerm (Λ : Type) := Σ n, Term Λ n
abbrev Code (Λ : Type) := AnyTerm Λ ↪ ℕ
abbrev Products (Λ : Type) := AnyTerm Λ → AnyTerm Λ → AnyTerm Λ → Prop

theorem countable [Countable Λ] : Nonempty (Code Λ) := by
  obtain ⟨f,h⟩ := exists_injective_nat (AnyTerm Λ)
  exact ⟨⟨f,h⟩⟩

variable (e : Code Λ) (P : Products Λ)

/-- Cap each term by its arity and each unused coordinate by zero. -/
def caps : Caps := Function.extend e Sigma.fst (fun _ => 0)

lemma cap_at (a : Term Λ n) : caps e (e ⟨n,a⟩) = n :=
  e.injective.extend_apply _ _ _

def v (a : Term Λ n) : Poly := .var (e ⟨n,a⟩)

/-- Both directions of each equality will be requested. The matrix
formula adds the subtracted terms to the other side. -/
inductive Equation : Poly → Poly → Prop where
  | zero (n : ℕ) : Equation (v e (.zero n)) (.num 0)
  | norm (n : ℕ) : Equation (v e (.all n)) (.num n)
  | modular {n : ℕ} (a b : Term Λ n) :
      Equation (.plus (v e (.meet a b)) (v e (.join a b))) (.plus (v e a) (v e b))
  | matrix {m n : ℕ} (t : Fin m → Fin n → ℚ) (a : Term Λ n) (b : Term Λ m) :
      Equation (.plus (v e (.join (.push t a) b)) (v e (.meet a (.pull t b))))
        (.plus (v e a) (v e b))
  | product (a b d : AnyTerm Λ) (h : P a b d) :
      Equation (.var (e d)) (.times (.var (e a)) (.var (e b)))

inductive Required : Poly × Poly → Prop where
  | forward {p q : Poly} (h : Equation e P p q) : Required (p,q)
  | reverse {p q : Poly} (h : Equation e P p q) : Required (q,p)
  | inclusion {n : ℕ} (a b : Term Λ n) (h : Valid a b) : Required (v e a,v e b)

/-- Only coverage is needed. Extra polynomial inequalities and repetitions
are harmless as long as the chosen list stays finitely feasible. -/
def Covers (c : Tests) := ∀ t, Required e P t → ∃ j, c j = t

theorem enumeration : ∃ c : Tests, Covers e P c ∧ ∀ j, Required e P (c j) := by
  letI : Nonempty (Subtype (Required e P)) := ⟨⟨_,.forward (.zero 0)⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Subtype (Required e P))
  refine ⟨fun j => (f j).val, fun t ht => ?_, fun j => (f j).property⟩
  obtain ⟨j,hj⟩ := hf ⟨t,ht⟩
  exact ⟨j, congrArg Subtype.val hj⟩

section FromSolution
variable {e P} {c : Tests} (cover : Covers e P c)
variable {x : BoxTree.Table} (sol : Solution (caps e) c x)
include cover sol

lemma satisfies (t : Poly × Poly) (h : Required e P t) :
    t.1.read x ≤ t.2.read x := by
  obtain ⟨j,rfl⟩ := cover t h
  exact sol.2 j

lemma equation {p q : Poly} (h : Equation e P p q) :
    p.read x = q.read x :=
  le_antisymm (satisfies cover sol _ (.forward h)) (satisfies cover sol _ (.reverse h))

/-- Construct all fields from polynomial inequalities. -/
def rules : Rules Λ Valid where
  r {n} a := x (e ⟨n,a⟩)
  zero n := by simpa [Poly.read,v] using equation cover sol (.zero n)
  norm n := by simpa [Poly.read,v] using equation cover sol (.norm n)
  mono {n} {a b} h := satisfies cover sol _ (.inclusion a b h)
  modular a b := equation cover sol (.modular a b)
  matrix t a b := by
    have h := equation cover sol (.matrix t a b)
    simp only [Poly.read,v] at h
    linarith only [h]

lemma rules_product (a b d : AnyTerm Λ) (h : P a b d) :
    (rules cover sol).r d.2 = (rules cover sol).r a.2 * (rules cover sol).r b.2 :=
  equation cover sol (.product a b d h)

lemma rules_bounds (a : Term Λ n) : 0 ≤ (rules cover sol).r a ∧ (rules cover sol).r a ≤ n := by
  simpa only [cap_at] using sol.1 (e ⟨n,a⟩)
end FromSolution

variable {e P} {c : Tests}

section Numeric
variable (cover : Covers e P c)

/-- Use either exact finite feasibility or the output of
`BoxTree.fromStages` with vanishing errors on each fixed constraint. -/
def chosenRules (hf : Feasible (caps e) c) : Rules Λ Valid :=
  rules cover (solves _ _ hf)

/-- Even the first n tests at tolerance 1/(n+1) suffice. -/
def selected (hf : Approximate (caps e) c) : Rules Λ Valid :=
  chosenRules cover (exactOfApprox _ _ hf)

variable (hf : Approximate (caps e) c)

theorem selectedProduct (a b d : AnyTerm Λ) (h : P a b d) :
    (selected cover hf).r d.2 = (selected cover hf).r a.2 * (selected cover hf).r b.2 :=
  rules_product cover (solves _ _ (exactOfApprox _ _ hf)) a b d h

theorem selectedInc (a b : Term Λ n) :
    (universal (selected cover hf)).representation.rel a ≤
      (universal (selected cover hf)).representation.rel b ↔
        (selected cover hf).r a - (selected cover hf).r (.meet a b) = 0 :=
  realized_iff _ a b

theorem selectedLimit (a : Term Λ n) :
    Tendsto (fun k => (approx (caps e) (tree _ _ (exactOfApprox _ _ hf)) k (e ⟨n,a⟩) : ℝ))
      atTop (𝓝 ((selected cover hf).r a)) :=
  converges _ _ _
end Numeric

section Closed

theorem continuous_read (p : Poly) : Continuous (fun x : BoxTree.Table => p.read x) := by
  induction p with
  | num => exact continuous_const
  | var i => exact continuous_apply i
  | plus _ _ hp hq => exact hp.add hq
  | times _ _ hp hq => exact hp.mul hq

/-- Optionally impose a countable family of further closed tests.
Here the general selector needs a closed-set oracle. -/
def combined (c : Tests) (C : ℕ → Set BoxTree.Table) (j : ℕ) : Set BoxTree.Table :=
  {x | (c j).1.read x ≤ (c j).2.read x} ∩ C j

variable {C : ℕ → Set BoxTree.Table} (hc : ∀ j, IsClosed (C j))
  (hf : Compatible (caps e) (combined c C))

include hc hf in
lemma jointSolution :
    Solution (caps e) c (result (caps e) (oracle _ _ hf)) ∧ ∀ j, result (caps e) (oracle _ _ hf) ∈ C j := by
  have closed (j : ℕ) : IsClosed (combined c C j) :=
    (isClosed_le (continuous_read (c j).1) (continuous_read (c j).2)).inter (hc j)
  obtain ⟨b,g⟩ := allClosed _ _ closed hf
  exact ⟨⟨b,fun j => (g j).1⟩,fun j => (g j).2⟩

def jointRules (cover : Covers e P c) : Rules Λ Valid :=
  rules cover (jointSolution hc hf).1

theorem jointProduct (cover : Covers e P c) (a b d : AnyTerm Λ) (h : P a b d) :
    (jointRules hc hf cover).r d.2 =
      (jointRules hc hf cover).r a.2 * (jointRules hc hf cover).r b.2 :=
  rules_product cover (jointSolution hc hf).1 a b d h
end Closed

section Converse
variable (e : Code Λ) (R : Rules Λ Valid)

/-- Encoding the selected rules back into an array uses zero on unused slots. -/
def encode : BoxTree.Table := Function.extend e (fun a => R.r a.2) (fun _ => 0)

lemma encode_at (a : AnyTerm Λ) : encode e R (e a) = R.r a.2 :=
  e.injective.extend_apply _ _ _

lemma encoded_bounds : Bounded (caps e) (encode e R) := by
  intro i
  by_cases h : ∃ a, e a = i
  · obtain ⟨⟨n,a⟩,rfl⟩ := h
    rw [encode_at,cap_at,← R.zero n,← R.norm n]
    exact ⟨R.mono (fun X => by simp [eval]), R.mono (fun X => by simp [eval])⟩
  simp [caps, encode, Function.extend, h]

variable {e R}

lemma recover (cover : Covers e P c) {x : BoxTree.Table} (sol : Solution (caps e) c x) :
    encode e (rules cover sol) = x := by
  funext i
  by_cases h : ∃ a, e a = i
  · obtain ⟨⟨n,a⟩,rfl⟩ := h
    rw [encode_at]
    rfl
  have u := sol.1 i
  simp [caps,Function.extend,h] at u
  simpa [encode,Function.extend,h] using le_antisymm u.1 u.2

theorem jointExtra {C : ℕ → Set BoxTree.Table} (hc : ∀ j, IsClosed (C j))
    (hf : Compatible (caps e) (combined c C)) (cover : Covers e P c) :
    ∀ j, encode e (jointRules hc hf cover) ∈ C j := by
  unfold jointRules
  rw [recover]
  exact (jointSolution hc hf).2

def Independent (P : Products Λ) (R : Rules Λ Valid) :=
  ∀ a b d, P a b d → R.r d.2 = R.r a.2 * R.r b.2

lemma holds (hI : Independent P R) {p q : Poly} (h : Equation e P p q) :
    p.read (encode e R) = q.read (encode e R) := by
  cases h with
  | zero n => simp [Poly.read,v,encode_at,R.zero]
  | norm n => simp [Poly.read,v,encode_at,R.norm]
  | modular a b => simpa [Poly.read,v,encode_at] using R.modular a b
  | matrix t a b =>
    simp only [Poly.read,v,encode_at]
    linarith only [R.matrix t a b]
  | product a b d h => simpa [Poly.read,encode_at] using hI a b d h

/-- For an exact enumeration, approximate finite feasibility is also
necessary. No analytic loss is incurred by the selection step itself. -/
theorem equivalent (cover : Covers e P c) (pure : ∀ j, Required e P (c j)) :
    Approximate (caps e) c ↔ ∃ R : Rules Λ Valid, Independent P R := by
  constructor
  · intro h
    exact ⟨selected cover h,selectedProduct cover h⟩
  rintro ⟨R,hI⟩ n
  refine ⟨encode e R,encoded_bounds e R, fun j _ => ?_⟩
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  generalize ht : c j = t
  have req := pure j
  rw [ht] at req
  cases req with
  | forward h => exact (holds hI h).le
  | reverse h => exact (holds hI h).ge
  | inclusion a b h => simpa [Poly.read,v,encode_at] using R.mono h
end Converse

#print axioms countable
#print axioms enumeration
#print axioms rules
#print axioms selectedProduct
#print axioms selectedInc
#print axioms selectedLimit
#print axioms jointProduct
#print axioms jointExtra
#print axioms equivalent
end
end Graviterra.BoxTerms
