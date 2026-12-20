import TetraStereo.Combinatorics.Cylinder
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finsupp.Encodable

/-! Build the sequence of conservative extensions from ordinary linear
equations. Every fresh block has a new time coordinate. -/
namespace Graviterra.RankForcing
open Filter RationalPoints
noncomputable section
open Classical
abbrev Key (J : Type) := ℕ × J × ℕ
abbrev Vars (J : Type) := Key J →₀ ℚ
abbrev Values (J : Type) (W : Type*) := Key J → W

variable {J I : Type} {C W : Type*} [Lattice C] [OrderTop C]
    [AddCommGroup W] [Module ℚ W] {m n : ℕ}

def ev (w : Values J W) := Finsupp.linearCombination ℚ w
def block (d : ℕ) (j : J) (n : ℕ) : Fin n → Vars J :=
  fun k => Finsupp.single (d,j,k.val) 1

@[simp] theorem atBlock (w : Values J W) (d : ℕ) (j : J) (k : Fin n) :
    ev w (block d j n k) = w (d,j,k.val) := by simp [ev,block]

def early (d : ℕ) (x : Fin n → Vars J) := ∀ i, ∀ k ∈ (x i).support, k.1 ≤ d

theorem bounded (x : Fin n → Vars J) : ∃ d, early d x := by
  refine ⟨Finset.univ.sup (fun i => (x i).support.sup Prod.fst),?_⟩
  intro i k hk
  exact (Finset.le_sup (f := Prod.fst) hk).trans
    (Finset.le_sup (f := fun j => (x j).support.sup Prod.fst) (Finset.mem_univ i))

def onlyOn (d : ℕ) (j : J) : Set (Values J W) :=
  {w | ∀ k, (k.1 ≠ d ∨ k.2.1 ≠ j) → w k = 0}

theorem earlier {w : Values J W} {d e : ℕ} {j : J}
    (h : w ∈ onlyOn d j) (lt : e < d) {x : Fin n → Vars J} (hx : early e x) :
    ev w ∘ x = 0 := by
  ext i
  change Finsupp.linearCombination ℚ w (x i) = 0
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  exact Finset.sum_eq_zero fun k hk => by
    rw [h k (.inl (ne_of_lt (lt_of_le_of_lt (hx i k hk) lt))),smul_zero]

theorem other {w : Values J W} {d e : ℕ} {j k : J}
    (h : w ∈ onlyOn d j) (away : e ≠ d ∨ k ≠ j) :
    ev w ∘ block e k n = 0 := by
  ext i
  simpa using h (e,k,i.val) away

theorem replaceBlock (w : Values J W) (d : ℕ) (j : J) (y : Fin n → W) :
    ∃ v : Values J W, ev v ∘ block d j n = y ∧ w - v ∈ onlyOn d j := by
  let v : Values J W := fun k =>
    if k.1 = d ∧ k.2.1 = j then
      if hk : k.2.2 < n then y ⟨k.2.2,hk⟩ else 0
    else w k
  refine ⟨v,?_,?_⟩
  · ext i
    simp [v]
  · intro k hk
    rcases hk with hk|hk <;> simp [v,hk]

/-- A job kind is an ordinary relation on a visible tuple and a witness
tuple. The hypothesis is the pointwise projection rule in the raw space. -/
structure Requests (I J : Type) {C W : Type*} [Lattice C] [OrderTop C]
    [AddCommGroup W] [Module ℚ W] (K : Cylinders C (Values J W)) where
  a : I → ℕ
  b : I → ℕ
  pre : ∀ i, (Fin (a i) → W) → Prop
  post : ∀ i, (Fin (a i) → W) → (Fin (b i) → W) → Prop
  proj : ∀ i x, pre i x ↔ ∃ y, post i x y
  test : ∀ i, (Fin (a i) → Vars J) → C
  relation : ∀ i, (Fin (a i) → Vars J) → (Fin (b i) → Vars J) → C
  testOK : ∀ i x w, w ∈ K.sub (test i x) ↔ pre i (ev w ∘ x)
  relOK : ∀ i x y w, w ∈ K.sub (relation i x y) ↔ post i (ev w ∘ x) (ev w ∘ y)
  code : (Σ i, Fin (a i) → Vars J) ↪ J

namespace Requests
variable {K : Cylinders C (Values J W)} (Q : Requests I J K)
theorem nullPre (i : I) : Q.pre i 0 := by
  have e := (Q.testOK i 0 0).mp (K.sub _).zero_mem
  rwa [show ev (0 : Values J W) ∘ (0 : Fin (Q.a i) → Vars J) = 0 by ext; simp] at e

theorem nullPost (i : I) : Q.post i 0 0 := by
  have e := (Q.relOK i 0 0 0).mp (K.sub _).zero_mem
  simpa only [show ∀ l, ev (0 : Values J W) ∘ (0 : Fin l → Vars J) = 0 by
    intro; ext; simp] using e

abbrev Task (d : ℕ) := {p : Σ i, Fin (Q.a i) → Vars J // early d p.2}

def laterVars {d} (p : Q.Task d) := block (d+1) (Q.code p.1) (Q.b p.1.1)

theorem fillJob {d} (p : Q.Task d) (w : Values J W)
    (h : w ∈ K.sub (Q.test p.val.1 p.val.2)) :
    ∃ v ∈ K.sub (Q.relation p.val.1 p.val.2 (Q.laterVars p)),
      w - v ∈ onlyOn (d+1) (Q.code p.val) := by
  obtain ⟨y,hy⟩ := (Q.proj _ _).mp ((Q.testOK _ _ _).mp h)
  obtain ⟨v,hv,hw⟩ := replaceBlock w (d+1) (Q.code p.val) y
  refine ⟨v,(Q.relOK _ _ _ _).mpr ?_,hw⟩
  have same : ev v ∘ p.val.2 = ev w ∘ p.val.2 := by
    have z := earlier hw (Nat.lt_succ_self d) p.property
    ext i
    have e := congrFun z i
    simp only [Function.comp_apply,Pi.zero_apply,ev,Finsupp.linearCombination_apply,
      Finsupp.sum,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,sub_eq_zero] at e
    exact e.symm
  rw [same, show ev v ∘ Q.laterVars p = y from hv]
  exact hy


structure Start {J : Type} {C W : Type*} [Lattice C] [OrderTop C] [AddCommGroup W]
    [Module ℚ W] (K : Cylinders C (Values J W)) where
  base : Cost.Base C
  free : ∀ a, base.mem a → ∀ n (i : J), onlyOn (n+1) i ⊆ (K.sub a : Set (Values J W))

variable (B : Start K)

def plan : Wires K where
  base := B.base
  Job := Q.Task
  wire d p := onlyOn (d+1) (Q.code p.val)
  pre _ p := Q.test p.val.1 p.val.2
  post _ p := Q.relation p.val.1 p.val.2 (Q.laterVars p)
  baseFree a ha n _ := B.free a ha n _
  preFree := by
    intro n i m le j w hw
    apply (Q.testOK _ _ _).mpr
    rw [earlier hw (Nat.lt_succ_of_le le) i.property]
    exact Q.nullPre _
  postFree := by
    intro n i m lt j w hw
    apply (Q.relOK _ _ _ _).mpr
    rw [earlier hw (by omega : n < m+1) i.property,
      show ev w ∘ Q.laterVars i = 0 from
        other hw (Or.inl (by omega : n+1 ≠ m+1))]
    exact Q.nullPost _
  separate := by
    intro n i j ne w hw
    have e : Q.code j.val ≠ Q.code i.val :=
      fun h => ne (Subtype.ext (Q.code.injective h.symm))
    apply (Q.relOK _ _ _ _).mpr
    rw [earlier hw (Nat.lt_succ_self n) j.property,
      show ev w ∘ Q.laterVars j = 0 from other hw (Or.inr e)]
    exact Q.nullPost _
  forget := by
    intro _ i
    apply K.sub.le_iff_le.mp
    intro w h
    exact (Q.testOK _ _ _).mpr ((Q.proj _ _).mpr ⟨_,(Q.relOK _ _ _ _).mp h⟩)
  fill _ := Q.fillJob

def points : Points (Vars J) W (Values J W) where
  F := K.tests (Q.plan B).system
  ev := ev

/-- All applicable existential queries hold in a single quotient, including
queries about tuples of expressions containing earlier witnesses. -/
theorem witnesses (i : I) (x : Fin (Q.a i) → Vars J)
    (h : ∀ᶠ w in (Q.points B).F, Q.pre i (ev w ∘ x)) :
    ∃ y : Fin (Q.b i) → Vars J, ∀ᶠ w in (Q.points B).F,
      Q.post i (ev w ∘ x) (ev w ∘ y) := by
  obtain ⟨d,hd⟩ := bounded x
  let p : Q.Task d := ⟨⟨i,x⟩,hd⟩
  have test : ∀ᶠ w in K.tests (Q.plan B).system, w ∈ K.sub ((Q.plan B).pre d p) :=
    h.mono fun w hw => (Q.testOK i x w).mpr hw
  refine ⟨Q.laterVars p,?_⟩
  exact ((Q.plan B).job d p test).mono fun w hw => (Q.relOK i x (Q.laterVars p) w).mp hw

end Requests
#print axioms Requests.fillJob
#print axioms Requests.witnesses
end
end Graviterra.RankForcing
