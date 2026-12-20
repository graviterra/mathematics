import TetraStereo.Combinatorics.RankForcing
import TetraStereo.Combinatorics.RationalPoints

/-! A finite-cylinder algebra. Fresh-variable projection follows from modularity:
if imposing a witness on one new block costs a constant fiber codimension,
putting unrelated conditions on old blocks costs exactly the same. -/
namespace Graviterra.RankForcing
open Filter RationalPoints
noncomputable section
variable {C Ω : Type*} [Lattice C] [OrderTop C] [AddCommGroup Ω] [Module ℚ Ω]

/-- Constraints live on a common space of assignments. Only cylinders,
not all algebraic subspaces, need a codimension. -/
structure Cylinders (C Ω : Type*) [Lattice C] [OrderTop C] [AddCommGroup Ω] [Module ℚ Ω] where
  sub : C ↪o Submodule ℚ Ω
  top : sub ⊤ = ⊤
  inf : ∀ a b, sub (a ⊓ b) = sub a ⊓ sub b
  sup : ∀ a b, sub (a ⊔ b) = sub a ⊔ sub b
  h : C → ℝ
  anti : Antitone h
  modular : ∀ a b, h (a ⊓ b) + h (a ⊔ b) = h a + h b

namespace Cylinders
variable (K : Cylinders C Ω)

def cost : Cost C where
  h := K.h
  anti := K.anti
  diminish := by
    intro a b h c
    linarith [K.modular a c, K.modular b c, K.anti (sup_le_sup_right h c)]

lemma meetFin {I : Type*} (s : Finset I) (f : I → C) (x : Ω) :
    x ∈ K.sub (s.inf f) ↔ ∀ i ∈ s, x ∈ K.sub (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [K.top]
  | @insert i s _ ih => simp [K.inf,ih]

/-- If Y is the witness constraint and B its projection, any assignment
satisfying B can be made to satisfy Y by changing only the fresh block.
A contains all changes on that block. -/
lemma fiber {A B Y : C} (sub : Y ≤ B)
    (lift : ∀ x ∈ K.sub B, ∃ y ∈ K.sub Y, x-y ∈ K.sub A) :
    K.h (A ⊓ Y) = K.h (A ⊓ B) + (K.h Y - K.h B) := by
  have e : A ⊔ Y = A ⊔ B := by
    apply le_antisymm (sup_le_sup_left sub A)
    refine sup_le le_sup_left (K.sub.le_iff_le.mp ?_)
    rw [K.sup]
    intro x hx
    obtain ⟨y,hy,h⟩ := lift x hx
    exact Submodule.mem_sup.mpr ⟨x-y,h,y,hy,sub_add_cancel _ _⟩
  linarith [K.modular A Y, K.modular A B, congrArg K.h e]

def tests (S : Scheme K.cost) : Filter Ω where
  sets := {u | ∃ c, S.forced c ∧ (K.sub c : Set Ω) ⊆ u}
  univ_sets := ⟨⊤, S.true_top, Set.subset_univ _⟩
  sets_of_superset := by
    rintro a b ⟨c,h,e⟩ f
    exact ⟨c,h,e.trans f⟩
  inter_sets := by
    rintro a b ⟨c,h,e⟩ ⟨d,k,f⟩
    refine ⟨c ⊓ d,S.and_iff.mpr ⟨h,k⟩,?_⟩
    rw [K.inf]
    exact fun x hx => ⟨e hx.1,f hx.2⟩

theorem truth (S : Scheme K.cost) (a : C) :
    (∀ᶠ w in K.tests S, w ∈ K.sub a) ↔ S.forced a := by
  constructor
  · rintro ⟨c,h,e⟩
    exact S.weaken h (K.sub.le_iff_le.mp e)
  · exact fun h => ⟨a,h,Set.Subset.rfl⟩

end Cylinders
open Cost

/-- A family of disjoint blocks of variables, one for each job in a round.
The support tests are on assignments before imposing any conditions. -/
structure Wires (K : Cylinders C Ω) where
  base : Base C
  Job : ℕ → Type
  wire : ∀ n, Job n → Set Ω
  pre : ∀ n, Job n → C
  post : ∀ n, Job n → C
  baseFree : ∀ a, base.mem a → ∀ n i, wire n i ⊆ K.sub a
  preFree : ∀ n i m, n ≤ m → ∀ j, wire m j ⊆ K.sub (pre n i)
  postFree : ∀ n i m, n < m → ∀ j, wire m j ⊆ K.sub (post n i)
  separate : ∀ n i j, i ≠ j → wire n i ⊆ K.sub (post n j)
  forget : ∀ n i, post n i ≤ pre n i
  fill : ∀ n i x, x ∈ K.sub (pre n i) → ∃ y ∈ K.sub (post n i), x-y ∈ wire n i

namespace Wires
variable {K : Cylinders C Ω} (D : Wires K)

def system : Scheme K.cost where
  init := D.base
  old n a := ∀ m, n ≤ m → ∀ i, D.wire m i ⊆ K.sub a
  initOld c hc m _ i := D.baseFree c hc m i
  grow n c h m le := h m (Nat.le_trans (Nat.le_succ _) le)
  top := by intros; rw [K.top]; exact fun _ _ => Submodule.mem_top
  meet := by
    intro _ a b ha hb m h i
    rw [K.inf]
    exact fun _ e => ⟨ha m h i e,hb m h i e⟩
  Job := D.Job
  pre := D.pre
  post := D.post
  before := D.preFree
  after := D.postFree
  fiber n i := K.h (D.post n i) - K.h (D.pre n i)
  project := by
    intro n i s hs a ha
    apply K.fiber (D.forget n i)
    intro x hx
    obtain ⟨y,hy,hw⟩ := D.fill n i x hx
    refine ⟨y,hy,?_⟩
    rw [K.inf]
    exact ⟨ha n le_rfl i hw,(K.meetFin _ _ _).mpr fun j hj =>
      D.separate n i j (by rintro rfl; contradiction) hw⟩

theorem job (n : ℕ) (i : D.Job n)
    (h : ∀ᶠ w in K.tests D.system, w ∈ K.sub (D.pre n i)) :
    ∀ᶠ w in K.tests D.system, w ∈ K.sub (D.post n i) :=
  (K.truth _ _).mpr (D.system.realize (n := n) i ((K.truth _ _).mp h))
end Wires

#print axioms Cylinders.fiber
#print axioms Wires.job
end
end Graviterra.RankForcing
