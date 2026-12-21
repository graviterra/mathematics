import TetraStereo.Combinatorics.ProductSupport

/-! # Extending a finite path to a larger set of coordinates

Every added coordinate is discrete at and below zero and indiscrete
above zero. Extending in two stages therefore gives exactly the same
partition as extending in one stage, including at the boundary.
-/
namespace Graviterra.Scope
open CubeAdapt LossGrid LossGrid.Join
noncomputable section

variable {ι : Type} (A : ι → Type)

abbrev Box (s : Finset ι) := ∀ i : s, A i.val

structure Name where
  support : Finset ι
  P : ℝ → Setoid (Box A support)
  path : Path P

variable [DecidableEq ι] {r s t : Finset ι}

/-- Restriction to an included support and to the complementary coordinates. -/
def split (le : s ⊆ t) : Box A t ≃ Box A s × Box A (t \ s) where
  toFun v := (fun i => v ⟨i.val,le i.property⟩,
    fun i => v ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩)
  invFun v i := if h : i.val ∈ s then v.1 ⟨i.val,h⟩
    else v.2 ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,h⟩⟩
  left_inv v := by
    funext i
    dsimp only
    split <;> rfl
  right_inv v := by
    apply Prod.ext
    · funext i
      exact dif_pos i.property
    funext i
    exact dif_neg (Finset.mem_sdiff.mp i.property).2

theorem split_fst (m : r ⊆ s) (le : s ⊆ t) (v : Box A t) :
    (split A m ((split A le v).1)).1 = (split A (m.trans le) v).1 := rfl

theorem split_snd_eq (le : s ⊆ t) (v w : Box A t) :
    (split A le v).2 = (split A le w).2 ↔ ∀ i : t, i.val ∉ s → v i = w i := by
  constructor
  · intro e i hi
    exact congrFun e ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hi⟩⟩
  intro e
  exact funext fun i => e _ (Finset.mem_sdiff.mp i.property).2

section
variable {T X B : Type} (e : T ≃ X × B) (P : ℝ → Setoid X)

def pad (a : ℝ) : Setoid T :=
  (productPath (both (axes X B) P (zeroPath B)) a).comap (separatePair e)

theorem pad_iff (a : ℝ) (v w : T) :
    (pad e P a).r v w ↔ (P a).r (e v).1 (e w).1 ∧ (a ≤ 0 → (e v).2 = (e w).2) :=
  (split_rule e P (zeroPath B) a v w).trans (and_congr_right fun _ => zero_rel _ _ _)

theorem pull_path {Y : Type} (f : T ≃ Y) {Q : ℝ → Setoid Y} (p : Path Q) :
    Path (fun a => (Q a).comap f) where
  chain _ _ h _ _ d := p.chain h d
  uniform a x y := by
    have size (z : T) : Nat.card {w // ((Q a).comap f).r w z} =
        Nat.card {w // (Q a).r w (f z)} := Nat.card_congr (Equiv.subtypeEquiv f (fun _ => Iff.rfl))
    rw [size,size,p.uniform]
  early := by
    obtain ⟨a,h⟩ := p.early
    exact ⟨a,fun x y d => f.injective (h _ _ d)⟩
  late := by
    obtain ⟨a,h⟩ := p.late
    exact ⟨a,fun x y => h (f x) (f y)⟩
  left a x y d := p.left a (f x) (f y) d

theorem pad_valid [Fintype X] [Fintype B] (p : Path P) : Path (pad e P) :=
  pull_path (separatePair e) (couple (axes X B) p (zero_path B))
end

namespace Name
variable {A} (x : Name A)

def level (s : Finset ι) : ℝ → Setoid (Box A s) :=
  if m : x.support ⊆ s then pad (split A m) x.P else zeroPath _

theorem valid [∀ i, Fintype (A i)] (s : Finset ι) : Path (x.level s) := by
  by_cases m : x.support ⊆ s
  · rw [level,dif_pos m]
    exact pad_valid _ _ x.path
  rw [level,dif_neg m]
  exact zero_path _

theorem level_iff (m : x.support ⊆ s) (a : ℝ) (v w : Box A s) :
    (x.level s a).r v w ↔
      (x.P a).r (split A m v).1 (split A m w).1 ∧
        (a ≤ 0 → (split A m v).2 = (split A m w).2) := by
  rw [level,dif_pos m]
  exact pad_iff _ _ _ _ _

theorem level_self : x.level x.support = x.P := by
  funext a
  apply Setoid.ext
  intro v w
  rw [x.level_iff (Finset.Subset.refl _) a v w,split_snd_eq]
  exact ⟨fun d => d.1,fun d => ⟨d,fun _ i hi => (hi i.property).elim⟩⟩

theorem grow (m : x.support ⊆ s) (le : s ⊆ t) (a : ℝ) (v w : Box A t) :
    (x.level t a).r v w ↔
      (x.level s a).r ((split A le) v).1 ((split A le) w).1 ∧
        (a ≤ 0 → ((split A le) v).2 = ((split A le) w).2) := by
  rw [x.level_iff (m.trans le),x.level_iff m,split_fst,split_fst]
  simp only [split_snd_eq]
  constructor
  · rintro ⟨b,d⟩
    exact ⟨⟨b,fun h i hi => d h ⟨i.val,le i.property⟩ hi⟩,
      fun h i hi => d h i (fun z => hi (m z))⟩
  rintro ⟨⟨b,d⟩,q⟩
  refine ⟨b,fun h i hi => ?_⟩
  by_cases z : i.val ∈ s
  · exact d h ⟨i.val,z⟩ hi
  exact q h i z

theorem grow_eq (m : x.support ⊆ s) (le : s ⊆ t) :
    x.level t = pad (split A le) (x.level s) := by
  funext a
  apply Setoid.ext
  exact fun v w => (x.grow m le a v w).trans (pad_iff _ _ _ _ _).symm

#print axioms valid
#print axioms level_iff
#print axioms level_self
#print axioms grow
#print axioms grow_eq
end Name
#print axioms split
#print axioms split_fst
#print axioms split_snd_eq
#print axioms pad_iff
#print axioms pull_path
#print axioms pad_valid
end
end Graviterra.Scope
