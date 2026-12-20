import TetraStereo.Combinatorics.AlphabetPlacementChain

/-!
# One finite event set for all placed paths

The last separation of each pair exists, with the endpoint included.
Every separation of two codewords is witnessed by an original letter,
the active hidden detail or the spectator bits. Consequently the
calendar is independent of block length and of the placements.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet Real SignedSelection SignedOrbit
noncomputable section
variable {A B X : Type} {v : ℝ → A → X} {first : ℝ} {S : Finset ℝ}

def boundary (v : ℝ → A → X) (x y : A) := sSup {t | v t x ≠ v t y}

theorem LossPath.last (h : LossPath v first) {x y : A} (ne : x ≠ y) (t : ℝ) :
    v t x ≠ v t y ↔ t ≤ boundary v x y := by
  let D := {u | v u x ≠ v u y}
  have n : D.Nonempty := ⟨first,fun e => ne (h.early e)⟩
  obtain ⟨b,hb⟩ := h.late
  have upper : BddAbove D :=
    ⟨b,fun u hu => le_of_not_ge fun z => hu (h.grows z _ _ (hb _ _))⟩
  refine ⟨fun ht => le_csSup upper ht,?_⟩
  intro le e
  obtain ⟨u,hu,k⟩ := h.left _ _ _ e
  obtain ⟨w,hw,g⟩ := exists_lt_of_lt_csSup n (hu.trans_le le)
  exact hw (h.grows g.le x y k)

def Covers (S : Finset ℝ) (v : ℝ → A → X) :=
  ∀ t x y, v t x ≠ v t y → ∃ r ∈ S, t ≤ r ∧ v r x ≠ v r y

def events [Fintype A] (v : ℝ → A → X) (first : ℝ) : Finset ℝ :=
  insert 0 (insert (min first 0) (Finset.univ.image (fun p : A × A => boundary v p.1 p.2)))

theorem LossPath.covers [Fintype A] (h : LossPath v first) : Covers (events v first) v := by
  intro t x y e
  have ne : x ≠ y := fun eq => e (congrArg _ eq)
  refine ⟨boundary v x y,Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩)),
    (h.last ne t).mp e,(h.last ne _).mpr le_rfl⟩

theorem Covers.pull (h : Covers S v) (f : B ≃ A) : Covers S (fun t => v t ∘ f) :=
  fun t x y => h t (f x) (f y)

theorem Covers.last (h : Covers S v) (p : LossPath v first) {x y : A} (ne : x ≠ y) :
    boundary v x y ∈ S := by
  obtain ⟨r,hr,a,b⟩ := h _ x y ((p.last ne _).mpr le_rfl)
  exact (le_antisymm a ((p.last ne _).mp b)).symm ▸ hr

theorem Format.covers (C : Format) {v : ℝ → C.space → X}
    (h : Covers S v) (e : min first 0 ∈ S) (z : 0 ∈ S) (n w : ℕ) :
    Covers S (C.coded n w v first) := by
  intro t x y ht
  by_contra bad
  have eq (r : ℝ) (hr : r ∈ S) (tr : t ≤ r) :
      C.coded n w v first r x = C.coded n w v first r y :=
    by_contra fun ne => bad ⟨r,hr,tr,ne⟩
  simp only [coded,detail_eq] at eq
  apply ht
  rw [coded,coded,detail_eq]
  refine ⟨?_,fun a => (eq _ e a).2.1 le_rfl,fun a => (eq _ z a).2.2 le_rfl⟩
  funext i
  let u := fun j => (block C.pos n).read x.1 j i
  let w' := fun j => (block C.pos n).read y.1 j i
  change v t u = v t w'
  by_contra ne
  obtain ⟨r,hr,g,k⟩ := h t u w' ne
  exact k (congrFun (eq r hr g).1 i)

namespace Diagram
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q) {n : ℕ}
  {f : ∀ j : Index q, D.source n j.1 ≃ D.target n j}
  (P : Layout q (D.source n) (D.target n) f)

theorem commonEvents (j : Index q) {v : ℝ → (D.toFormat j).space → X} {first : ℝ}
    (h : LossPath v first) :
    Covers (events v first) (D.original P j v first) ∧
    Covers (events v first) (D.moved P j v first) := by
  have e : min first 0 ∈ events v first := by simp [events]
  have z : 0 ∈ events v first := by simp [events]
  exact ⟨((D.fromFormat j).covers (h.covers.pull (D.move j.1 j.2)) e z n
    (D.width n j.1)).pull (P.left j.1), ((D.toFormat j).covers h.covers e z n
      (D.width n j.1)).pull (D.transported P j)⟩

end Diagram
#print axioms LossPath.last
#print axioms LossPath.covers
#print axioms Covers.last
#print axioms Format.covers
#print axioms Diagram.commonEvents
end
end Graviterra.AlphabetPlacement
