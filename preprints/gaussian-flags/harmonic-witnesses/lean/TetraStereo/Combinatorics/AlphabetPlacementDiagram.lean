import TetraStereo.Combinatorics.AlphabetPlacementMetric
import TetraStereo.Combinatorics.AlphabetPlacementVariation
import TetraStereo.Combinatorics.AlphabetPlacementCoherence

/-!
# From actual word permutations to distance estimates

The same diagram supplies all signed paths, including arbitrary choices
of their visible levels. Its constants do not depend on the code length.
-/
namespace Graviterra.AlphabetPlacement.Diagram
open Alphabet Fintype SignedOrbit SignedSelection GridMetric Replication Real
noncomputable section
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q) {n : ℕ}
  {f : ∀ j : Index q, D.source n j.1 ≃ D.target n j}
  (P : Layout q (D.source n) (D.target n) f)

abbrev fromFormat (j : Index q) := D.format j.1 none
abbrev toFormat (j : Index q) := D.format j.1 (some j.2)

def transported (j : Index q) : Cube (P.src j.1) ≃ D.target n j :=
  (P.left j.1).trans (f j)

theorem transportedOnWorld (j : Index q) (x : World) :
    D.transported P j (restrict (P.src j.1) x) =
      P.right j (restrict (P.dst j) ((P.g j).val x)) := (P.apply_word j x).symm

def cost (j : Index q) :=
  (D.fromFormat j).variationCost (D.toFormat j) (D.bound j.1) (q j.1 * D.bound j.1)

variable {X : Type}

def original (j : Index q) (v : ℝ → (D.toFormat j).space → X) (first t : ℝ)
    (a : Cube (P.src j.1)) :=
  (D.fromFormat j).coded n (D.width n j.1) (fun u => v u ∘ D.move j.1 j.2) first t (P.left j.1 a)

def moved (j : Index q) (v : ℝ → (D.toFormat j).space → X) (first t : ℝ)
    (a : Cube (P.src j.1)) :=
  (D.toFormat j).coded n (D.width n j.1) v first t (D.transported P j a)

theorem paths (j : Index q) {v : ℝ → (D.toFormat j).space → X} {first : ℝ}
    (h : LossPath v first) (hn : 0 < n) :
    LossPath (fun t => D.original P j v first (t*√(n:ℝ))) (min first 0 / √(n:ℝ)) ∧
    LossPath (fun t => D.moved P j v first (t*√(n:ℝ))) (min first 0 / √(n:ℝ)) :=
  ⟨((D.fromFormat j).scaledPath n (D.width n j.1) (h.pull (D.move j.1 j.2)) hn).pull
    (P.left j.1),((D.toFormat j).scaledPath n (D.width n j.1) h hn).pull (D.transported P j)⟩

/-- Quantification over all observations is inside the assertion about
one fixed system of copy maps. -/
def uniformError : Prop :=
  ∀ (j : Index q) (X : Type) (v : ℝ → (D.toFormat j).space → X) (first : ℝ),
    LossPath v first → ∀ t, variation (D.original P j v first t) (D.moved P j v first t)
      ≤ D.cost j * √(n:ℝ)

theorem placeAll (hn : 1 ≤ n) (hd : 0 < d) (hq : ∀ i, 0 < q i) :
    ∃ f : ∀ j : Index q, D.source n j.1 ≃ D.target n j,
    ∃ P : Layout q (D.source n) (D.target n) f, D.uniformError P := by
  obtain ⟨u,H,G,b,matchWord⟩ := D.place n hd hq
  refine ⟨u,H,?_⟩
  intro j Y v t0 hv t
  let a := H.left j.1
  let S := (G j.1).map a.symm.toEmbedding
  have loss : (card (Cube (H.src j.1)) - S.card) * 2 ^ slack n ≤
      q j.1 * D.bound j.1 * card (Cube (H.src j.1)) := by
    rw [card_congr a,show S.card = (G j.1).card from Finset.card_map _]
    exact b j.1
  refine Format.compare _ _ hn a (D.transported H j) (D.move j.1 j.2) hv t S ?_ loss
    (D.bounded j.1 none) (D.bounded j.1 (some j.2)) (D.overhead n j.1 none)
    (D.overhead n j.1 (some j.2))
  intro x hx
  have gx : a x ∈ G j.1 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    simpa using hy
  let z := splice (H.src j.1) x (fun _ => false)
  have rz : restrict (H.src j.1) z = x := restrict_splice _ _
  have k := matchWord j z (by rw [rz]; exact gx)
  rw [← D.transportedOnWorld H,rz] at k
  exact k

variable {L : Type} [CompleteLattice L] {R : Rank L} (G : Geometry R)

/-- The only hypothesis comparing the two paths' flag values is the
positive partition estimate. No dilation, contraction or additional
code matching hypotheses are required. -/
theorem flagError (hn : 0 < n) (u : D.uniformError P)
    (j : Index q) {v : ℝ → (D.toFormat j).space → X} {first : ℝ} (h : LossPath v first)
    (base : GridMetric.Flag R) (a b : ℝ → GridMetric.Flag R)
    (w : ℝ → ℝ) (hw : ∀ i, 0 ≤ w i) (times : List ℝ)
    (edge : ∀ t, GridMetric.sq G (a t) (b t) ≤
      2 * variation (D.original P j v first t) (D.moved P j v first t)) :
    GridMetric.sq G (assemble (plus G) base (scaled (scale G) w n a) times)
      (assemble (plus G) base (scaled (scale G) w n b) times) ≤
      2 * D.cost j * (times.map w).sum ^ 2 / √(n:ℝ) := by
  have hv : 0 ≤ D.cost j := nonneg_of_mul_nonneg_left
    (le_trans (cost_nonneg G (a 0) (b 0)) ((edge 0).trans
      (show 2 * variation _ _ ≤ 2 * (D.cost j * √(n:ℝ)) from
        mul_le_mul_of_nonneg_left (u j X v first h 0) (by norm_num))) |>
      fun e => nonneg_of_mul_nonneg_right e (by norm_num)) (by positivity)
  exact assembled G hn hv base a b w hw times _ _ edge (u j X v first h)

#print axioms transportedOnWorld
#print axioms paths
#print axioms placeAll
#print axioms flagError
end
end Graviterra.AlphabetPlacement.Diagram
