import TetraStereo.Combinatorics.LossGridSample
import TetraStereo.Combinatorics.LossGridDecode
import TetraStereo.Combinatorics.TreeExtendReading

/-! # Intrinsic readings for a path on the original finite alphabet

Threshold equivalence on the retained words uses the original path.
It is independent of the number of factors, redundant splits and the
labellings used inside each context. The same reference cube works
for every path and every permutation of the alphabet.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype
open scoped Classical
noncomputable section
open Radix FrameRoute Filter Topology
variable {A : Type} [Fintype A] {P : ℝ → Setoid A}
namespace Code
variable {Q : ℝ → Setoid A} (B : Code P) (C : Code Q) (c : Clock)
variable [Nonempty A]
variable {S : SignedSelection.Rules} (h : SignedSelection.Output S)
  (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

def views : Bool → View c A
  | false => B.view c
  | true => C.view c

def valid (k : ℕ) := (View.common (B.views C c) k).image (c.send A k)

theorem density : Tendsto (fun k => ((B.valid C c k).card : ℝ) / card (c.Bits A k)) atTop
    (𝓝 1) := by
  have s (k) : (B.valid C c k).card = (View.common (B.views C c) k).card :=
    Finset.card_image_of_injOn (fun _ ha _ hb => c.sends A k
      (View.saved _ ha) (View.saved _ hb))
  simp_rw [s]
  have t := View.fraction (B.views C c) false
  simp_rw [View.size] at t
  simp_rw [Clock.bits_card]
  exact t

omit [Nonempty A] in
theorem match_word {k : ℕ} {x : c.Words A k} (b : x ∈ c.saved A k) (f : Equiv.Perm A) :
    (c.code A k).act f (c.send A k x) = c.send A k (f ∘ x) := by
  have r : f ∘ x ∈ c.saved A k := (c.code A k).stable f _ b
  rw [c.send_eq _ _ b,c.send_eq _ _ r]
  exact c.equivariant A k f ⟨x,b⟩

theorem transport (f : Equiv.Perm A) (same : ∀ a x y, (P a).r x y ↔ (Q a).r (f x) (f y))
    (g : ∀ k, Equiv.Perm (c.Bits A k)) :
    readout ((B.package c u).sample h (fun k => ((c.code A k).act f).trans (g k))) =
    readout ((C.package c u).sample h g) := by
  refine TreeExtend.dense_equal h (B.package c u) (C.package c u) rfl rfl
    (B.valid C c) (B.density C c) (fun k => (c.code A k).act f) g ?_
  intro k t x hx y hy
  obtain ⟨v,a,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,b,rfl⟩ := Finset.mem_image.mp hy
  have l := View.saved _ a
  have r := View.saved _ b
  change (B.lift c k t).r _ _ ↔ (C.lift c k t).r _ _
  rw [match_word c l,match_word c r]
  rw [B.decode c k t (x := v) (y := w) (View.mem _ a false 1) (View.mem _ b false 1) l r,
    C.decode c k t (View.mem _ a true f) (View.mem _ b true f)
      (View.saved _ (View.stable _ a f)) (View.saved _ (View.stable _ b f))]
  exact forall_congr' fun i => same _ _ _

theorem intrinsic (D : Code P) : B.value c h u = D.value c h u := by
  have z := B.transport D c h u 1 (fun _ _ _ => Iff.rfl) (fun _ => 1)
  simp only [map_one] at z
  exact z

#print axioms density
#print axioms transport
#print axioms intrinsic
end Code
end
end Graviterra.LossGrid
