import TetraStereo.Gaussian.Field
import TetraStereo.Gaussian.Coordinates

/-! A presentation on the specific coordinates of the experiment.
The tags designate ordered, equiprobable words; spare k i is the
i-th reserve word of length k+1, outside all the main and private blocks. -/
noncomputable section
open MeasureTheory Real
namespace Gaussian.Indicator.World
open Blocks Tail Fragment Asymptotic
variable {L : Type*} [Lattice L] [OrderBot L] (W : World L)

inductive Mark : Finset ℕ → ℕ → (ℝ → L) → Prop where
  | main (k n) : Mark {3*k,3*k+1} k ((W.main k).axis (report k n))
  | fst (k) : Mark {3*k} k ((W.main k).axis Prod.fst)
  | snd (k) : Mark {3*k+1} k ((W.main k).axis Prod.snd)
  | bit (k) : Mark {3*k+2} 0 ((W.privateBit k).axis Prod.fst)

/-- Coordinate swaps, weighted dilation, and the covariance law
on comparable pairs. The same order map fixes all untouched marks. -/
structure Restrictions where
  diffuse : NoAtoms W.G.std
  pos : ℕ → ℕ → ℝ → L
  neg : ℕ → ℕ → ℝ → L
  o4 : ∀ k (f : Read k) (s a : ℝ), 0 < s →
    (W.main k).cut (Setoid.ker f) s a = (W.main k).axis f (a * weight k / s)
  o4_bit : ∀ i (s a : ℝ), 0 < s → (W.privateBit i).cut (Setoid.ker Prod.fst) s a =
    (W.privateBit i).axis Prod.fst (a * weight 0 / s)
  o1 : ∀ {s k A}, W.Mark s k A → ∀ i, ∃ g : L ≃o L,
    (∀ X, W.d (g X) = W.d X) ∧ (∀ a, g (A a) = pos k i a) ∧
    ∀ {t l B}, Disjoint s t → W.Mark t l B → ∀ b, g (B b) = B b
  o2_reverse : ∀ k i, Gram W.d W.G.std (pos k i) (neg k i) 1 1 (-1)
  o2_old : ∀ {s k A}, W.Mark s k A → ∀ l i, ∃ H,
    Comparable W.d W.G.std A (pos l i) (neg l i) H (√(energy k)) (√(energy l))
  o2_spare : ∀ k i j, i ≠ j → ∃ H, Comparable W.d W.G.std
    (pos k i) (pos k j) (neg k j) H (√(energy k)) (√(energy k))

variable {W} (R : W.Restrictions)
include R
theorem mark_of_gen {s X} (h : W.Gen s X) :
    ∃ k A a, W.Mark s k A ∧ X = A a := by
  cases h with
  | main k n a => exact ⟨_,_,a,.main k n,rfl⟩
  | fst k s a p => exact ⟨_,_,_,.fst k,R.o4 k Prod.fst s a p⟩
  | snd k s a p => exact ⟨_,_,_,.snd k,R.o4 k Prod.snd s a p⟩
  | bit i s a p => exact ⟨_,_,_,.bit i,R.o4_bit i s a p⟩

theorem signed : W.SignedCoordinates := by
  letI : NoAtoms W.G.std := R.diffuse
  intro s t X dis hx
  obtain ⟨k,A,a,hA,rfl⟩ := mark_of_gen R hx
  refine ⟨⟨fun i => R.pos k i a, fun i => R.neg k i (-a), ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨g,d,p,f⟩ := R.o1 hA i
    refine ⟨g,d,p a,?_⟩
    intro u Y sub hy
    obtain ⟨l,B,b,hB,rfl⟩ := mark_of_gen R hy
    exact f (Disjoint.mono_right sub dis) hB b
  · intro i; exact reverse_cut (R.o2_reverse k i) a
  · intro i u Y _ hy
    obtain ⟨l,B,b,hB,rfl⟩ := mark_of_gen R hy
    obtain ⟨_,g⟩ := R.o2_old hB k i
    exact g.frame (sqrt_pos.mpr (energy_pos l)) (sqrt_pos.mpr (energy_pos k)) b a
  · intro i j h
    obtain ⟨_,g⟩ := R.o2_spare k i j h
    exact g.frame (sqrt_pos.mpr (energy_pos k)) (sqrt_pos.mpr (energy_pos k)) a a

theorem one_cut : W.Fresh := fresh_of_signed (signed R)

#print axioms mark_of_gen
#print axioms signed
#print axioms one_cut
open Filter Topology
theorem infinite_lists_of_axioms :
    ∃ F G : ℕ → ℝ → L,
      (∀ i, Antitone (F i) ∧ Antitone (G i)) ∧
      (∀ i a, W.d (F i a) = upper a ∧ W.d (G i a) = upper a) ∧
      (∀ i j a b, W.d (F i a ⊓ F j b) = profile i j a b ∧
        W.d (G i a ⊓ G j b) = profile i j a b ∧ W.d (F i a ⊓ G j b) = upper a * upper b) ∧
      ∀ α : ℝ, 1 < α → α < √2 →
        Tendsto (fun n => W.d (span F n (level α n))) atTop (𝓝 0) ∧
        Tendsto (fun n => W.d (span G n (level α n))) atTop (𝓝 1) := by
  exact W.infinite_lists (one_cut R)

#print axioms infinite_lists_of_axioms
end Gaussian.Indicator.World
