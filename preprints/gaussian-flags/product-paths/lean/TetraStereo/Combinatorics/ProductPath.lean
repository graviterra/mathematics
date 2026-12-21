import TetraStereo.Combinatorics.CubeAdaptPaths

/-! # Finite products of equal-cell paths

Each cell is the product of its coordinate cells. The finite index set
allows a common left neighborhood, including at simultaneous losses.
-/
namespace Graviterra.LossGrid
open CubeAdapt
variable {ι : Type} {A : ι → Type} (P : ∀ i, ℝ → Setoid (A i))

def productPath (t : ℝ) : Setoid (∀ i, A i) where
  r x y := ∀ i, (P i t).r (x i) (y i)
  iseqv := ⟨fun x i => (P i t).refl (x i),fun e i => (P i t).symm (e i),
    fun e f i => (P i t).trans (e i) (f i)⟩

def productCell (t : ℝ) (x : ∀ i, A i) :
    {z // (productPath P t).r z x} ≃ (∀ i, {y // (P i t).r y (x i)}) :=
  Equiv.subtypePiEquivPi (p := fun i y => (P i t).r y (x i))

variable {P}

theorem product_path [Finite ι] [∀ i, Finite (A i)] (p : ∀ i, Path (P i)) :
    Path (productPath P) := by
  constructor
  · intro a b h x y e i
    exact (p i).chain h (e i)
  · intro t x y
    let q := Equiv.piCongrRight fun i => CubeAdapt.relabel ((p i).uniform t (x i) (y i))
    exact Nat.card_congr (((productCell P t x).trans q).trans (productCell P t y).symm)
  · choose a ha using fun i => (p i).early
    obtain ⟨b,hb⟩ := (Set.finite_range a).bddBelow
    exact ⟨b,fun x y e => funext fun i =>
      ha i _ _ ((p i).chain (hb (Set.mem_range_self i)) (e i))⟩
  · choose a ha using fun i => (p i).late
    obtain ⟨b,hb⟩ := (Set.finite_range a).bddAbove
    exact ⟨b,fun x y i => (p i).chain (hb (Set.mem_range_self i)) (ha i (x i) (y i))⟩
  intro a x y e
  choose b lt r using fun i => (p i).left a (x i) (y i) (e i)
  cases isEmpty_or_nonempty ι with
  | inl empty =>
    obtain ⟨c,hc⟩ := exists_lt a
    exact ⟨c,hc,fun i => (empty.false i).elim⟩
  | inr pop =>
    obtain ⟨j,_,maximal⟩ := Set.exists_max_image Set.univ b (Set.toFinite _) Set.univ_nonempty
    exact ⟨b j,lt j,fun i => (p i).chain (maximal i (Set.mem_univ _)) (r i)⟩

#print axioms productCell
#print axioms product_path
end Graviterra.LossGrid
