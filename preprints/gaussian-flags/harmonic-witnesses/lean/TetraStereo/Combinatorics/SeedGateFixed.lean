import TetraStereo.Combinatorics.SeedAccumulation
import TetraStereo.Combinatorics.SeedRowCode

/-! Regroup the three rows into independent triples and apply the
original three-bit symmetry in each slot. The bits within the moved
triple can overlap. They are moved by one permutation of that block. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection AlphabetPlacement Harmonic
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W] {T : Table U W}

def tripleRow (n : ℕ) (s : Bool) : Code := ∑ j : Fin 3, rowCode n (mark j.val s 0)

private abbrev bits : Finset ℕ := {0,1,2}

private lemma atBit (j : Fin 3) (s : Bool) : Supported bits (mark j.val s 0) := by
  apply mark_supported
  simp only [bits,Finset.mem_insert,Finset.mem_singleton]
  omega

private lemma liftSends {u : Finset ℕ} (p : Equiv.Perm (Cube u)) : Sends p (lift u p) where
  visible x := restrict_splice _ _
  rest x y := by
    have h := (lift_within p).1.outside
    constructor <;> intro a i hi
    · rw [h _ _ hi,h _ _ hi]; exact a i hi
    · simpa only [h _ _ hi] using a i hi

private def piece (e : ℕ ↪ ℕ) (s : Bool) : Code :=
  ∑ j : Fin 3, point (embed e (mark j.val s 0))

private def movedPiece (e : ℕ ↪ ℕ) (s : Bool) : Code :=
  ∑ j : Fin 3, point (embed e (rename gate (mark j.val s 0)))

private theorem pieceOn (e : ℕ ↪ ℕ) (s : Bool) : On (bits.map e) (piece e s) := by
  let S := fun j : Fin 3 => ({j.val} : Finset ℕ).map e
  apply On.mono (s := Finset.univ.biUnion S)
  · intro i hi
    obtain ⟨j,_,a⟩ := Finset.mem_biUnion.mp hi
    have z : j.val ∈ bits := by
      simp only [bits,Finset.mem_insert,Finset.mem_singleton]
      omega
    exact Finset.map_subset_map.mpr (Finset.singleton_subset_iff.mpr z) a
  apply onSum
  · intro i j ne
    exact (Finset.disjoint_map e).mpr (Finset.disjoint_singleton_left.mpr
      (fun eq => ne (Fin.ext (Finset.mem_singleton.mp eq))))
  exact fun j => .basic (embed_supported _ (mark_supported (Finset.mem_singleton_self _) _ _))

private theorem movedOn (e : ℕ ↪ ℕ) (s : Bool) : On (bits.map e) (movedPiece e s) := by
  obtain ⟨u,hu⟩ := exists_lift (g := gate) gate_within
  let w := (plant e bits).symm.trans (u.trans (plant e bits))
  have h : movedPiece e s = actCode (lift (bits.map e) w) (piece e s) := by
    simp only [piece,movedPiece,map_sum,movePoint]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hu]
    exact congrArg point (bridge (liftSends u) (liftSends w) (atBit j s)).symm
  rw [h]
  exact .relabel (lift_within w) (pieceOn e s)

private theorem pieceFixed (B : Base T) (e : ℕ ↪ ℕ) (s : Bool) :
    B.F (movedPiece e s) = B.F (piece e s) := by
  obtain ⟨k,hk⟩ := plant_exists e bits
  have left : movedPiece e s = actCode k (actCode gate (triple s)) := by
    simp only [triple,movedPiece,map_sum,movePoint]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg point (embed_eq (rename_supported (g := gate) gate_within (atBit j s)) hk)
  have right : piece e s = actCode k (triple s) := by
    simp only [piece,triple,map_sum,movePoint]
    exact Finset.sum_congr rfl fun j _ => congrArg point (embed_eq (atBit j s) hk)
  rw [left,right]
  funext p
  rw [← B.act k,← B.act k,B.gate]

private theorem scaledFixed (B : Base T) (e : ℕ ↪ ℕ) (s : Bool) {c : ℝ} (hc : 0 ≤ c) :
    B.F (c • movedPiece e s) = B.F (c • piece e s) := by
  rcases hc.eq_or_lt with rfl|pos
  · rw [zero_smul,zero_smul]
  funext p
  rw [B.hom (movedOn e s) pos,B.hom (pieceOn e s) pos,pieceFixed]

theorem Base.gateFixed (B : Base T) (n : ℕ) (s : Bool) (p : ℝ) :
    (B.move (Graviterra.Seed.diagonal (n+1) SignedOrbit.gate)).f (B.F (tripleRow n s) p) =
      B.F (tripleRow n s) p := by
  let S := fun i : Fin (n+1) => bits.map (slot i.val)
  have d : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ ne => slotsApart (fun eq => ne (Fin.ext eq)) _ _
  have e : tripleRow n s = ∑ i : Fin (n+1), weight n i • piece (slot i.val) s := by
    simp only [tripleRow,rowCode,piece,Finset.smul_sum]
    rw [Finset.sum_comm]
  have u : actCode (Graviterra.Seed.diagonal (n+1) SignedOrbit.gate) (tripleRow n s) =
      ∑ i : Fin (n+1), weight n i • movedPiece (slot i.val) s := by
    simp only [tripleRow,map_sum,rowAction]
    simp only [rowCode,movedPiece,Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [B.act,u,e]
  exact congrFun (B.sumCongr S d _ _
    (fun i => .scale (HarmonicCopy.weight_nonneg _ _) (movedOn _ _))
    (fun i => .scale (HarmonicCopy.weight_nonneg _ _) (pieceOn _ _))
    (fun i => scaledFixed B _ _ (HarmonicCopy.weight_nonneg _ _))) p

#print axioms Base.gateFixed
end
end Graviterra.Seed
