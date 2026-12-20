import TetraStereo.Combinatorics.SeedPacked
import TetraStereo.Combinatorics.SeedAccumulation

/-! Construct the common comparison geometry for a whole placement.
The moved originals and all copied totals occupy the same fixed table. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection Harmonic MeasureTheory
noncomputable section

variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W] {T : Table U W}
    (B : Base T) (P : Placement) (l : Label) (n : ℕ)

theorem copyRows (h : owns P l) (j : Fin (width P l)) :
    On (inRows (n+1) (target P l j)) (rowCode n (translated P l j)) :=
  rowOn (translatedOn P l h j) n

theorem copyRegions : Pairwise fun i j => Disjoint (inRows (n+1) (target P l i))
    (inRows (n+1) (target P l j)) :=
  fun _ _ ne => inRows_disjoint _ _ (copyDis P l ne)

theorem Base.totalCopies (h : owns P l) :
    Total T (B.entry n) (List.ofFn (P.axis l)) (B.F (sumCopies P l n)) := by
  apply B.total _ _ _ _ (copyRegions P l n) (copyRows P l n h)
  intro j p
  exact B.atLevel n (translated P l j) p

def Base.paddedPair (h : owns P l) {g : Perm} (hg : Wired P n g) :
    Paired T (B.μ l.sign) n (width P l) (B.F (actCode g (rowCode n l)))
      (fun p => B.F (sumCopies P l n) (Real.sqrt (width P l) * p)) := by
  let q := width P l
  let a := fun j : Fin (q*(n+1)) => HarmonicCopy.padded (n+1) j.val
  let b := fun j : Fin (q*(n+1)) => HarmonicCopy.copy (n+1) q j.val
  let f := fun j : Fin (q*(n+1)) => point (packed P l j.val)
  let S := fun j : Fin (q*(n+1)) => region P l j.val
  have d : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ ne => regionDis P l (fun e => ne (Fin.ext e))
  have pos (j) : 0 ≤ a j := by
    unfold a HarmonicCopy.padded
    split
    · exact HarmonicCopy.weight_nonneg _ _
    · exact le_rfl
  have pos' (j) : 0 ≤ b j := HarmonicCopy.copy_nonneg _ _ _
  have ok (j) : On (S j) (f j) := .basic (packedOn P l h _)
  have each (j) :
      B.law (a j • f j) (b j • f j) = atom (B.μ l.sign) (a j) (b j) := by
    rw [B.diagonal (ok j) (pos j) (pos' j)]
    unfold f
    rw [B.single]
    rfl
  have pair := B.slots S d (fun j => a j • f j) (fun j => b j • f j)
    (fun j => .scale (pos j) (ok j)) (fun j => .scale (pos' j) (ok j)) each
  have hq : 0 < width P l := P.positive _
  have eq : B.F ((Real.sqrt (width P l))⁻¹ • sumCopies P l n) =
      fun p => B.F (sumCopies P l n) (Real.sqrt (width P l) * p) := by
    funext p
    unfold sumCopies
    rw [B.hom (c := (Real.sqrt (width P l))⁻¹) (onSum (copyRegions P l n) (copyRows P l n h) Finset.univ)
      (by positivity),div_inv_eq_mul,mul_comm]
  unfold a b f q at pair
  rw [firstWeights P l n hg h,packedWeights,eq] at pair
  exact pair

def Base.align : Alignment T B.μ B.entry P where
  motion i := B.move (wire P (i+1)).choose
  chart k h i := {
    source := B.F (actCode (wire P (i+1)).choose (rowCode i k))
    total := B.F (sumCopies P k i)
    starts := (B.act _ _ _).symm
    sum := B.totalCopies P k i h
    pair := B.paddedPair P k i h (wire P (i+1)).choose_spec
  }

#print axioms Base.totalCopies
#print axioms Base.paddedPair
#print axioms Base.align
end
end Graviterra.Seed
