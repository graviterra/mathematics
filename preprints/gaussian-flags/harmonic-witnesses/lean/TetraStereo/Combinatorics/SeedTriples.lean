import TetraStereo.Combinatorics.SeedGateFixed
import TetraStereo.Combinatorics.SeedStages

/-! The two required median witnesses use the diagonal three-bit sums.
The finite row mass is computed exactly even before the Gaussian limit. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection Harmonic MeasureTheory
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W] {T : Table U W}
    (B : Base T) (n : ℕ) (s : Bool)

theorem Base.rowMass (l : Label) :
    (B.law (rowCode n l) (rowCode n l)).map Prod.fst = rowLaw (B.μ l.sign) n := by
  obtain ⟨t,ht⟩ := supported_exists l
  let S := fun k : Fin (n+1) => t.map (slot k.val)
  let f := fun k : Fin (n+1) => weight n k • point (embed (slot k.val) l)
  have d : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ ne => slotsApart (fun e => ne (Fin.ext e)) _ _
  have u (k) : On (S k) (f k) := .scale (HarmonicCopy.weight_nonneg _ _)
    (.basic (embed_supported _ ht))
  have eq (k) : B.law (f k) (f k) = atom (B.μ l.sign) (weight n k) (weight n k) := by
    unfold f
    have pos : 0 ≤ weight n k := HarmonicCopy.weight_nonneg _ _
    rw [B.diagonal (On.basic (embed_supported (slot k.val) ht)) pos pos,B.single]
    rfl
  let V := B.slots S d f f u u eq
  have e : B.law (rowCode n l) (rowCode n l) = joint (B.μ l.sign) (weight n) (weight n) :=
    weights _ _ V.law V.empty V.next
  rw [e,leftLaw]
  rfl

def bitBlock (j : Fin 3) := inRows (n+1) {j.val}

theorem bitApart : Pairwise fun i j => Disjoint (bitBlock n i) (bitBlock n j) :=
  fun _ _ ne => inRows_disjoint _ _ (Finset.disjoint_singleton_left.mpr
    (fun e => ne (Fin.ext (Finset.mem_singleton.mp e))))

theorem bitOn (j : Fin 3) : On (bitBlock n j) (rowCode n (mark j.val s 0)) :=
  rowOn (mark_supported (Finset.mem_singleton_self j.val) _ _) n

def Base.threeLaws :
    Slots T (rowLaw (B.μ s) n) (equal 3) (equal 3)
      (fun p => B.F (tripleRow n s) (Real.sqrt 3 * p))
      (fun p => B.F (tripleRow n s) (Real.sqrt 3 * p)) := by
  let a := fun j : Fin 3 => rowCode n (mark j.val s 0)
  let f := fun j : Fin 3 => equal 3 j • a j
  have ge (j : Fin 3) : 0 ≤ equal 3 j := by unfold equal; positivity
  have u (j) : On (bitBlock n j) (f j) := .scale (ge j) (bitOn n s j)
  have e (j) : B.law (f j) (f j) = atom (rowLaw (B.μ s) n) (equal 3 j) (equal 3 j) := by
    unfold f a
    rw [B.diagonal (bitOn n s j) (ge j) (ge j),B.rowMass]
    rfl
  have w := B.slots (bitBlock n) (bitApart n) f f u u e
  have b : B.F (∑ j, f j) = (fun p => B.F (tripleRow n s) (Real.sqrt 3 * p)) := by
    funext p
    simp only [f,a,equal,Nat.cast_ofNat,← Finset.smul_sum,tripleRow]
    rw [B.hom (c := (Real.sqrt 3)⁻¹) (onSum (bitApart n) (bitOn n s) Finset.univ)
      (by positivity),div_inv_eq_mul,mul_comm]
  rw [b] at w
  exact w

def Base.triples : B.stage.Triple n s where
  Z := B.F (tripleRow n s)
  axes := B.threeLaws n s
  fixed := B.gateFixed n s 0
  sum := by
    apply B.total _ _ _ _ (bitApart n) (bitOn n s)
    intro j p
    unfold three cut
    rw [rename_one,Equiv.Perm.one_apply]
    exact B.atLevel n (mark j.val s 0) p

#print axioms Base.rowMass
#print axioms Base.threeLaws
#print axioms Base.triples
end
end Graviterra.Seed
