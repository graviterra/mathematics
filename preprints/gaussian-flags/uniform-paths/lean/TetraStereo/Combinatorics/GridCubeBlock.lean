import TetraStereo.Combinatorics.GridStandard

/-! Instantiate the finite cube action in the very same table as
the metric, including both stabilizers and the calibrated triple. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection Replication
  CubePaths BorrowedBit
noncomputable section
variable {S : Rules} {ι : Type} [Fintype ι] (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S

def calibrated : TwoMedians.Readings where
  overlap _ := 1/2
  θ _ := 0
  distance _ := 0
  angle _ := by simp
  metric _ := by simp

theorem calibrated_half (s : Bool) : calibrated.overlap s = 1/2 := rfl

open scoped Classical in
def permutation (f : Bits ι → Bits ι) : Equiv.Perm (Bits ι) :=
  if b : Function.Bijective f then Equiv.ofBijective f b else 1

lemma permutation_apply {f : Bits ι → Bits ι} (b : Function.Bijective f) (x : Bits ι) :
    permutation f x = f x := by rw [permutation,dif_pos b]; rfl

def onCube (f : Bits ι → Bits ι) := relabel h (lifted u (permutation f))

lemma onCube_mul {f g : Bits ι → Bits ι} (a : Function.Bijective f) (b : Function.Bijective g)
    (A : Flag (termRank S)) : onCube h u (f ∘ g) A = onCube h u f (onCube h u g A) := by
  have e : permutation (f ∘ g) = permutation f * permutation g := by
    apply Equiv.ext
    intro x
    rw [permutation_apply (a.comp b),Equiv.Perm.mul_apply,permutation_apply a,permutation_apply b]
    rfl
  unfold onCube
  rw [e,lifted_mul,relabel_mul]

variable [DecidableEq ι]

def cubeBlock : CubeChart.Block ι (cone (G)) calibrated where
  toFlat := standardFlat h u
  move := onCube h u
  rigid _ _ := rigid (R := S) ⟨_,h.action _⟩
  comp _ _ a b := onCube_mul h u a b
  positive f b i e := by
    rw [flat_single]
    apply relabel_bit
    apply lifted_positive
    intro x y
    rw [permutation_apply b,permutation_apply b,e]
  negative f b i e := by
    rw [flat_single]
    apply relabel_bit
    apply lifted_negative
    intro x
    rw [permutation_apply b,permutation_apply b,e x]
  triple := by
    intro a b t ab at' bt s
    have k := (TwoMedians.involution [a,b] (t := t) (by simp [Ne.symm at',Ne.symm bt])).bijective
    unfold onCube
    rw [flat_gate h u ab at' bt _ (permutation_apply k) s]
    exact ((cone (G)).refl _).trans (by simp [calibrated])

#print axioms onCube_mul
#print axioms cubeBlock
end
end Graviterra.GridMetric
