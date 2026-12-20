import TetraStereo.Combinatorics.GridMetricRecover

/-! # Interchanging independent rows and columns

The lower bound for cross products and Pythagoras on both partitions
force equality of the two metric sums. No associativity of general
flag addition is required.
-/
namespace Graviterra.GridMetric
open MeasureTheory Set Replication RankForcing RankForcing.Table SignedOrbit SignedSelection
  ProbabilityTheory
open scoped NNReal
noncomputable section

section
variable {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R) (A B X Y : Flag R)

theorem cross_symm : cross G A B = cross G B A := by
  linarith only [sq_expansion G A B,sq_expansion G B A,sq_symm G A B]

theorem cross_self : cross G A A = sq G A (origin G) := by
  linarith only [sq_expansion G A A,sq_same G A]

theorem cross4 (A B C D : Flag R) :
    cross G A C + cross G A D + cross G B C + cross G B D ≤
      cross G (plus G A B) (plus G C D) := by
  rw [cross_symm G (plus G A B)]
  linarith only [cross_add G A C D,cross_add G B C D,cross_add G (plus G C D) A B,
    cross_symm G (plus G C D) A,cross_symm G (plus G C D) B]

theorem interchange (ab : cross G A B = 0) (xy : cross G X Y = 0)
    (ax : cross G A X = 0) (by' : cross G B Y = 0)
    (ay : cross G A Y = 0) (bx : cross G B X = 0)
    (row : cross G (plus G A B) (plus G X Y) = 0)
    (col : cross G (plus G A X) (plus G B Y) = 0) :
    plus G (plus G A B) (plus G X Y) = plus G (plus G A X) (plus G B Y) := by
  apply (sq_sep G _ _).mp
  apply le_antisymm _ (cost_nonneg G _ _)
  rw [sq_expansion,plus_energy,plus_energy,plus_energy,plus_energy,plus_energy,plus_energy]
  linarith only [ab,xy,ax,by',ay,bx,row,col,cross_symm G B A,cross_symm G X A,
    cross_symm G X B,cross_symm G Y A,cross_symm G Y B,cross_symm G Y X,
    cross4 G (plus G A B) (plus G X Y) (plus G A X) (plus G B Y),
    cross4 G A B A X,cross4 G A B B Y,cross4 G X Y A X,cross4 G X Y B Y,
    cross_self G A,cross_self G B,cross_self G X,cross_self G Y]
end

variable {S : Rules} (h : Output S) {b c d e : Finset ℕ} {A B X Y : Flag (termRank S)}

include h in
theorem orthogonal (dis : Disjoint b c) (u : Based b A) (v : Based c B)
    {a k : ℝ≥0} (m : Normal A a) (n : Normal B k) : cross (realized S) A B = 0 := by
  rw [cross,disjointLaw h dis u v m n]
  change (∫ z, id z.1*id z.2 ∂(gaussianReal 0 a).prod (gaussianReal 0 k)) = 0
  rw [integral_prod_mul]
  simp only [id_eq, integral_id_gaussianReal, zero_mul]

include h in
theorem orthogonalSwap (row : Disjoint b c) (col : Disjoint d e)
    (ab : Based b A) (bb : Based b B) (xc : Based c X) (yc : Based c Y)
    (ad : Based d A) (xd : Based d X) (be : Based e B) (ye : Based e Y)
    {a f g k : ℝ≥0} (na : Normal A a) (nb : Normal B f) (nx : Normal X g) (ny : Normal Y k) :
    plus (realized S) (plus (realized S) A B) (plus (realized S) X Y) =
      plus (realized S) (plus (realized S) A X) (plus (realized S) B Y) :=
  interchange _ _ _ _ _ (orthogonal h col ad be na nb) (orthogonal h col xd ye nx ny)
    (orthogonal h row ab xc na nx) (orthogonal h row bb yc nb ny)
    (orthogonal h row ab yc na ny) (orthogonal h row bb xc nb nx)
    (orthogonal h row (ab.plus bb) (xc.plus yc) (normal_sum h col ad be na nb)
      (normal_sum h col xd ye nx ny))
    (orthogonal h col (ad.plus xd) (be.plus ye) (normal_sum h row ab xc na nx)
      (normal_sum h row bb yc nb ny))

def linked (s : Bool) (g : Perm) (i : ℕ) :=
  plus (realized S) (wire h g i s) (wire h (exchange 3 * g) i s)

def rowTotal (s : Bool) (g : Perm) :=
  plus (realized S) (total h s g) (total h s (exchange 3 * g))

theorem swapBase (s : Bool) :
    rowTotal h s 1 = plus (realized S) (linked h s 1 0)
      (plus (realized S) (linked h s 1 1) (linked h s 1 2)) := by
  have ori {i : ℕ} {u : Finset ℕ} (hi : i ∈ u) : Based u (wire h 1 i s) := by
    unfold wire
    rw [rename_one,Equiv.Perm.one_apply]
    exact basedPrimitive h (mark_supported hi _ _)
  have cpy {i : ℕ} {u : Finset ℕ} (hi : exchangeIndex 3 i ∈ u) :
      Based u (wire h (exchange 3 * 1) i s) := by
    unfold wire
    rw [mul_one,exchange_mark]
    exact basedPrimitive h (mark_supported hi _ _)
  have o (g : Perm) (i : ℕ) : Normal (wire h g i s) 1 := normal_primitive h _
  have two : Normal (plus (realized S) (wire h 1 1 s) (wire h 1 2 s)) (1+1) :=
    normal_sum h (show Disjoint ({1} : Finset ℕ) {2} by decide) (ori (by decide))
      (ori (by decide)) (o _ _) (o _ _)
  have two' : Normal (plus (realized S) (wire h (exchange 3 * 1) 1 s)
      (wire h (exchange 3 * 1) 2 s)) (1+1) :=
    normal_sum h (show Disjoint ({4} : Finset ℕ) {5} by decide) (cpy (by decide))
      (cpy (by decide)) (o _ _) (o _ _)
  unfold rowTotal total linked
  rw [orthogonalSwap h (show Disjoint ({0,1,2} : Finset ℕ) {3,4,5} by decide)
    (show Disjoint ({0,3} : Finset ℕ) {1,2,4,5} by decide)
    (ori (i := 0) (by decide)) ((ori (i := 1) (by decide)).plus (ori (i := 2) (by decide)))
    (cpy (i := 0) (by decide)) ((cpy (i := 1) (by decide)).plus (cpy (i := 2) (by decide)))
    (ori (by decide)) (cpy (by decide))
    ((ori (by decide)).plus (ori (by decide))) ((cpy (by decide)).plus (cpy (by decide)))
    (o _ _) two (o _ _) two']
  rw [orthogonalSwap h (show Disjoint ({1,2} : Finset ℕ) {4,5} by decide)
    (show Disjoint ({1,4} : Finset ℕ) {2,5} by decide)
    (ori (i := 1) (by decide)) (ori (i := 2) (by decide)) (cpy (i := 1) (by decide))
    (cpy (i := 2) (by decide)) (ori (by decide)) (cpy (by decide))
    (ori (by decide)) (cpy (by decide)) (o _ _) (o _ _) (o _ _) (o _ _)]

#print axioms interchange
#print axioms swapBase


def source : Finset ℕ := {0,1,2}
def target : Finset ℕ := source.image (exchangeIndex 3)
theorem apart : Disjoint source target := by decide

def twin : Twin source where
  target := target
  g := exchange 3
  dis := apart
  first := exchange_agree _ _
  second := exchange_agree_outside _ _
  maps := exchange_supported _

def doubled (g : Perm) := g * (exchange 3 * g * exchange 3)

theorem doubleWire {g : Perm} (hg : Within source g.val)
    {i : ℕ} (hi : i ∈ source) (s : Bool) :
    act (R := S) ⟨rename (doubled g),h.action _⟩ (wire h 1 i s) = wire h g i s ∧
    act (R := S) ⟨rename (doubled g),h.action _⟩ (wire h (exchange 3 * 1) i s) =
      wire h (exchange 3 * g) i s := by
  unfold wire
  rw [primitiveAct,primitiveAct,mul_one,rename_one,Equiv.Perm.one_apply]
  have within : Within target (exchange 3 * g * exchange 3).val := exchange_conj 3 hg
  constructor
  · rw [doubled,rename_mul,Equiv.Perm.mul_apply,
      mark_fixed within (Finset.disjoint_left.mp apart hi)]
  · rw [doubled,commute hg within apart,rename_mul,Equiv.Perm.mul_apply,
      supported_fixed (exchange_supported 3 _ (mark_supported hi s 0)) hg apart.symm,
      ← Equiv.Perm.mul_apply,← rename_mul,mul_assoc (exchange 3 * g),exchange_square,mul_one]

theorem regroup {g : Perm} (hg : Within source g.val) (s : Bool) :
    rowTotal h s g = plus (realized S) (linked h s g 0)
      (plus (realized S) (linked h s g 1) (linked h s g 2)) := by
  have sw := congrArg (act (R := S) ⟨rename (doubled g),h.action _⟩) (swapBase h s)
  have x := doubleWire h hg (by decide : 0 ∈ source) s
  have y := doubleWire h hg (by decide : 1 ∈ source) s
  have z := doubleWire h hg (by decide : 2 ∈ source) s
  simp only [rowTotal,total,linked,act_add,x.1,x.2,y.1,y.2,z.1,z.2] at sw
  exact sw

#print axioms regroup

end
end Graviterra.GridMetric
