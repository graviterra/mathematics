import TetraStereo.Combinatorics.FairBridgePadding
import TetraStereo.Combinatorics.GridMetricAction

/-! # Transport the intermediate question on actual signed bit orbits -/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric RankForcing.Table
open scoped Classical
noncomputable section
variable {s t : Finset ℕ} {f g : Cube s → Bool} {l m : Label}

structure Reads (l : Label) (f : Cube s → Bool) : Prop where
  pos : l.sign = true
  zero : l.threshold = 0
  fair : Fair f
  partition : ∀ x y, l.partition.r x y ↔ f (restrict s x) = f (restrict s y)

theorem Reads.unique (a : Reads l f) (b : Reads m f) : l = m :=
  Label.ext (a.pos.trans b.pos.symm) (a.zero.trans b.zero.symm)
    (Setoid.ext fun x y => (a.partition x y).trans (b.partition x y).symm)

theorem Reads.padTo (a : Reads l f) (st : s ⊆ t) : Reads l (pad st f) :=
  ⟨a.pos,a.zero,pad_fair st a.fair,a.partition⟩

theorem Reads.move (a : Reads l f) (b : Fair g) (e : Equiv.Perm (Cube s))
    (k : ∀ x, g (e x) = f x) : Reads (rename (lift s e) l) g := by
  refine ⟨a.pos,a.zero,b,fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (lift s e).val.surjective x
  obtain ⟨y,rfl⟩ := (lift s e).val.surjective y
  rw [rename_rel,a.partition]
  change _ ↔ g (restrict s (SignedOrbit.act e x)) = g (restrict s (SignedOrbit.act e y))
  rw [SignedOrbit.act,SignedOrbit.act,restrict_splice,restrict_splice,k,k]

variable {S : Rules} (h : Output S)

def dist (a b : Label) := Real.sqrt (sq (realized S) (primitiveFlag h a) (primitiveFlag h b))

theorem renamed (p : Perm) (a b : Label) : dist h (rename p a) (rename p b) = dist h a b := by
  unfold dist
  rw [← primitiveAct,← primitiveAct,GridMetric.sq,GridMetric.sq,act_law]

theorem triangle_label (a b c : Label) : dist h a b ≤ dist h a c + dist h b c := by
  have q := triangle (realized S) (primitiveFlag h a) (primitiveFlag h b) (primitiveFlag h c)
  rw [sq_symm _ (primitiveFlag h c)] at q
  exact q

theorem endpoint {u v : Cube s → Bool} {p q : Label}
    (a : Reads l f) (b : Reads m g) (x : Reads p u) (y : Reads q v)
    (small : 2 * mismatch u v ≤ card (Cube s))
    (le : mismatch f g ≤ 2 * mismatch u v)
    (even : 4 ∣ mismatch f g) :
    dist h l m ≤ 2 * dist h p q := by
  obtain ⟨c,hc,fc,gc⟩ := third f g u v a.fair b.fair x.fair y.fair small le even
  obtain ⟨i,hi⟩ := match_pair u v f c x.fair y.fair a.fair hc fc.symm
  obtain ⟨j,hj⟩ := match_pair u v g c x.fair y.fair b.fair hc gc.symm
  have il := (x.move a.fair i (fun z => (hi z).1)).unique a
  have jm := (x.move b.fair j (fun z => (hj z).1)).unique b
  have eq := (y.move hc i (fun z => (hi z).2)).unique (y.move hc j (fun z => (hj z).2))
  have e := renamed h (lift s i) p q
  have d := renamed h (lift s j) p q
  rw [il,eq] at e
  rw [jm] at d
  refine (triangle_label h l m (rename (lift s j) q)).trans ?_
  rw [e,d,two_mul]

#print axioms Reads.move
#print axioms renamed
#print axioms endpoint
end
end Graviterra.FairBridge
