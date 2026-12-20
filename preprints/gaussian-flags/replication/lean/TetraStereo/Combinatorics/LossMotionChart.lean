import TetraStereo.Combinatorics.LossMotion

/-! # A compatible choice of product chart on the renumbered alphabet

The target digit encoding is obtained by undoing the alphabet permutation
before reading the old digits. Its finite alignment can be chosen as the
old alignment followed by the reference action. This alignment satisfies
the full saved-word requirement for the new digit encoding.
-/
namespace Graviterra.LossGrid.Code
open CubeAdapt Fintype Radix FrameRoute GridMetric SignedSelection
noncomputable section
variable {A : Type} [Fintype A] {P : ℝ → Setoid A}
    (B : Code P) (c : Clock) (f : Equiv.Perm A) (k : ℕ)

def renumber : Code (CubeChart.transport P f) where
  m := B.m
  d := B.d
  pos := B.pos
  t := B.t
  anti := B.anti
  e := f.symm.trans B.e
  reads a x y := B.reads a (f.symm x) (f.symm y)

def aligned : ((B.renumber f).view c).bits k ≃ c.Bits A k :=
  ((B.view c).link k).trans ((c.code A k).act f)

theorem aligned_good {x : c.Words A k} (hx : x ∈ ((B.renumber f).view c).good k) :
    f.symm ∘ x ∈ (B.view c).good k := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
  refine Finset.mem_map.mpr ⟨w,hw,?_⟩
  funext i
  change B.e.symm (w i) = f.symm (f (B.e.symm (w i)))
  rw [Equiv.symm_apply_apply]

theorem aligned_saved {x : c.Words A k} (hx : x ∈ ((B.renumber f).view c).good k)
    (s : x ∈ c.saved A k) :
    B.aligned c f k (((B.renumber f).view c).encode k x) = c.send A k x := by
  have a : f.symm ∘ x ∈ c.saved A k := (c.code A k).stable f.symm _ s
  have b : (B.view c).link k ((B.view c).encode k (f.symm ∘ x)) = c.send A k (f.symm ∘ x) :=
    ((B.view c).alignment k).choose_spec _ (B.aligned_good c f k hx) a
  change (c.code A k).act f ((B.view c).link k ((B.view c).encode k (f.symm ∘ x))) = _
  rw [b,match_word c a]
  exact congrArg (c.send A k) (funext fun i => f.apply_symm_apply (x i))

def recodedChart : c.Bits A k ≃ Word (c.width k (card A)) :=
  (B.aligned c f k).symm.trans
    (flatten ((B.renumber f).bits c k) ((B.renumber f).budget c k))

theorem chart_exact :
    (B.recodedChart c f k).symm = ((c.code A k).act f) * (B.chart c k).symm := rfl

theorem chart_saved {x : c.Words A k} (hx : x ∈ ((B.renumber f).view c).good k)
    (s : x ∈ c.saved A k) :
    B.recodedChart c f k (c.send A k x) =
      flatten ((B.renumber f).bits c k) ((B.renumber f).budget c k)
        (((B.renumber f).view c).encode k x) := by
  rw [← B.aligned_saved c f k hx s,recodedChart,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

#print axioms aligned_saved
#print axioms chart_exact
#print axioms chart_saved
end
end Graviterra.LossGrid.Code
