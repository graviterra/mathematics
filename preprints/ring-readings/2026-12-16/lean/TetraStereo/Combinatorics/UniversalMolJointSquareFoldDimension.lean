import TetraStereo.Combinatorics.UniversalMolJointSquareFoldRotations
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldHalf

/-!
# Cycle rotations alone cannot save a continuously extending reading

Opposite points of the parameter square are exactly the additional
identification induced by the quarter turn. Halving the square angle
converts any separating pair for this quotient into the earlier
impossible map into the plane.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open HexagonStrip HexagonCage Rename Set Square

variable {z w : Point}

private theorem core_neg (h : z ∈ core) : -z ∈ core := by
  simpa only [mem_core,size,Prod.fst_neg,Prod.snd_neg,abs_neg] using h

private theorem box_neg (h : z ∈ box) : -z ∈ box := by
  simpa only [mem_box,size,Prod.fst_neg,Prod.snd_neg,abs_neg] using h

theorem antipodes (h : z ∈ core) :
    A (squarePose (-z)) = B (squarePose z) ∧
    B (squarePose (-z)) = A (squarePose z) ∧ vol (squarePose (-z)) = -vol (squarePose z) := by
  have x : armX (-z) = armY z := by simp [armX,armY,sub_eq_add_neg]
  have y : armY (-z) = armX z := by simp [armX,armY]
  obtain ⟨_,a,b⟩ := squarePose_spec h
  obtain ⟨_,c,d⟩ := squarePose_spec (core_neg h)
  refine ⟨by rw [c,b,x],by rw [d,a,y],?_⟩
  rw [squarePose,squarePose,volume_frame,volume_frame,x,y,Prod.snd_neg]
  ring

theorem square_rotations (h : z ∈ core) (k : w ∈ core) :
    Related rotations (squarePose z) (squarePose w) ↔ z = w ∨ z = -w := by
  have a := (squarePose_spec h).1
  have b := (squarePose_spec k).1
  have c := (squarePose_spec (core_neg k)).1
  rw [rotations_iff (edges a) (edges b)]
  obtain ⟨u,v,s⟩ := antipodes k
  constructor
  · rintro (e|⟨i,j,l⟩)
    · exact .inl (squarePose_injective h k ((triple_exact.2 _ _ a b).mp e))
    exact .inr (squarePose_injective h (core_neg k)
      (proper a c (i.trans u.symm) (j.trans v.symm) (l.trans s.symm)))
  rintro (rfl|rfl)
  · exact .inl rfl
  exact .inr ⟨u,v,s⟩

def Identifies (G : Scheme 4) (f : Map4 → ℝ × ℝ) :=
  ∀ p q, Realizes rows p → Realizes rows q → (f p = f q ↔ Related G p q)

theorem no_half_pair (f : Map4 → ℝ × ℝ) (c : ContinuousOn f (closure (Realizes rows))) :
    ¬ Identifies halfGroup f := by
  intro h
  exact no_pair f c (fun p q a b => (h p q a b).trans (half_iff (edges b)))

theorem no_rotations_pair (f : Map4 → ℝ × ℝ) (c : ContinuousOn f (closure (Realizes rows))) :
    ¬ Identifies rotations f := by
  intro h
  let g := Complex.equivRealProdCLM.symm ∘ f
  have gc : ContinuousOn g (closure (Realizes rows)) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn c
  have gh (p q : Map4) (a : Realizes rows p) (b : Realizes rows q) :
      g p = g q ↔ Related rotations p q :=
    Complex.equivRealProdCLM.symm.injective.eq_iff.trans (h p q a b)
  let F := g ∘ squarePose
  have fc : ContinuousOn F box :=
    gc.comp squarePose_continuous.continuousOn (fun x hx => squarePose_closure ⟨x,hx,rfl⟩)
  have fold (x y : ℝ) (e : max |x| |y| = 1) : F (x,y) = F (x,-y) := by
    have k := (mem_box (x,y)).mpr e.le
    exact invariant_on_closure g gc
      (fun p q a b pr => (gh p q a b).mpr (of_proper rotations pr)) _ _
      (squarePose_closure ⟨(x,y),k,rfl⟩) (squarePose_boundary x y e)
  have eq : EqOn F (fun x => F (-x)) core := by
    intro x hx
    exact (gh _ _ (squarePose_spec hx).1 (squarePose_spec (core_neg hx)).1).mpr
      ((square_rotations hx (core_neg hx)).mpr (.inr (neg_neg x).symm))
  have bc : closure core = box := by
    rw [core,closure_prod_eq,closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    rfl
  have anti : EqOn F (fun x => F (-x)) box :=
    eq.of_subset_closure fc (fc.comp continuous_neg.continuousOn (fun _ a => box_neg a))
      Square.subset (by rw [bc])
  exact Half.quotient F fc fold (fun _ a => anti a)
    (fun _ a _ b e => (square_rotations a b).mp
      ((gh _ _ (squarePose_spec a).1 (squarePose_spec b).1).mp e))

assert_kernel_only antipodes
assert_kernel_only square_rotations
assert_kernel_only no_half_pair
assert_kernel_only no_rotations_pair

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
