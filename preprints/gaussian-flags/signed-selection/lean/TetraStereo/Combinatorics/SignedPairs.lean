import TetraStereo.Combinatorics.TwinPlacement
import TetraStereo.Combinatorics.CopyPair
import TetraStereo.Combinatorics.FreshOrbit

/-! Every primitive signed pair in the selected table has a joint
Gaussian law. Neither the pair law nor an independent copy is an input. -/
namespace Graviterra.SignedSelection
open SignedOrbit RankForcing RankForcing.Table RankClauses BoxTerms
  MeasureTheory ProbabilityTheory
noncomputable section
variable {R : Rules} {s : Finset ℕ} (T : Twin s) {x y : Label}

theorem Twin.factor (H : Output R) (hx : Supported s x) (hy : Supported s y) :
    Factor R (pair x y) (pair (rename T.g x) (rename T.g y)) := by
  intro a b ha hb
  rw [← CopyGrid.scalarBox R]
  exact BlockProgram.factor H.boxes T.dis (onBlock hx hy ha)
    (onBlock (T.maps x hx) (T.maps y hy) hb)

theorem Twin.cell (R : Rules) (l : Label) (p : ℚ) (m : ℕ) :
    interpret R (CopyGrid.cells T.place.plan m (relevel l p)) =
      interpret R (rationalMesh (axis l) (axis (rename T.g l)) m p) := by
  rw [CopyGrid.cells,T.rows]
  exact CopyGrid.pair_eq R _ _ _ _

theorem Twin.bound (H : ∀ d ∈ requests, ok R d) (hx : Supported s x) (hy : Supported s y) :
    MeshBounds R (pair x y) (pair (rename T.g x) (rename T.g y)) := by
  intro p q m hm
  let a := Term.meet (axis x p) (axis y q)
  have ha : T.place.applies a := ⟨supported_axis hx p,supported_axis hy q⟩
  have h := CopyGrid.rate T.place.plan R a m hm
    (fun d hd => H d (.replica T.place a ha m hm hd))
  have num : CopyGrid.copies T.place.plan a = 4 := rfl
  have ev : R.r (CopyGrid.replace T.place.plan m a) =
      R.r (.meet (rationalMesh (axis x) (axis (rename T.g x)) m p)
        (rationalMesh (axis y) (axis (rename T.g y)) m q)) := by
    change R.r (.meet (CopyGrid.cells T.place.plan m (relevel x p))
      (CopyGrid.cells T.place.plan m (relevel y q))) = _
    rw [← termSize,← termSize,← asInf,← asInf,T.cell,T.cell]
  rw [ev,num] at h
  push_cast at h
  apply h.trans
  exact le_of_eq (by ring)

def Pairs (R : Rules) := ∀ x y : Label,
  ∃ μ : Measure (ℝ × ℝ), IsGaussian μ ∧ μ.map Prod.fst = std ∧ μ.map Prod.snd = std ∧
    Matches R (pair x y) μ

theorem allPairs (h : Output R) (H : ∀ d ∈ requests, ok R d) : Pairs R := by
  intro l k
  obtain ⟨u,hu⟩ := supported_exists l
  obtain ⟨v,hv⟩ := supported_exists k
  let b := u ∪ v
  have hl : Supported b l := supported_mono Finset.subset_union_left hu
  have hk : Supported b k := supported_mono Finset.subset_union_right hv
  obtain ⟨t,g,dis,first,second,maps⟩ := fresh b
  let F : Twin b := ⟨t,g,dis,first,second,maps⟩
  haveI : IsProbabilityMeasure std := by unfold std; infer_instance
  have mom : MemLp id 2 std := memLp_id_gaussianReal' 2 (by simp)
  obtain ⟨μ,a,p,q,r,_⟩ := jointGaussian (marginalPair h l k)
    (marginalPair h (rename F.g l) (rename F.g k)) (sameCopy h F.g l k)
    (F.factor h hl hk) (F.bound H hl hk) mom mom
  exact ⟨μ,a,p,q,r⟩

/-- The same rank table gives both gate intersections and all pair laws.
The only premise is approximate feasibility of the signed numerical tests. -/
theorem signedModel (f : feasible) : ∃ R, Output R ∧ Pairs R := by
  obtain ⟨R,h,k⟩ := exactTable.mp f
  exact ⟨R,output h k,allPairs (output h k) k⟩

#print axioms Twin.factor
#print axioms Twin.bound
#print axioms allPairs
#print axioms signedModel
end
end Graviterra.SignedSelection
