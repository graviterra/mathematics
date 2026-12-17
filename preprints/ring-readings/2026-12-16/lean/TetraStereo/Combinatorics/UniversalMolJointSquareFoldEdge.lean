import TetraStereo.Combinatorics.UniversalMolJointSquareFoldDimension

/-!
# A second kind of reflection

Reflection through the midpoints of two opposite edges exchanges
the squared diagonals and preserves signed volume. One can retain
the signed volume as a measurement. Pair it with AB+A+B. Indeed
AB and 4-A-B are nonnegative, and one then knows both their
difference and their product.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open HexagonStrip HexagonCage Rename Set

def edgeFlip := quarter ∘ swap13

def edgeGroup : Scheme 4 where
  moves := [id,edgeFlip]
  identity := by simp
  comp := by
    intro g h hg hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg hh ⊢
    rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;>
      first | left; rfl | right; rfl | left; funext i; fin_cases i <;> rfl
  inverse := by
    intro g hg
    refine ⟨g,hg,?_⟩
    suffices g ∘ g = id from ⟨this,this⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · rfl
    funext i
    fin_cases i <;> rfl

theorem edge_readings (p : Map4) :
    A (p ∘ edgeFlip) = B p ∧ B (p ∘ edgeFlip) = A p ∧ vol (p ∘ edgeFlip) = vol p := by
  obtain ⟨a,b,v⟩ := swap_readings (p ∘ quarter)
  exact ⟨a,b.trans (quarter_readings p).2,by rw [quarter_neg,neg_neg] at v; exact v⟩

variable {p q : Map4}

theorem edge_iff (hp : UnitEdges p) (hq : UnitEdges q) :
    Related edgeGroup p q ↔ SameDiagonals p q ∧ vol p = vol q := by
  constructor
  · rintro ⟨g,hg,pr⟩
    obtain ⟨m,v⟩ := (sameShape_iff 0 _ _).mpr pr
    change g ∈ [id,edgeFlip] at hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ⟨.inl ⟨m 0 2,m 1 3⟩,v 1 2 3⟩
    obtain ⟨a,b,e⟩ := edge_readings q
    exact ⟨.inr ⟨(m 0 2).trans a,(m 1 3).trans b⟩,(v 1 2 3).trans e⟩
  rintro ⟨h,v⟩
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact of_proper _ (hp.proper hq a b v)
  obtain ⟨x,y,z⟩ := edge_readings q
  exact ⟨edgeFlip,by simp [edgeGroup],hp.proper hq.rotate.swap
    (a.trans x.symm) (b.trans y.symm) (v.trans z.symm)⟩

noncomputable def bend (p : Map4) := (A p*B p + A p+B p,vol p)

theorem bend_exact : Continuous bend ∧ Identifies edgeGroup bend := by
  constructor
  · unfold bend A B vol volumeAt det
    fun_prop
  intro p q hp hq
  simp only [bend,Prod.mk.injEq,edge_iff (edges hp) (edges hq),← roots,polynomial]
  constructor
  · rintro ⟨h,v⟩
    have u := volume_law hp
    rw [v] at u
    have eq : (A p*B p-A q*B q)*(A p*B p+(4-A q-B q)) = 0 := by
      linear_combination A p*B p*h - u + (volume_law hq)
    have pgood : Feasible (A p) (B p) := necessary hp
    have qgood : Feasible (A q) (B q) := necessary hq
    have pos : 0 < A p*B p+(4-A q-B q) :=
      add_pos_of_pos_of_nonneg (mul_pos pgood.1 pgood.2.1) (by linarith only [qgood.2.2])
    have k := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right pos.ne')
    exact ⟨⟨by linarith only [h,k],k⟩,v⟩
  rintro ⟨⟨s,d⟩,v⟩
  exact ⟨by linarith only [s,d],v⟩

assert_kernel_only edge_iff
assert_kernel_only bend_exact

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
