import TetraStereo.Combinatorics.UniversalMolJointSquareFold
import TetraStereo.Combinatorics.UniversalMolJointSquareDimension

/-!
# The half turn acts trivially, a quarter turn couples order and sign

The two allowed changes under cycle rotations alone are equality of
all three coordinates or simultaneous exchange of the squared diagonals
and reversal of the volume sign.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open HexagonStrip HexagonCage Rename Set

def halfTurn := quarter ∘ quarter

def halfGroup : Scheme 4 where
  moves := [id,halfTurn]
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

def rotations : Scheme 4 where
  moves := (List.finRange 4).map (turn false)
  identity := List.mem_map.mpr ⟨0,List.mem_finRange _,turn_zero⟩
  comp := by
    intro g h hg hh
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hh
    exact List.mem_map.mpr ⟨_,List.mem_finRange _,(compose false false k l).symm⟩
  inverse := by
    intro g hg
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
    refine ⟨turn false (-k),List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,?_⟩
    constructor <;> funext i <;> simp [turn]

theorem quarter_neg (p : Map4) : vol (p ∘ quarter) = -vol p := by
  change det (p 2-p 1) (p 3-p 1) (p 0-p 1) = -det (p 1-p 0) (p 2-p 0) (p 3-p 0)
  simp only [det,PiLp.sub_apply]
  ring

variable {p q : Map4}

theorem half_triple (p : Map4) : triple p = triple (p ∘ halfTurn) := by
  change triple p = triple ((p ∘ quarter) ∘ quarter)
  unfold triple
  rw [(quarter_readings (p ∘ quarter)).1,(quarter_readings (p ∘ quarter)).2,
    (quarter_readings p).1,(quarter_readings p).2,quarter_neg,quarter_neg,neg_neg]

theorem half_iff (hq : UnitEdges q) : Related halfGroup p q ↔ Proper p q := by
  refine ⟨?_,of_proper _⟩
  rintro ⟨g,hg,m⟩
  change g ∈ [id,halfTurn] at hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact m
  have t := half_triple q
  simp only [triple,Prod.mk.injEq] at t
  have e : Proper q (q ∘ halfTurn) := hq.proper hq.rotate.rotate t.1 t.2.1 t.2.2
  exact (values_iff _ _).mp (((values_iff _ _).mpr m).trans ((values_iff _ _).mpr e).symm)

def Linked (p q : Map4) :=
  triple p = triple q ∨ (A p = B q ∧ B p = A q ∧ vol p = -vol q)

theorem linked (h : Related rotations p q) : Linked p q := by
  obtain ⟨g,hg,pr⟩ := h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  obtain ⟨m,v⟩ := (sameShape_iff 0 _ _).mpr pr
  have e : triple p = triple (q ∘ turn false k) :=
    Prod.ext (m 0 2) (Prod.ext (m 1 3) (v 1 2 3))
  have u (e' : triple p = triple (q ∘ quarter)) : Linked p q := by
    simp only [triple,Prod.mk.injEq] at e'
    exact .inr ⟨e'.1,e'.2.1.trans (quarter_readings q).2,e'.2.2.trans (quarter_neg q)⟩
  fin_cases k
  · change triple p = triple (q ∘ turn false 0) at e
    rw [turn_zero,Function.comp_id] at e
    exact .inl e
  · exact u e
  · have a : turn false 2 = halfTurn := by funext i; fin_cases i <;> rfl
    change triple p = triple (q ∘ turn false 2) at e
    rw [a] at e
    exact .inl (e.trans (half_triple q).symm)
  have a : turn false 3 = quarter ∘ halfTurn := by funext i; fin_cases i <;> rfl
  change triple p = triple (q ∘ turn false 3) at e
  rw [a] at e
  exact u (e.trans (half_triple (q ∘ quarter)).symm)

theorem rotations_iff (hp : UnitEdges p) (hq : UnitEdges q) :
    Related rotations p q ↔ Linked p q := by
  refine ⟨linked,?_⟩
  rintro (e|⟨a,b,v⟩)
  · simp only [triple,Prod.mk.injEq] at e
    exact of_proper _ (hp.proper hq e.1 e.2.1 e.2.2)
  exact ⟨quarter,List.mem_map.mpr ⟨1,List.mem_finRange _,rfl⟩,
    hp.proper hq.rotate a (b.trans (quarter_readings q).2.symm) (v.trans (quarter_neg q).symm)⟩

noncomputable def cyclic (p : Map4) := (polynomial p,(A p - B p)*vol p)

theorem cyclic_exact : Continuous cyclic ∧ ∀ p q, Realizes rows p → Realizes rows q →
    (cyclic p = cyclic q ↔ Related rotations p q) := by
  constructor
  · unfold cyclic polynomial A B vol volumeAt det
    fun_prop
  intro p q hp hq
  simp only [cyclic,Prod.mk.injEq,roots,rotations_iff (edges hp) (edges hq),Linked,triple]
  constructor
  · rintro ⟨h,e⟩
    by_cases eq : A p = B p
    · have t : A p = A q ∧ B p = B q := by
        rcases h with k|⟨x,y⟩
        · exact k
        exact ⟨eq.trans y,eq.symm.trans x⟩
      have s := Atlas.volume_product (metric hp hq t.1 t.2) 0 1 2 3 0 1 2 3
      change vol p * vol p = vol q * vol q at s
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq,sq,s] : vol p^2 = vol q^2) with v|v
      · exact .inl ⟨t.1,t.2,v⟩
      exact .inr ⟨eq.trans t.2,eq.symm.trans t.1,v⟩
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · rw [← a,← b] at e
      exact .inl ⟨a,b,mul_left_cancel₀ (sub_ne_zero.mpr eq) e⟩
    rw [← a,← b,show B p-A p = -(A p-B p) by ring,neg_mul,← mul_neg] at e
    exact .inr ⟨a,b,mul_left_cancel₀ (sub_ne_zero.mpr eq) e⟩
  rintro (⟨a,b,v⟩|⟨a,b,v⟩)
  · exact ⟨.inl ⟨a,b⟩,by rw [a,b,v]⟩
  exact ⟨.inr ⟨a,b⟩,by rw [a,b,v]; ring⟩

assert_kernel_only half_iff
assert_kernel_only rotations_iff
assert_kernel_only cyclic_exact

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
