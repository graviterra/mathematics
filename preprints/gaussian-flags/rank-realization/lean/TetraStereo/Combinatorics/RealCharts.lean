import TetraStereo.Combinatorics.RankGeometry
import TetraStereo.Combinatorics.ReplicationFinite

/-! A probability measure matching the rational joint table automatically
matches the canonical closed cuts at every real pair. Atoms are allowed. -/
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
noncomputable section

variable {L : Type*} [CompleteLattice L] {R : Rank L}
    {μ : Measure Plane} [IsProbabilityMeasure μ]

def extendQ (X : ℚ → L) (x : ℝ) : L := sInf {u | ∃ p : ℚ, p < x ∧ u = X p}
lemma extendAnti (X : ℚ → L) : Antitone (extendQ X) := by
  intro x y h
  apply sInf_le_sInf
  rintro u ⟨p,hp,e⟩
  exact ⟨p,hp.trans_le h,e⟩

def rect (X Y : ℚ → L) (x y : ℝ) : Set L :=
  {u | ∃ p q : ℚ, p < x ∧ q < y ∧ u = X p ⊓ Y q}

lemma rectGLB (X Y : ℚ → L) (x y : ℝ) :
    sInf (rect X Y x y) = extendQ X x ⊓ extendQ Y y := by
  obtain ⟨a,ha⟩ := exists_rat_lt x
  obtain ⟨b,hb⟩ := exists_rat_lt y
  apply le_antisymm
  · apply le_inf
    · apply le_sInf
      rintro _ ⟨p,hp,rfl⟩
      exact (sInf_le (s := rect X Y x y) ⟨p,b,hp,hb,rfl⟩).trans inf_le_left
    · apply le_sInf
      rintro _ ⟨q,hq,rfl⟩
      exact (sInf_le (s := rect X Y x y) ⟨a,q,ha,hq,rfl⟩).trans inf_le_right
  · apply le_sInf
    rintro _ ⟨p,q,hp,hq,rfl⟩
    exact inf_le_inf (sInf_le ⟨p,hp,rfl⟩) (sInf_le ⟨q,hq,rfl⟩)

lemma rectRank (strict : StrictMono R.r) (down : RankDirected.Descending R.r)
    {X Y : ℚ → L} (hx : Antitone X) (hy : Antitone Y)
    {F G : Plane → ℝ} (mf : Measurable F) (mg : Measurable G)
    (test : ∀ p q : ℚ, R.r (X p ⊓ Y q) = μ.real {z | p ≤ F z ∧ q ≤ G z})
    (x y : ℝ) :
    R.r (extendQ X x ⊓ extendQ Y y) = μ.real {z | x ≤ F z ∧ y ≤ G z} := by
  rw [← rectGLB]
  have ne : (rect X Y x y).Nonempty := by
    obtain ⟨a,ha⟩ := exists_rat_lt x
    obtain ⟨b,hb⟩ := exists_rat_lt y
    exact ⟨_,a,b,ha,hb,rfl⟩
  have dir : DirectedOn (· ≥ ·) (rect X Y x y) := by
    rintro _ ⟨a,b,ha,hb,rfl⟩ _ ⟨c,d,hc,hd,rfl⟩
    exact ⟨_,⟨max a c,max b d,by simpa using And.intro ha hc,by simpa using And.intro hb hd,rfl⟩,
      inf_le_inf (hx (le_max_left _ _)) (hy (le_max_left _ _)),
      inf_le_inf (hx (le_max_right _ _)) (hy (le_max_right _ _))⟩
  have h := RankDirected.rank_sInf strict down ne dir
  apply le_antisymm
  · apply ge_of_tendsto' (closedTails μ mf mg x y zero_lt_one)
    intro n
    have h0 := width_pos n
    obtain ⟨p,hp,lp⟩ := exists_rat_btwn (sub_lt_self x (mul_pos zero_lt_one h0))
    obtain ⟨q,hq,lq⟩ := exists_rat_btwn (sub_lt_self y (mul_pos zero_lt_one h0))
    refine le_trans (h.1 ⟨_,⟨p,q,lp,lq,rfl⟩,rfl⟩) ?_
    rw [test]
    exact measureReal_mono fun _ hz => ⟨hp.le.trans hz.1,hq.le.trans hz.2⟩
  · apply h.2
    rintro _ ⟨_,⟨p,q,hp,hq,rfl⟩,rfl⟩
    rw [test]
    exact measureReal_mono fun _ hz => ⟨hp.le.trans hz.1,hq.le.trans hz.2⟩

lemma oneRank (strict : StrictMono R.r) (down : RankDirected.Descending R.r)
    {X : ℚ → L} (hx : Antitone X) {F : Plane → ℝ} (mf : Measurable F)
    (test : ∀ p : ℚ, R.r (X p) = μ.real {z | p ≤ F z}) (x : ℝ) :
    R.r (extendQ X x) = μ.real {z | x ≤ F z} := by
  have h : ∀ p q : ℚ, R.r (X p ⊓ X q) = μ.real {z | p ≤ F z ∧ q ≤ F z} := by
    intro p q
    rcases le_total p q with e|e
    · rw [inf_eq_right.mpr (hx e),test]
      congr 1
      ext z
      exact ⟨fun hz => ⟨(Rat.cast_le.mpr e).trans hz,hz⟩,fun hz => hz.2⟩
    · rw [inf_eq_left.mpr (hx e),test]
      congr 1
      ext z
      exact ⟨fun hz => ⟨hz,(Rat.cast_le.mpr e).trans hz⟩,fun hz => hz.1⟩
  simpa only [inf_idem,and_self] using rectRank strict down hx hx mf mf h x x

lemma recover (strict : StrictMono R.r) (down : RankDirected.Descending R.r)
    {X : ℚ → L} (hx : Antitone X) {F : Plane → ℝ} (mf : Measurable F)
    (test : ∀ p : ℚ, R.r (X p) = μ.real {z | p ≤ F z}) (p : ℚ) :
    extendQ X p = X p := by
  have h : X p ≤ extendQ X p := by
    apply le_sInf
    rintro _ ⟨q,hq,rfl⟩
    exact hx (Rat.cast_le.mp hq.le)
  by_contra e
  exact (strict (lt_of_le_of_ne h (Ne.symm e))).ne ((test p).trans
    (oneRank strict down hx mf test p).symm)

structure RationalChart (R : Rank L) (μ : Measure Plane) where
  X : ℚ → L
  Y : ℚ → L
  xanti : Antitone X
  yanti : Antitone Y
  xmass : ∀ p, R.r (X p) = μ.real {z | p ≤ z.1}
  ymass : ∀ q, R.r (Y q) = μ.real {z | q ≤ z.2}
  joint : ∀ p q, R.r (X p ⊓ Y q) = μ.real {z | p ≤ z.1 ∧ q ≤ z.2}

def RationalChart.extend (A : RationalChart R μ) (strict : StrictMono R.r)
    (down : RankDirected.Descending R.r) : Chart R μ where
  X := extendQ A.X
  Y := extendQ A.Y
  xanti := extendAnti _
  yanti := extendAnti _
  xmass := oneRank strict down A.xanti measurable_fst A.xmass
  ymass := oneRank strict down A.yanti measurable_snd A.ymass
  joint := rectRank strict down A.xanti A.yanti measurable_fst measurable_snd A.joint

#print axioms rectRank
#print axioms recover
#print axioms RationalChart.extend
end
end Graviterra.Replication
