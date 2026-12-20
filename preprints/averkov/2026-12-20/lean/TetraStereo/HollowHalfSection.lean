import TetraStereo.HollowHalfConclusion

/-! Actual width-two lattice polytopes in adapted coordinates. We only
need half-integrality of support values. A supporting affine function
on the three lattice layers proves this directly, with no triangulation. -/
open Set MeasureTheory
namespace Hollow.Half
open Diameter

variable {d : ℕ} {S : Set (Space d × ℝ)}

/-- Central hyperplane section in coordinates with heights −1, 0, 1. -/
def middle (S : Set (Space d × ℝ)) : Set (Space d) :=
  {x | (x,0) ∈ convexHull ℝ S}

structure Layers (S : Set (Space d × ℝ)) : Prop where
  finite : S.Finite
  grid : S ⊆ Chord.grid (Lattice d)
  height : ∀ p ∈ S, -1 ≤ p.2 ∧ p.2 ≤ 1
  top : ∃ p ∈ S, p.2 = 1

/-- A primitive form attaining a value strictly above an integer on the
middle section attains a value at least half a unit above it. -/
theorem Layers.round (h : Layers S) (g : Space d →ₗ[ℝ] ℝ)
    (lat : MapsTo g (Lattice d) (range Int.cast)) (i : ℤ)
    (hi : ∃ x ∈ middle S, (i:ℝ) < g x) :
    ∃ x ∈ middle S, (i:ℝ)+1/2 ≤ g x := by
  let T := {p ∈ S | p.2 = 1}
  have ft : T.Finite := h.finite.subset fun _ hx => hx.1
  have nt : T.Nonempty := by obtain ⟨p,a,b⟩ := h.top; exact ⟨p,a,b⟩
  obtain ⟨q,⟨hq,qt⟩,best⟩ := Set.exists_max_image T (fun p => g p.1) ft nt
  obtain ⟨m,hm⟩ := lat (h.grid hq).1
  by_contra! bad
  let A := {p : Space d × ℝ | g p.1 ≤ (i:ℝ) + (g q.1-i)*p.2}
  have cv : Convex ℝ A := by
    intro x hx y hy a b ha hb eq
    change g x.1 ≤ (i:ℝ) + (g q.1-i)*x.2 at hx
    change g y.1 ≤ (i:ℝ) + (g q.1-i)*y.2 at hy
    change g (a • x.1 + b • y.1) ≤ (i:ℝ) + (g q.1-i)*(a*x.2+b*y.2)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun r => r * (i:ℝ)) eq]
  have sub : S ⊆ A := by
    intro p hp
    change g p.1 ≤ (i:ℝ) + (g q.1-i)*p.2
    obtain ⟨pz,k,hk⟩ := h.grid hp
    obtain ⟨z,hz⟩ := lat pz
    have kk := h.height p hp
    rw [hk] at kk
    have lo : -1 ≤ k := by exact_mod_cast kk.1
    have up : k ≤ 1 := by exact_mod_cast kk.2
    interval_cases k
    · have avg : (1/2:ℝ) • p.1 + (1/2:ℝ) • q.1 ∈ middle S := by
        have a := convex_convexHull ℝ S (subset_convexHull ℝ S hp) (subset_convexHull ℝ S hq)
          (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
        change (_, (1/2:ℝ)*p.2 + (1/2:ℝ)*q.2) ∈ convexHull ℝ S at a
        rw [hk,qt] at a
        norm_num at a
        exact a
      have t := bad _ avg
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← hz,← hm] at t
      have e : (z:ℝ)+m < 2*i+1 := by linarith
      have b : z+m < 2*i+1 := by exact_mod_cast e
      have c : (z:ℝ)+m ≤ 2*i := by exact_mod_cast (show z+m ≤ 2*i by omega)
      rw [hk,← hz,← hm]
      norm_num
      linarith
    · have z0 : p.1 ∈ middle S := by
        change (p.1,0) ∈ convexHull ℝ S
        rw [show (0:ℝ) = p.2 by simpa using hk.symm]
        exact subset_convexHull ℝ S hp
      have t := bad _ z0
      rw [← hz] at t
      have e : (z:ℝ) < i+1 := by linarith
      have b : z < i+1 := by exact_mod_cast e
      rw [hk,← hz]
      simp only [Int.cast_zero,mul_zero,add_zero]
      exact_mod_cast (show z ≤ i by omega)
    · have qmax : g p.1 ≤ g q.1 := best p ⟨hp,by simpa using hk⟩
      rw [hk]
      simpa using qmax
  obtain ⟨x,hx,lt⟩ := hi
  have e : g x ≤ (i:ℝ)+(g q.1-i)*0 := convexHull_min sub cv hx
  linarith

theorem Layers.width (h : Layers S)
    (two : ∀ g : Space d →ₗ[ℝ] ℝ, g '' Lattice d = range Int.cast →
      ∃ i j : ℤ, i < j ∧ (i:ℝ) ∈ interior (g '' middle S) ∧
        (j:ℝ) ∈ interior (g '' middle S)) : WidthAt (middle S) 2 := by
  intro g hg
  obtain ⟨i,j,ij,hi,hj⟩ := two g hg
  have lat : MapsTo g (Lattice d) (range Int.cast) :=
    fun _ hx => hg ▸ mem_image_of_mem g hx
  have nlat : MapsTo (-g) (Lattice d) (range Int.cast) := by
    intro x hx
    obtain ⟨m,hm⟩ := lat hx
    exact ⟨-m,by simp [hm]⟩
  obtain ⟨_,lt,⟨x,hx,rfl⟩⟩ := (Filter.eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hi)).exists_lt
  obtain ⟨_,gt,⟨y,hy,rfl⟩⟩ := (Filter.eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hj)).exists_gt
  obtain ⟨a,ha,al⟩ := h.round _ nlat (-i) ⟨x,hx,by simpa⟩
  obtain ⟨b,hb,bl⟩ := h.round _ lat j ⟨y,hy,gt⟩
  have gap : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  simp only [Int.cast_neg,LinearMap.neg_apply] at al
  exact ⟨a,ha,b,hb,by linarith⟩

end Hollow.Half
assert_kernel_only Hollow.Half.Layers.round
assert_kernel_only Hollow.Half.Layers.width
#print axioms Hollow.Half.Layers.width

namespace Hollow.Half
open Diameter
variable {d : ℕ} {S : Set (Space d × ℝ)}

theorem Layers.through (h : Layers S) (bt : ∃ p ∈ S, p.2 = -1)
    (full : (interior (convexHull ℝ S)).Nonempty) :
    ∃ x : Space d, (x,0) ∈ interior (convexHull ℝ S) := by
  obtain ⟨p,hp⟩ := full
  have cv := convex_convexHull ℝ S
  rcases le_total 0 p.2 with pos|neg
  · obtain ⟨q,hq,eq⟩ := bt
    have den := add_pos_of_pos_of_nonneg (show (0:ℝ)<1 by norm_num) pos
    have z := cv.combo_interior_self_mem_interior hp (subset_convexHull ℝ S hq)
      (div_pos zero_lt_one den) (div_nonneg pos den.le)
      (by rw [← add_div,div_self den.ne'])
    refine ⟨(1/(1+p.2)) • p.1 + (p.2/(1+p.2)) • q.1,?_⟩
    change (_,1/(1+p.2)*p.2 + p.2/(1+p.2)*q.2) ∈ _ at z
    rwa [eq,show 1/(1+p.2)*p.2 + p.2/(1+p.2)*(-1) = 0 by ring] at z
  · obtain ⟨q,hq,eq⟩ := h.top
    have nz := neg_nonneg.mpr neg
    have den := add_pos_of_pos_of_nonneg (show (0:ℝ)<1 by norm_num) nz
    have z := cv.combo_interior_self_mem_interior hp (subset_convexHull ℝ S hq)
      (div_pos zero_lt_one den) (div_nonneg nz den.le)
      (by rw [← add_div,div_self den.ne'])
    refine ⟨(1/(1+ -p.2)) • p.1 + (-p.2/(1+ -p.2)) • q.1,?_⟩
    change (_,1/(1+ -p.2)*p.2 + -p.2/(1+ -p.2)*q.2) ∈ _ at z
    rwa [eq,show 1/(1+ -p.2)*p.2 + -p.2/(1+ -p.2)*1 = 0 by ring] at z

theorem Layers.section_image (h : Layers S) (bt : ∃ p ∈ S, p.2 = -1)
    (hd : 2 ≤ d) (full : (interior (convexHull ℝ S)).Nonempty)
    (hol : Disjoint (Chord.grid (Lattice d)) (interior (convexHull ℝ S)))
    (two : ∀ g : Space d →ₗ[ℝ] ℝ, g '' Lattice d = range Int.cast →
      ∃ i j : ℤ, i < j ∧ (i:ℝ) ∈ interior (g '' middle S) ∧
        (j:ℝ) ∈ interior (g '' middle S))
    (big : Big (middle S)) :
    ∃ i, 2 ≤ i ∧ i < d ∧ ∃ g : Space d →ₗ[ℝ] Space i, g '' Lattice d = Lattice i ∧
      (weight i:ℝ)*volume.real (g '' middle S) < (f 2 i:ℝ) := by
  have cv := convex_convexHull ℝ S
  obtain ⟨p,hp⟩ := h.through bt full
  refine small_image hd ?_ ?_ ?_ ?_ (h.width two) big
  · have eq : middle S = Prod.fst '' (convexHull ℝ S ∩ Prod.snd ⁻¹' {(0:ℝ)}) := by
      ext y
      refine ⟨fun hy => ⟨(y,0),⟨hy,rfl⟩,rfl⟩,?_⟩
      rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      change v = 0 at hv
      subst v
      exact hu
    rw [eq]
    exact (h.finite.isCompact_convexHull.inter_right
      (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  · exact cv.linear_preimage (LinearMap.inl ℝ (Space d) ℝ)
  · have c : Continuous (fun x : Space d => (x,(0:ℝ))) := continuous_id.prodMk continuous_const
    exact ⟨p,preimage_interior_subset_interior_preimage c hp⟩
  · apply disjoint_left.mpr
    intro y lat hy
    have he := AffineMap.lineMap_apply_one (k := ℝ) p y
    obtain ⟨s,hs,hmem⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he |>.eventually_mem
      (mem_interior_iff_mem_nhds.mp hy) |>.exists_gt
    have ho : y ∈ openSegment ℝ p (AffineMap.lineMap p y s) := by
      nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) p y, ← image_openSegment]
      exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, hs⟩, he⟩
    obtain ⟨r,q,hr,hq,total,eq⟩ := ho
    change (AffineMap.lineMap p y s,0) ∈ convexHull ℝ S at hmem
    have c := cv.combo_interior_self_mem_interior hp hmem hr hq.le total
    apply disjoint_left.mp hol (show (y,0) ∈ Chord.grid (Lattice d) from ⟨lat,0,by simp⟩)
    change (r • p + q • AffineMap.lineMap p y s, r*(0:ℝ) + q*0) ∈ _ at c
    rwa [eq,mul_zero,mul_zero,add_zero] at c

end Hollow.Half
assert_kernel_only Hollow.Half.Layers.through
assert_kernel_only Hollow.Half.Layers.section_image
#print axioms Hollow.Half.Layers.section_image
