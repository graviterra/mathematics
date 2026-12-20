import TetraStereo.HollowStripVolume

/-! A strictly small kernel image lifts to a strictly small lattice
projection retaining the interval coordinate. -/
open Set MeasureTheory
noncomputable section
namespace Hollow.Strip
open Diameter Half

variable {d i : ℕ} {S : Set (Space d × ℝ)}

def retain (g : Space d →ₗ[ℝ] Space i) :
    (Space d × ℝ) →ₗ[ℝ] (Space i × ℝ) :=
  (g.comp (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)

theorem retain_grid {g : Space d →ₗ[ℝ] Space i} (hg : g '' Lattice d = Lattice i) :
    retain g '' Chord.grid (Lattice d) = Chord.grid (Lattice i) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p,⟨hp,h⟩,rfl⟩
    exact ⟨hg ▸ mem_image_of_mem g hp,h⟩
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    rw [← hg] at hx
    obtain ⟨y,hy,eq⟩ := hx
    exact ⟨(y,t),⟨hy,ht⟩,Prod.ext eq rfl⟩

theorem retain_middle (g : Space d →ₗ[ℝ] Space i) (S : Set (Space d × ℝ)) :
    {x : Space i | (x,0) ∈ retain g '' convexHull ℝ S} = g '' middle S := by
  ext x
  constructor
  · rintro ⟨⟨y,t⟩,hy,eq⟩
    change (g y,t) = (x,0) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(y,0),hy,rfl⟩

theorem ends (h : Layers S) (bt : ∃ p ∈ S, p.2 = -1) :
    Prod.snd '' convexHull ℝ S = Icc (-1:ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · have sub : S ⊆ (LinearMap.snd ℝ (Space d) ℝ) ⁻¹' Icc (-1:ℝ) 1 := h.height
    rintro _ ⟨x,hx,rfl⟩
    exact convexHull_min sub ((convex_Icc _ _).linear_preimage _) hx
  · obtain ⟨x,hx,eq⟩ := bt
    obtain ⟨y,hy,ey⟩ := h.top
    have c : Convex ℝ (Prod.snd '' convexHull ℝ S) :=
      (convex_convexHull ℝ S).linear_image (LinearMap.snd ℝ _ _)
    exact c.ordConnected.out ⟨x,subset_convexHull ℝ S hx,eq⟩ ⟨y,subset_convexHull ℝ S hy,ey⟩

theorem retained_bound (h : Layers S) (bt : ∃ p ∈ S, p.2 = -1)
    (g : Space d →ₗ[ℝ] Space i) :
    ((i+1).factorial:ℝ)*volume.real (retain g '' convexHull ℝ S) ≤
      (Half.weight i:ℝ)*volume.real (g '' middle S) := by
  rw [← retain_middle]
  refine reverse (h.finite.isCompact_convexHull.image (retain g).continuous_of_finiteDimensional)
    ((convex_convexHull ℝ S).linear_image _) ?_
  rw [image_image]
  exact ends h bt

theorem join_mass (B : Set (Space i × ℝ)) :
    volume.real (Diameter.join i '' B) = volume.real B := by
  let e := LinearEquiv.refl ℝ (Space (i+1))
  have z : Diameter.Integral e := fun _ => Iff.rfl
  have x := adapted_mass z (Diameter.join i '' B)
  rw [image_image,show (fun p => adapted e (Diameter.join i p)) = id from
    funext (LinearEquiv.symm_apply_apply _),image_id] at x
  exact congrArg ENNReal.toReal x.symm

theorem join_grid_image (i : ℕ) :
    Diameter.join i '' Chord.grid (Lattice i) = Diameter.Lattice (i+1) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p,hp,rfl⟩
    exact (join_grid p).mpr hp
  · intro x hx
    obtain ⟨y,rfl⟩ := (Diameter.join i).surjective x
    exact ⟨y,(join_grid y).mp hx,rfl⟩

theorem shift (i : ℕ) : f 2 i = f 1 (i+1) := by
  rw [Nat.add_comm]
  exact compose 1 1 i

/-- The conclusion in dimensions d+1 ≥ 3. Both the volume threshold
and the image target use ordinary measure times the dimension factorial. -/
theorem small (h : Layers S) (bt : ∃ p ∈ S, p.2 = -1)
    (hd : 2 ≤ d) (full : (interior (convexHull ℝ S)).Nonempty)
    (hol : Disjoint (Chord.grid (Lattice d)) (interior (convexHull ℝ S)))
    (two : ∀ g : Space d →ₗ[ℝ] ℝ, g '' Lattice d = range Int.cast →
      ∃ i j : ℤ, i < j ∧ (i:ℝ) ∈ interior (g '' middle S) ∧
        (j:ℝ) ∈ interior (g '' middle S))
    (big : (f 1 d:ℝ)^2 ≤ ((d+1).factorial:ℝ)*volume.real (convexHull ℝ S)) :
    ∃ k, 3 ≤ k ∧ k < d+1 ∧ ∃ G : (Space d × ℝ) →ₗ[ℝ] Space k,
      G '' Chord.grid (Lattice d) = Lattice k ∧
      (k.factorial:ℝ)*volume.real (G '' convexHull ℝ S) < (f 1 k:ℝ) := by
  have mid : Big (middle S) := by
    unfold Big
    rw [shift,Nat.sub_add_cancel (by omega)]
    exact big.trans (reverse h.finite.isCompact_convexHull (convex_convexHull ℝ S) (ends h bt))
  obtain ⟨i,lo,hi,g,hg,small⟩ := h.section_image bt hd full hol two mid
  refine ⟨i+1,by omega,by omega,(Diameter.join i).toLinearMap.comp (retain g),?_,?_⟩
  · change (fun p => Diameter.join i (retain g p)) '' _ = _
    rw [← image_image,retain_grid hg,join_grid_image]
  · change _ * volume.real ((fun p => Diameter.join i (retain g p)) '' _) < _
    rw [← image_image,join_mass,← shift]
    exact (retained_bound h bt g).trans_lt small

end Hollow.Strip
assert_kernel_only Hollow.Strip.retain_grid
assert_kernel_only Hollow.Strip.retain_middle
assert_kernel_only Hollow.Strip.ends
assert_kernel_only Hollow.Strip.retained_bound
assert_kernel_only Hollow.Strip.join_mass
assert_kernel_only Hollow.Strip.join_grid_image
assert_kernel_only Hollow.Strip.shift
assert_kernel_only Hollow.Strip.small
#print axioms Hollow.Strip.small
