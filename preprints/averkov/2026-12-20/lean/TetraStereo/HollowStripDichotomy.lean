import TetraStereo.HollowStripLift

/-! A rank-two projected interior lattice point gives an interior
integer in the corresponding interval of the central section. -/
open Set MeasureTheory
noncomputable section
namespace Hollow.Strip
open Diameter Half

variable {d : ℕ} {S : Set (Space d × ℝ)}

def RankTwo (S : Set (Space d × ℝ)) : Prop :=
  ∀ G : (Space d × ℝ) →ₗ[ℝ] Space 2,
    G '' Chord.grid (Lattice d) = Lattice 2 →
    ∃ p ∈ Lattice 2, p ∈ interior (G '' convexHull ℝ S)

theorem one (h : Layers S) (bt : ∃ p ∈ S, p.2 = -1) (rt : RankTwo S)
    (g : Space d →ₗ[ℝ] ℝ) (hg : g '' Lattice d = range Int.cast) :
    ∃ i : ℤ, (i:ℝ) ∈ interior (g '' middle S) := by
  let u : Space d →ₗ[ℝ] Space 1 := LinearMap.pi (fun _ => g)
  have gl : u '' Lattice d = Lattice 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p,hp,rfl⟩
      have m : g p ∈ range Int.cast := hg ▸ mem_image_of_mem _ hp
      obtain ⟨k,hk⟩ := m
      exact ⟨fun _ => k,funext fun _ => hk⟩
    · rintro _ ⟨z,rfl⟩
      have m : (z 0 : ℝ) ∈ g '' Lattice d := by rw [hg];exact ⟨_,rfl⟩
      obtain ⟨p,hp,hg⟩ := m
      refine ⟨p,hp,funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact hg
  let e := Diameter.join 1
  let B := retain u '' convexHull ℝ S
  have gr : e.toLinearMap.comp (retain u) '' Chord.grid (Lattice d) = Lattice 2 := by
    change (fun x => e (retain u x)) '' _ = _
    rw [← image_image,retain_grid gl]
    exact join_grid_image 1
  obtain ⟨p,hp,pi⟩ := rt _ gr
  have inter : e '' interior B = interior (e.toLinearMap.comp (retain u) '' convexHull ℝ S) := by
    rw [show e '' interior B = interior (e '' B) from
      e.toContinuousLinearEquiv.toHomeomorph.image_interior B]
    unfold B
    rw [image_image]
    rfl
  rw [← inter] at pi
  obtain ⟨⟨x,t⟩,hx,rfl⟩ := pi
  obtain ⟨⟨z,hz⟩,k,hk⟩ := (join_grid _).mp hp
  change t = (k:ℝ) at hk
  have le : t ∈ interior (Prod.snd '' B) :=
    isOpenMap_snd.image_interior_subset B ⟨_,hx,rfl⟩
  have eb : Prod.snd '' B = Icc (-1:ℝ) 1 := by
    unfold B
    rw [image_image]
    exact ends h bt
  rw [eb,interior_Icc,hk] at le
  have kn : -1 < k := by exact_mod_cast le.1
  have kp : k < 1 := by exact_mod_cast le.2
  have tz : t = 0 := by rw [hk,show k = 0 by omega,Int.cast_zero]
  rw [tz] at hx
  let l := fun y : ℝ => ((fun _ : Fin 1 => y),(0:ℝ))
  have lc : Continuous l := by unfold l;fun_prop
  have sub : l ⁻¹' B ⊆ g '' middle S := by
    rintro y ⟨⟨p,r⟩,hp,eq⟩
    change (u p,r) = ((fun _ => y),0) at eq
    obtain ⟨a,rfl⟩ := Prod.mk.inj eq
    exact ⟨p,hp,congrFun a 0⟩
  refine ⟨z 0,interior_mono sub (preimage_interior_subset_interior_preimage lc ?_)⟩
  change l (z 0) ∈ interior B
  have ex : l (z 0) = (x,0) := by
    refine Prod.ext (funext fun i => ?_) rfl
    rw [Subsingleton.elim i 0]
    exact congrFun hz 0
  rwa [ex]

theorem dichotomy (h : Layers S) (bt : ∃ p ∈ S, p.2 = -1)
    (hd : 2 ≤ d) (full : (interior (convexHull ℝ S)).Nonempty)
    (hol : Disjoint (Chord.grid (Lattice d)) (interior (convexHull ℝ S)))
    (rt : RankTwo S)
    (big : (f 1 d:ℝ)^2 ≤ ((d+1).factorial:ℝ)*volume.real (convexHull ℝ S)) :
    (∃ g : Space d →ₗ[ℝ] ℝ, g '' Lattice d = range Int.cast ∧
      ∃! i : ℤ, (i:ℝ) ∈ interior (g '' middle S)) ∨
    ∃ k, 3 ≤ k ∧ k < d+1 ∧ ∃ G : (Space d × ℝ) →ₗ[ℝ] Space k,
      G '' Chord.grid (Lattice d) = Lattice k ∧
      (k.factorial:ℝ)*volume.real (G '' convexHull ℝ S) < (f 1 k:ℝ) := by
  apply or_iff_not_imp_left.mpr
  intro no
  refine small h bt hd full hol (fun g hg => ?_) big
  obtain ⟨i,hi⟩ := one h bt rt g hg
  by_contra! bad
  refine no ⟨g,hg,i,hi,fun j hj => ?_⟩
  rcases lt_trichotomy j i with lt|eq|gt
  · exact (bad j i lt hj hi).elim
  · exact eq
  · exact (bad i j gt hi hj).elim

end Hollow.Strip
assert_kernel_only Hollow.Strip.one
assert_kernel_only Hollow.Strip.dichotomy
#print axioms Hollow.Strip.dichotomy
