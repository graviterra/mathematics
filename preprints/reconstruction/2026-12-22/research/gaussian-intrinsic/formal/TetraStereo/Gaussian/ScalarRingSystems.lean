import TetraStereo.Gaussian.ScalarCoefficients
import TetraStereo.Gaussian.ShearDyadicHomogeneity

/-!
# Graviterra — simultaneous conjugacy of arbitrary lists

Conjugacy fixing the old predicates is conjugacy by a unit of their
preserver ring. An embedding carrying this subring onto the other one
therefore tests all intertwining equations at once. The two lists
may be infinite and their members need not themselves be preservers.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Function Hat Gaussian ScalarTerms ScalarTable
variable {S : Hat.System} [Module ℚ (Space S)] {D E : Old (Space S)} {K : Type}

def SameList (D : Old (Space S)) (X Y : K → End S) : Prop :=
  ∃ g : Space S ≃ₗ[ℚ] Space S, (∀ i x, g (X i x) = Y i (g x)) ∧
    ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, D.has P →
      ∀ v, v ∈ P ↔ g ∘ v ∈ P

def Together {R : Type} [Ring R] (A : Subring R) (X Y : K → R) : Prop :=
  ∃ g ∈ A, ∃ h ∈ A, g*h = 1 ∧ h*g = 1 ∧ ∀ i, g*X i = Y i*g

theorem list_iff (hd : InAmbient (ambient S) D) (X Y : K → End S) :
    SameList D X Y ↔ Together (endRing hd) X Y := by
  constructor
  · rintro ⟨g,eq,k⟩
    refine ⟨g.toLinearMap,?_,g.symm.toLinearMap,?_,?_,?_,fun i => LinearMap.ext (eq i)⟩
    · exact fun {_} [_] {_} hp v => (k hp v).mp
    · intro J _ P hp v hv
      apply (k hp (g.symm ∘ v)).mpr
      rwa [show g ∘ (g.symm ∘ v) = v from funext fun _ => g.apply_symm_apply _]
    · exact LinearMap.ext (fun x => g.apply_symm_apply x)
    exact LinearMap.ext (fun x => g.symm_apply_apply x)
  rintro ⟨g,kg,h,kh,gh,hg,e⟩
  refine ⟨LinearEquiv.ofLinear g h gh hg,fun i => DFunLike.congr_fun (e i),?_⟩
  intro J _ P hp v
  refine ⟨kg hp v,fun t => ?_⟩
  have a := kh hp (g ∘ v) t
  rwa [show h ∘ g ∘ v = v from funext fun _ => DFunLike.congr_fun hg _] at a

theorem together_iff {R : Type} [Ring R] (A : Subring R) (Φ : R →+* R)
    (inj : Injective Φ) (X Y : K → R) :
    Together A X Y ↔ Together (A.map Φ) (Φ ∘ X) (Φ ∘ Y) := by
  constructor
  · rintro ⟨g,hg,h,hh,a,b,t⟩
    refine ⟨Φ g,Subring.mem_map.mpr ⟨g,hg,rfl⟩,Φ h,Subring.mem_map.mpr ⟨h,hh,rfl⟩,
      ?_,?_,fun i => ?_⟩
    · rw [← map_mul,a,map_one]
    · rw [← map_mul,b,map_one]
    rw [comp_apply,comp_apply,← map_mul,← map_mul,t]
  rintro ⟨g,hg,h,hh,a,b,t⟩
  obtain ⟨g,ga,rfl⟩ := Subring.mem_map.mp hg
  obtain ⟨h,ha,rfl⟩ := Subring.mem_map.mp hh
  refine ⟨g,ga,h,ha,inj ?_,inj ?_,fun i => inj ?_⟩
  · rw [map_mul,map_one,a]
  · rw [map_mul,map_one,b]
  rw [map_mul,map_mul]
  exact t i

theorem simultaneous (hd : InAmbient (ambient S) D) (he : InAmbient (ambient S) E)
    (Φ : End S →+* End S) (inj : Injective Φ) (h : (endRing hd).map Φ = endRing he)
    (X Y : K → End S) :
    SameList D X Y ↔ SameList E (Φ ∘ X) (Φ ∘ Y) := by
  rw [list_iff hd,list_iff he,← h]
  exact together_iff _ _ inj _ _

theorem one_list (D : Old (Space S)) (X Y : Space S →+ Space S) :
    SameList D (fun _ : Unit => asLinear X) (fun _ => asLinear Y) ↔ SameOldOrbit D X Y := by
  constructor
  · rintro ⟨g,h,k⟩
    exact ⟨g,h (),k⟩
  rintro ⟨g,h,k⟩
  exact ⟨g,fun _ => h,k⟩

#print axioms list_iff
#print axioms together_iff
#print axioms simultaneous
#print axioms one_list

end Graviterra.Reconstruction
end
