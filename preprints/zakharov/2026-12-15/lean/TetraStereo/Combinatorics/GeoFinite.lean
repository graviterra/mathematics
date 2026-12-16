import TetraStereo.Combinatorics.GeoBoxSites
import TetraStereo.Combinatorics.GeoColumnBox
import TetraStereo.Combinatorics.GeoColumnSize

/-!
# A finite domain for the remaining solid classification

The bounds are chosen for a simple arithmetic proof. They are not
estimates of an efficient enumeration. Repeated labels are removed
only after the coordinate changes.
-/
namespace Zakharov.Slice
open Family Finset Ten
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

def siteCount (b : Fin 3 → Row (Fin m)) := (univ.image (fun i l => b l i)).card

theorem Move.siteCount_eq (M : Move) (inv : M.ok) :
    siteCount (M.rows b) = siteCount b := by
  have inj : Function.Injective M.apply := by
    intro p q h
    funext k
    exact (M.back inv k p).trans (by rw [h]; exact (M.back inv k q).symm)
  unfold siteCount
  rw [← card_image_of_injective (univ.image (fun i l => b l i)) inj,image_image]
  rfl

def Inside (b : Fin 3 → Row (Fin m)) :=
  InPlane b ∧ ∀ i, |b 2 i| ≤ 187488

def BoxTest :=
  ∀ {r : ℕ}, 9 ≤ r → r ≤ 10633 → ∀ c : Fin 3 → Row (Fin r),
    Function.Injective (fun i l => c l i) → Inside c → Full c → HollowImage c →
    ¬ Narrow c → ¬ ThreeLayers c → solved c

theorem box_test (test : BoxTest) (hf : Full b) (ho : HollowImage b)
    (count : 8 < siteCount b) (inside : Inside b) : solved b := by
  obtain ⟨r,c,I,eq,sur,fc,hc,inj,pull,card⟩ := box_sites hf ho
  apply pull
  by_cases p : Projects c
  · exact Or.inl p
  by_cases s : Narrow c ∨ ThreeLayers c
  · exact cover_three_layers fc hc s
  have bounds : Inside c := by
    constructor
    · intro j
      obtain ⟨i,rfl⟩ := sur j
      rw [eq,eq]
      exact inside.1 i
    · intro j
      obtain ⟨i,rfl⟩ := sur j
      rw [eq]
      exact inside.2 i
  obtain ⟨u,v,strong⟩ := rich_column fc bounds.1 p
  apply test _ (column_size hc strong bounds.1 inj) c inj bounds fc hc
    (fun e => s (.inl e)) (fun e => s (.inr e))
  unfold siteCount at count
  omega

theorem large_cover (test : BoxTest) (hf : Full b) (ho : HollowImage b)
    (count : 8 < siteCount b) : solved b := by
  rcases plane_or_solved hf ho count with solved|⟨M,ok,plane⟩
  · exact solved
  apply M.pull ok
  by_cases proj : Projects (M.rows b)
  · exact Or.inl proj
  have hf' := M.full ok hf
  have ho' := M.hollow ok ho
  obtain ⟨N,inv,xy,z⟩ := height_bound hf' ho' plane proj
  apply N.pull inv
  exact box_test test (N.full inv hf') (N.hollow inv ho')
    (by rw [N.siteCount_eq inv,M.siteCount_eq ok]; exact count) ⟨xy,z⟩

assert_kernel_only box_test
assert_kernel_only large_cover
end Zakharov.Slice
