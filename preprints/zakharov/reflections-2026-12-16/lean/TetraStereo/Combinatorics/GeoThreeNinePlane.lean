import TetraStereo.Combinatorics.GeoThreeNinePlaneSums

/-!
# The sum of every global row on a planar nine is divisible by three

The same three corners work for every bounded row. The third coordinate
of the simultaneous lift is shared across the entire configuration.
-/
namespace Zakharov.Family
open Finset Plane NinePlane
open scoped Classical
variable {n : ℕ}

theorem plane_corner_sum (f : Family 3 n) (b : Fin 2 → Row (Fin n))
    (h : ∀ i, f.Global (b i)) (free : f.Free b) (ho : HollowImage b) (hn : n = 9) :
    ∃ i j k : Fin n, ∀ r, f.Global r → ∑ t, r t = 3*(r i+r j+r k) := by
  obtain ⟨x,y,fr,ht,hc⟩ := counts f b h free ho hn
  obtain ⟨i,hi⟩ := card_eq_one.mp hc.A
  obtain ⟨j,hj⟩ := card_eq_one.mp hc.B
  obtain ⟨k,hk⟩ := card_eq_one.mp hc.C
  obtain ⟨z,hz⟩ := f.lift_one b h free
  have unit := glue f.obstruction hz.covers
  refine ⟨i,j,k,fun r hr => ?_⟩
  have gen := hz (fun _ => True) (fun _ _ => trivial) r hr
  have eq := paired fr unit gen ht hc
  unfold siteSum at eq
  rwa [hi,hj,hk,sum_singleton,sum_singleton,sum_singleton] at eq

theorem plane_nine (f : Family 3 9) (b : Fin 2 → Row (Fin 9))
    (h : ∀ i, f.Global (b i)) (free : f.Free b) (ho : HollowImage b)
    (r : Row (Fin 9)) (hr : f.Global r) : (3:ℤ) ∣ ∑ i, r i := by
  obtain ⟨i,j,k,he⟩ := f.plane_corner_sum b h free ho rfl
  exact ⟨r i + r j + r k,he r hr⟩

assert_kernel_only plane_corner_sum
assert_kernel_only plane_nine
end Zakharov.Family
