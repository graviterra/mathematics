import TetraStereo.Combinatorics.GeoPlaneSlice

/-!
# Reversible integer coordinates and a normalized triangle

Once the three indicated corners occur, the one-sidedness test on the
three edges traps every other site in the same triangle.
-/
namespace Zakharov.Family.Plane
open Finset
open scoped Classical
variable {n : ℕ} {x y u v w z : Fin n → ℤ} {i j k : Fin n}

def Form (x y u : Fin n → ℤ) := ∃ a b c : ℤ, ∀ i, u i = a * x i + b * y i + c

structure Frame (x y u v : Fin n → ℤ) : Prop where
  uform : Form x y u
  vform : Form x y v
  xform : Form u v x
  yform : Form u v y

theorem Form.comp (hw : Form u v w) (hu : Form x y u) (hv : Form x y v) :
    Form x y w := by
  obtain ⟨a,b,c,h⟩ := hw
  obtain ⟨d,e,f,h'⟩ := hu
  obtain ⟨g,j,k,h''⟩ := hv
  refine ⟨a*d+b*g,a*e+b*j,a*f+b*k+c,fun i => ?_⟩
  rw [h,h',h'']
  ring

theorem Frame.trans (h : Frame x y u v) (g : Frame u v w z) : Frame x y w z :=
  ⟨g.uform.comp h.uform h.vform, g.vform.comp h.uform h.vform,
   h.xform.comp g.xform g.yform, h.yform.comp g.xform g.yform⟩

theorem Form.avg (hw : Form x y w) {θ : Fin n → ℝ} (ht : ∑ i, θ i = 1)
    {r s : ℤ} (hx : ∑ i, θ i * (x i : ℝ) = r) (hy : ∑ i, θ i * (y i : ℝ) = s) :
    ∃ t : ℤ, ∑ i, θ i * (w i : ℝ) = t := by
  obtain ⟨a,b,c,h⟩ := hw
  refine ⟨a*r+b*s+c,?_⟩
  simp only [h,Int.cast_add,Int.cast_mul,mul_add,sum_add_distrib,
    mul_left_comm (θ _) (a:ℝ),mul_left_comm (θ _) (b:ℝ),← mul_sum,← sum_mul,
    ht,one_mul,hx,hy]

theorem Hollow.change (h : Hollow x y) (hx : Form u v x) (hy : Form u v y) :
    Hollow u v := by
  intro θ hp ht r s hr hs
  obtain ⟨a,ha⟩ := hx.avg ht hr hs
  obtain ⟨b,hb⟩ := hy.avg ht hr hs
  exact h θ hp ht a b ha hb

def Triangle (x y : Fin n → ℤ) :=
  (∀ t, 0 ≤ x t ∧ 0 ≤ y t ∧ x t + y t ≤ 2) ∧
  (∃ i, x i = 0 ∧ y i = 0) ∧ (∃ j, x j = 2 ∧ y j = 0) ∧ (∃ k, x k = 0 ∧ y k = 2)

theorem triangle (h : Hollow x y)
    (hi : x i = 0) (hiy : y i = 0) (hj : x j = 2) (hjy : y j = 0)
    (hk : x k = 0) (hky : y k = 2) : Triangle x y := by
  have hs : Hollow y x :=
    h.change ⟨0,1,0,by intro t; ring⟩ ⟨1,0,0,by intro t; ring⟩
  let z := fun t => 2 - x t - y t
  have hz : Hollow x z :=
    h.change ⟨1,0,0,by intro t; ring⟩ ⟨-1,-1,2,by intro t; unfold z; ring⟩
  refine ⟨?_,⟨i,hi,hiy⟩,⟨j,hj,hjy⟩,⟨k,hk,hky⟩⟩
  intro t
  have ht := one_side hz hk (by simp [z,hk,hky]) hj.ge (by simp [z,hj,hjy])
    (k:=i) (by simp [z,hi,hiy]) t
  unfold z at ht
  exact ⟨one_side hs hiy hi hky.ge hk (k:=j) (by omega) t,
    one_side h hi hiy hj.ge hjy (k:=k) (by omega) t,by omega⟩

theorem shear (h : Hollow x y)
    (hi : x i = 0) (hiy : y i = 0) (hj : 2 ≤ x j) (hjy : y j = 0)
    (hk : 2 ≤ y k) : ∃ u, Frame x y u y ∧ Triangle u y := by
  obtain ⟨hj',hk',q,hq⟩ := short h hi hiy hj hjy hk
  let u := fun t => x t - q*y t
  have fr : Frame x y u y :=
    ⟨⟨1,-q,0,by intro t; unfold u; ring⟩,⟨0,1,0,by intro t; ring⟩,
      ⟨1,q,0,by intro t; unfold u; ring⟩,⟨0,1,0,by intro t; ring⟩⟩
  refine ⟨u,fr,triangle (h.change fr.xform fr.yform) ?_ hiy ?_ hjy ?_ hk'⟩
  · simp [u,hi,hiy]
  · simp [u,hj',hjy]
  · simp [u,hq,hk',mul_comm]

assert_kernel_only Frame.trans
assert_kernel_only Hollow.change
assert_kernel_only triangle
assert_kernel_only shear
end Zakharov.Family.Plane
