import TetraStereo.Combinatorics.WideDrops
import TetraStereo.Combinatorics.WideGain
import TetraStereo.Combinatorics.GeoPlaneMiddle
import TetraStereo.Combinatorics.GeoPlaneSmallTwo

/-!
# Three values over the interior of a segment force another bounded direction
-/
namespace Zakharov.Family
open Finset Filter Specialize
open scoped Classical
variable {d n k : ℕ}

private theorem average (θ : Fin n → ℝ) (ht : ∑ i, θ i = 1)
    (j : Fin n) (u x r : Row (Fin n)) (hx : ∑ i, θ i * (x i : ℝ) = x j)
    (hr : ∑ i, θ i * (r i : ℝ) = r j) (a b c m : ℤ) (hm : m ≠ 0)
    (h : ∀ i, m*u i = a*x i+b*r i+c) :
    ∑ i, θ i * (u i : ℝ) = u j := by
  have eq (i) : (m:ℝ) * u i = (a:ℝ) * x i + (b:ℝ)*r i+c := by exact_mod_cast h i
  apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by exact_mod_cast hm)
  rw [eq j,mul_sum]
  simp only [mul_left_comm (m:ℝ) (θ _),eq,mul_add,sum_add_distrib,
    mul_left_comm (θ _) (a:ℝ),mul_left_comm (θ _) (b:ℝ),← mul_sum,← sum_mul,
    ht,one_mul,hx,hr]

theorem gain_middle (f : Family d n) (b : Fin k → Row (Fin n))
    (I : Support (Fin n)) (x r : Row (Fin n))
    (linear : ∀ l, ∃ a c : ℤ, ∀ i, I i → b l i = a*x i+c)
    {a t i j l : Fin n} (ha : I a) (ht : I t) (hi : I i) (hj : I j) (hl : I l)
    (ea : x a = 0) (et : x t = 2) (ei : x i = 1) (ej : x j = 1) (el : x l = 1)
    (hij : r i < r j) (hjl : r j < r l) :
    ∃ u, f.data I u ∧ ¬ Span (extra (layers b) r) I u := by
  let m := Fintype.card (Subtype I)
  let e : Fin m ≃ Subtype I := (Fintype.equivFin _).symm
  let g : Fin m ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype I)
  let p := e.symm ⟨i,hi⟩
  let q := e.symm ⟨j,hj⟩
  let s := e.symm ⟨l,hl⟩
  let A := e.symm ⟨a,ha⟩
  let T := e.symm ⟨t,ht⟩
  let X := fun i => x (g i)
  let R := fun i => r (g i)
  have hq : X q = 1 := by simpa [X,g,q] using ej
  have hpq : R p < R q := by simpa [R,g,p,q] using hij
  letI : Nontrivial (Fin m) := ⟨p,q,fun he => hpq.ne (by rw [he])⟩
  obtain ⟨θ,hp,hs,hx,hr⟩ := Plane.middle (x:=X) (r:=R) (a:=A) (b:=T) (k:=s)
    (by simpa [X,g,A] using ea) (by simpa [X,g,T] using et) (by simpa [X,g,p] using ei)
    hq (by simpa [X,g,s] using el) hpq (by simpa [R,g,q,s] using hjl)
  obtain ⟨v,hv,ne⟩ := (f.subfamily g).nonintegral θ hp hs
  let U (u : Fin n) := if h : I u then v (e.symm ⟨u,h⟩) else 0
  refine ⟨U,?_,?_⟩
  · apply (f.affine _ _).mpr
    refine (((f.subfamily g).affine _ _).mp hv).mono ?_
    rintro l ⟨c,a,ha⟩
    exact ⟨c,a,fun u hu => by simpa [U,hu,subfamily,g] using ha (e.symm ⟨u,hu⟩) trivial⟩
  rintro ⟨M,hM,c,hc⟩
  choose α β hβ using linear
  apply ne (v q)
  refine average θ hs q v X R (by rw [hq,Int.cast_one]; exact hx) hr
    (∑ a, c (some (some a))*α a) (c none)
    (c (some none) + ∑ a, c (some (some a))*β a) M hM ?_
  intro y
  have ey := hc (g y) (e y).property
  have arr (a) := hβ a (g y) (e y).property
  rw [show U (g y) = v y by simp [U,g,(e y).property]] at ey
  rw [ey]
  simp only [Fintype.sum_option,layers,extra,arr,mul_add,sum_add_distrib,
    sum_mul,mul_assoc,mul_one,X,R]
  ring

assert_kernel_only gain_middle
end Zakharov.Family
