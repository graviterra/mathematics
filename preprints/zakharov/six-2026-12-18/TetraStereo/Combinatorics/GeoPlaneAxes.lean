import TetraStereo.Combinatorics.GeoPlaneFrame

/-!
# Producing a long horizontal segment by parity and Bézout
-/
namespace Zakharov.Family.Plane
open Finset
open scoped Classical
variable {n : ℕ} {x y u v : Fin n → ℤ} {i j : Fin n}

def Wide (x y : Fin n → ℤ) :=
  ∀ a c : ℤ, a ≠ 0 ∨ c ≠ 0 → ∀ p q : ℤ, ¬∀ i, a*x i+c*y i = p ∨ a*x i+c*y i = q

def Deep (y : Fin n → ℤ) := ∀ p q : ℤ, ¬ ∀ i, y i = p ∨ y i = q

theorem pair (b : Fin 2 → Row (Fin n))
    (count : 4 < (univ.image (fun i l => b l i)).card) :
    ∃ i j : Fin n, (b 0 j - b 0 i ≠ 0 ∨ b 1 j - b 1 i ≠ 0) ∧
      2 ∣ b 0 j - b 0 i ∧ 2 ∣ b 1 j - b 1 i := by
  have hc : (univ : Finset (Fin 2 → Fin 2)).card <
      (univ.image (fun i l => b l i)).card := by simpa [Fintype.card_fun] using count
  obtain ⟨s,hs,t,ht,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=@parity 2) hc
    (fun z _ => by simp)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  have h0 := congrArg Fin.val (congrFun he 0)
  have h1 := congrArg Fin.val (congrFun he 1)
  simp only [parity] at h0 h1
  refine ⟨i,j,?_,by omega,by omega⟩
  by_contra! e
  apply hne
  funext k
  fin_cases k
  · exact (sub_eq_zero.mp e.1).symm
  · exact (sub_eq_zero.mp e.2).symm

theorem prim {x y : ℤ} (ne : x ≠ 0 ∨ y ≠ 0) (hx : 2 ∣ x) (hy : 2 ∣ y) :
    ∃ a b u v m : ℤ, a*u+b*v = 1 ∧ x = m*u ∧ y = m*v ∧ 2 ≤ m := by
  let m : ℤ := x.gcd y
  let a := x.gcdA y
  let b := x.gcdB y
  have he : m = x*a + y*b := Int.gcd_eq_gcd_ab x y
  have hp : 0 ≤ m := by unfold m; positivity
  obtain ⟨u,hu⟩ : m ∣ x := Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ : m ∣ y := Int.gcd_dvd_right x y
  have hm : m ≠ 0 := by
    intro eq
    simp [eq] at hu hv
    exact ne.elim (· hu) (· hv)
  have hd : 2 ∣ m := he ▸ dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
  refine ⟨a,b,u,v,m,?_,hu,hv,by omega⟩
  apply mul_left_cancel₀ hm
  calc
    m * (a*u+b*v) = m*u*a + m*v*b := by ring
    _ = m * 1 := by rw [← hu,← hv,← he,mul_one]

theorem axes (wide : Wide x y)
    (ne : x j - x i ≠ 0 ∨ y j - y i ≠ 0)
    (hx : 2 ∣ x j - x i) (hy : 2 ∣ y j - y i) :
    ∃ u v, Frame x y u v ∧ u i = 0 ∧ v i = 0 ∧ 2 ≤ u j ∧ v j = 0 ∧ Deep v := by
  obtain ⟨a,b,c,d,m,det,hc,hd,hm⟩ := prim ne hx hy
  let u := fun t => a*(x t - x i) + b*(y t - y i)
  let v := fun t => -d*(x t - x i) + c*(y t - y i)
  refine ⟨u,v,⟨⟨a,b,-a*x i-b*y i,fun t => by unfold u; ring⟩,
    ⟨-d,c,d*x i-c*y i,fun t => by unfold v; ring⟩,
    ⟨c,-b,x i,?_⟩,⟨d,a,y i,?_⟩⟩,by simp [u],by simp [v],?_,?_,?_⟩
  · intro t
    unfold u v
    linear_combination (x i - x t) * det
  · intro t
    unfold u v
    linear_combination (y i - y t) * det
  · have e : u j = m := by
      unfold u
      rw [hc,hd]
      linear_combination m * det
    rwa [e]
  · unfold v
    rw [hc,hd]
    ring
  · intro p q hp
    have hne : -d ≠ 0 ∨ c ≠ 0 := by
      by_contra! h
      simp [neg_eq_zero.mp h.1,h.2] at det
    apply wide (-d) c hne (p + (-d*x i+c*y i)) (q + (-d*x i+c*y i))
    intro t
    have e : -d*x t + c*y t = v t + (-d*x i+c*y i) := by unfold v; ring
    rw [e]
    exact (hp t).imp (fun h => by rw [h]) (fun h => by rw [h])

assert_kernel_only pair
assert_kernel_only axes
end Zakharov.Family.Plane
