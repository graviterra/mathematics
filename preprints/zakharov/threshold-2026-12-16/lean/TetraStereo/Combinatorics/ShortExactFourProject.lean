import TetraStereo.Combinatorics.ShortExactFourTickets

/-!
# The hollow polygon case with one free coordinate (after SmallSpatialProject)

On fixing one or two independent linear coordinates, eliminate as many
parameters from the chart. The resulting population bounds use only the
counts on flats. No regularity of the field of the source model enters.
-/
namespace Zakharov.Transport.Four
open Last Finset Family Family.Plane
open scoped Classical

variable {n d : ℕ}

theorem cut {v : Fin (d+1) → Row (Fin n)} {S : Finset (Fin n)}
    {a : Fin (d+1) → ℤ} {q : ℤ} (e : ∀ i ∈ S, ∑ j, a j * v j i = q)
    {k : Fin (d+1)} (ne : a k ≠ 0) {r : Row (Fin n)}
    (h : Generated (fun i j => v j i) (fun i => i ∈ S) r) :
    Generated (fun i j => v (k.succAbove j) i) (fun i => i ∈ S) r := by
  obtain ⟨m,c,hm,u,hu⟩ := h
  refine ⟨a k * m,a k * c + u k * q,mul_ne_zero ne hm,
    fun j => a k * u (k.succAbove j) - u k * a (k.succAbove j),?_⟩
  intro i hi
  rw [mul_assoc,hu i hi,← e i hi,Fin.sum_univ_succAbove _ k,Fin.sum_univ_succAbove
    (fun j => a j * v j i) k]
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  ring

variable {b : Fin 3 → Row (Fin n)} {z : Fin 2 → Row (Fin n)}

theorem raw (j : Fin 3) (S : Finset (Fin n)) :
    Generated (fun i l => b l i) (fun i => i ∈ S) (b j) :=
  ⟨1,0,one_ne_zero,fun l => if l = j then 1 else 0,fun i _ => by simp⟩

private theorem layer (hg : Cuts b)
    (e : ∀ j, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, z j i = c + ∑ l, a l * b l i)
    {r : Row (Fin n)} (h : Form (z 0) (z 1) r) {i j : Fin n} (hne : r i ≠ r j)
    (q : ℤ) : #(univ.filter fun i => r i = q) ≤ L 3 := by
  obtain ⟨c,a,ha⟩ := e 0
  obtain ⟨s,w,hw⟩ := e 1
  obtain ⟨u,v,t,hr⟩ := h
  let A := fun l => u*a l + v*w l
  have val (k) : r k = u*c + v*s + t + ∑ l, A l * b l k := by
    rw [hr,ha,hw]
    simp only [A,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    ring
  obtain ⟨l,hl⟩ : ∃ l, A l ≠ 0 := by
    by_contra! all
    apply hne
    simp [val,all]
  let S := univ.filter fun i => r i = q
  have eq (k) (hk : k ∈ S) : ∑ l, A l * b l k = q - (u*c + v*s + t) := by
    have he := (mem_filter.mp hk).2
    rw [val] at he
    omega
  exact hg (r:=2) le_rfl S (fun j => b (l.succAbove j)) (fun j => cut eq hl (raw j S))

theorem point_rows (hg : Cuts b) (hf : Full z)
    (e : ∀ j, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, z j i = c + ∑ l, a l * b l i)
    (S : Finset (Fin n)) (q : Fin 2 → ℤ)
    (hz : ∀ i ∈ S, ∀ j, z j i = q j) : S.card ≤ 4 := by
  obtain ⟨c,a,ha⟩ := e 0
  obtain ⟨s,w,hw⟩ := e 1
  obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h
    have bad := (hf (-c) ![1,0] (by intro i; simp [Fin.sum_univ_two,ha,h])).2 0
    exact one_ne_zero bad
  let D := fun l => a k * w l - w k * a l
  have coeff (i) : a k * (z 1 i - s) - w k * (z 0 i - c) = ∑ l, D l * b l i := by
    rw [ha,hw]
    simp only [D,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    ring
  obtain ⟨m,hm⟩ : ∃ m, D (k.succAbove m) ≠ 0 := by
    by_contra! h
    apply hk
    apply (hf (w k * c - a k * s) ![-w k,a k] _).2 1
    intro i
    have hc := coeff i
    rw [Fin.sum_univ_succAbove _ k] at hc
    have h0 : D k = 0 := by simp [D,mul_comm]
    simp only [h,h0,zero_mul,sum_const_zero,add_zero] at hc
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination hc
  have eq (i) (hi : i ∈ S) : ∑ l, a l * b l i = q 0 - c := by
    have := ha i
    rw [hz i hi] at this
    omega
  have eq' (i) (hi : i ∈ S) : ∑ l, D (k.succAbove l) * b (k.succAbove l) i =
      a k * (q 1 - s) - w k * (q 0 - c) := by
    have hc := coeff i
    rw [Fin.sum_univ_succAbove _ k,hz i hi,hz i hi] at hc
    have h0 : D k = 0 := by simp [D,mul_comm]
    simpa only [h0,zero_mul,zero_add] using hc.symm
  rw [← L_two]
  exact hg (r:=1) (by decide) S (fun j => b (k.succAbove (m.succAbove j)))
    (fun j => cut (v:=fun l => b (k.succAbove l)) (a:=fun l => D (k.succAbove l))
      eq' hm (cut eq hk (raw j S)))

theorem wide_projection (hg : Cuts b) (hf : Full z)
    (e : ∀ j, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, z j i = c + ∑ l, a l * b l i)
    (hd : 2 * L 3 < n) : Wide (z 0) (z 1) := by
  intro a c nz s u hv
  let r : Row (Fin n) := fun i => a*z 0 i+c*z 1 i
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, r i ≠ r j := by
    by_contra! he
    have lo := (hf (-(r i)) ![a,c] fun j => by
      rw [he j]
      simp only [r,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_cancel]).2
    exact nz.elim (fun hn => hn (lo 0)) (fun hn => hn (lo 1))
  have sub : univ ⊆ (univ.filter fun i => r i = s) ∪ (univ.filter fun i => r i = u) := by
    intro l _
    simpa only [mem_union,mem_filter,mem_univ,true_and] using hv l
  have small := layer hg e (r:=r) ⟨a,c,0,fun _ => (add_zero _).symm⟩ hj
  have le := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add (small s) (small u))
  rw [card_univ,Fintype.card_fin] at le
  omega

/-- The projection must cover the doubled triangle. Each side has at
most nine labels and each midpoint has at most four. -/
theorem project_bound (_hb : Full b) (hg : Cuts b) (hc : Projects b)
    (hd : 2 * L 3 < n) (hn : 20 < n) : 2*n ≤ 3*L 3 + 12 := by
  obtain ⟨z,hf,ho,e⟩ := hc
  have fiber := point_rows hg hf e
  have count : 4 < #(univ.image fun i l => z l i) := by
    have le := card_le_mul_card_image (f:=fun i l => z l i) univ 4 fun q _ =>
      fiber _ q fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨x,y,fr,tri,_⟩ := classify z ho count (wide_projection hg hf e hd)
  have pop_le (u v : ℤ) : pop x y u v ≤ 4 := by
    obtain ⟨a,c,r,hr⟩ := fr.xform
    obtain ⟨w,g,s,hs⟩ := fr.yform
    apply fiber _ ![a*u+c*v+r,w*u+g*v+s]
    intro i hi l
    obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
    fin_cases l
    · change z 0 i = a*u+c*v+r
      rw [hr,hx,hy]
    · change z 1 i = w*u+g*v+s
      rw [hs,hx,hy]
  have hxy : Form (z 0) (z 1) (fun i => x i+y i) :=
    Form.comp (u:=x) (v:=y) ⟨1,1,0,by simp⟩ fr.uform fr.vform
  obtain ⟨i,ix,iy⟩ := tri.2.1
  obtain ⟨j,jx,jy⟩ := tri.2.2.1
  obtain ⟨l,lx,ly⟩ := tri.2.2.2
  have ma : pop x y 0 2 + pop x y 2 0 + pop x y 1 1 =
      (univ.filter fun i => x i+y i=2).card :=
    side_total (fun i => by have := tri.1 i; omega) (by decide)
  have mb : pop x y 0 0 + pop x y 0 2 + pop x y 0 1 =
      (univ.filter fun i => x i=0).card :=
    side_total (fun i => by have := tri.1 i; omega) (by decide)
  have mc : pop x y 0 0 + pop x y 2 0 + pop x y 1 0 =
      (univ.filter fun i => y i=0).card :=
    side_total (fun i => by have := tri.1 i; omega) (by decide)
  have := ma.trans_le (layer hg e hxy (i:=i) (j:=j) (by omega) 2)
  have := mb.trans_le (layer hg e fr.uform (i:=i) (j:=j) (by omega) 0)
  have := mc.trans_le (layer hg e fr.vform (i:=i) (j:=l) (by omega) 0)
  have := pop_le 1 0
  have := pop_le 0 1
  have := pop_le 1 1
  have := tri.total
  omega

assert_kernel_only project_bound
end Zakharov.Transport.Four
