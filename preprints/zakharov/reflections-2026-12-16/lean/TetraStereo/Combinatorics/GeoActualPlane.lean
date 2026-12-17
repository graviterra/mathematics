import TetraStereo.Combinatorics.GeoActualFit
import TetraStereo.Combinatorics.GeoProjectFour
import TetraStereo.Combinatorics.GeoClassSimplex

/-!
# Cardinality and affine rank on the actual tetrahedral facets

Each row of weights is the population vector on an honest level set.
Two coordinates generate the restrictions of all three base rows.
-/

namespace Zakharov.Family.Tetra
open Finset Face
open scoped Classical

variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {a b c d : I}

private def atom (q : Site) (a b c d : I) : ℕ :=
  (if q = vertex a then 1 else 0) + (if q = along a b then 1 else 0) +
  (if q = along b a then 1 else 0) + (if q = vertex b then 1 else 0) +
  (if q = along a c then 1 else 0) + (if q = center d then 1 else 0) +
  (if q = along b c then 1 else 0) + (if q = along c a then 1 else 0) +
  (if q = along c b then 1 else 0) + (if q = vertex c then 1 else 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem atom_eq (q : Site) (ht : ∑ j, (q j).val = 3) (hd : Distinct a b c d) :
    atom q a b c d = if q d = 0 then 1 else 0 := by
  have cert : ∀ w x y z : Fin 4, w.val+x.val+y.val+z.val = 3 →
      ∀ a b c d : I, Distinct a b c d →
      atom ![w,x,y,z] a b c d = if ![w,x,y,z] d = 0 then 1 else 0 := by
    decide +kernel
  have eq : ![q 0,q 1,q 2,q 3] = q := by funext i; fin_cases i <;> rfl
  have hh := cert (q 0) (q 1) (q 2) (q 3)
    (by simpa [Fin.sum_univ_succ,add_assoc] using ht) a b c d hd
  rwa [eq] at hh

theorem face_mass (P : Tetra B) (hd : Distinct a b c d) :
    (P.counts.face a b c d).mass = mass (facet P.c d) := by
  unfold facet
  rw [mass_filter]
  simpa only [counts,Chart.face,Facet.mass,weight,labels,atom,sum_add_distrib,
    sum_boole,Nat.cast_id] using
    sum_congr (s₁:=univ) rfl (fun i _ => atom_eq (P.c i) (P.total i) hd)

theorem all_coords (P : Tetra B) (hp : Cover.Pulls B P.coord) (l) :
    Generated (tetraCoord P.c) (fun _ => True) (B.b l) := by
  obtain ⟨m,r,hm,t,ht⟩ := hp l
  refine ⟨m,r,hm,Fin.cons 0 t,fun i _ => ?_⟩
  rw [ht i trivial]
  simp [coord,tail,tetraCoord,Fin.sum_univ_succ]

def axes (P : Tetra B) (a b : I) : Fin 2 → Row (Fin n) :=
  ![fun i => tetraCoord P.c i a, fun i => tetraCoord P.c i b]

theorem on_face (P : Tetra B) (hp : Cover.Pulls B P.coord) (hd : Distinct a b c d) (l) :
    Generated (fun i j => P.axes a b j i) (facet P.c d) (B.b l) := by
  obtain ⟨u,r,hu,R,hR⟩ := P.all_coords hp l
  refine ⟨u,r+3*R c,hu,![R a-R c,R b-R c],fun i hi => ?_⟩
  have h0 : tetraCoord P.c i d = 0 := by
    change P.c i d = 0 at hi
    simp [tetraCoord,hi]
  have total : ∑ j, tetraCoord P.c i j = 3 := by
    unfold tetraCoord
    exact_mod_cast P.total i
  rw [Small.order_sum hd] at total
  have hc : tetraCoord P.c i c = 3 - tetraCoord P.c i a - tetraCoord P.c i b := by omega
  rw [hR i trivial,Small.order_sum hd,h0,hc,Fin.sum_univ_two]
  simp only [axes,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem facet_le (P : Tetra B) (hp : Cover.Pulls B P.coord) (hd : Distinct a b c d) :
    (P.counts.face a b c d).mass ≤ L 4 := by
  rw [P.face_mass hd,mass_filter]
  apply recurs_le stable_four
  apply B.flat _ (P.axes a b)
  intro l
  obtain ⟨m,r,hm,t,ht⟩ := P.on_face hp hd l
  exact ⟨m,r,hm,t,fun i hi => ht i (mem_filter.mp hi).2⟩

theorem normal (P : Tetra B) (hp : Cover.Pulls B P.coord) (hd : Distinct a b c d)
    (hn : L 5 < n) :
    ∃ v : Row (Fin n), f.Global v ∧ (∀ i, facet P.c d i → v i = 0) ∧ ∃ i, v i ≠ 0 := by
  have away : ∃ i, P.c i d ≠ 0 := by
    by_contra! bad
    have h := P.facet_le hp hd
    rw [P.face_mass hd] at h
    unfold facet at h
    rw [mass_filter] at h
    simp [bad] at h
    have : 2 * L 4 ≤ L 5 := dimension_step 4
    omega
  obtain ⟨i,hi⟩ := away
  obtain ⟨m,r,hm,t,ht⟩ := P.forward d
  dsimp only at ht
  refine ⟨_,B.affine t r,?_,i,?_⟩
  · intro j hj
    change P.c j d = 0 at hj
    rw [← ht j trivial,hj]
    simp
  · rw [← ht i trivial]
    apply mul_ne_zero hm
    omega

assert_kernel_only face_mass
assert_kernel_only on_face
assert_kernel_only facet_le
assert_kernel_only normal
end Zakharov.Family.Tetra
