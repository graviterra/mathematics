import TetraStereo.Combinatorics.ShortExactCapsDouble
import TetraStereo.Combinatorics.FiveStable

/-!
# Applying the verified facet tables at one auxiliary prime

The root data consist of the actual spatial array in the simplex of
side three, the flat bounds and the two remaining columns at one prime.
For each heavy facet we ask for a spatial lift with local cut rules
recovering the three original rows. No recurring family occurs in
the hypotheses of model_seven. Existence of these lifts is separate.
-/

namespace Zakharov.Transport
open Last Finset Ten Family Face EmptySimplexPacking
open scoped Classical

variable {q m : ℕ} {P : Configuration (Fin m) 3}

namespace Simplex

/-- A bounded rank-three model whose rational affine rows recover
the spatial coordinates of the restricted array. -/
def Lift (P : Configuration (Fin m) 3) (S : Finset (Fin m)) : Prop :=
  #S ≤ 20 ∧ ∃ sites ∈ Ten.models, ∃ Y : Configuration (Fin #S) 3,
    (∀ i, Y i ∈ sites) ∧ CutRules Y ∧
    ∀ j, Generated Y (fun _ => True) (fun i => P (S.equivFin.symm i).val j)

private def encode (p : Ten.Point) : Site :=
  fun j => Fin.ofNat 4 (Small.bary p j).toNat

private theorem coord {p : Ten.Point} (hp : p ∈ model7) (j : I) :
    ((encode p j).val : ℤ) = Small.bary p j := by
  have h : model7.all (fun y => decide (∀ j, ((encode y j).val : ℤ) = Small.bary y j)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp) j

private theorem total {p : Ten.Point} (hp : p ∈ model7) :
    ∑ j, (encode p j).val = 3 := by
  apply Int.ofNat_injective
  change ((∑ j, (encode p j).val : ℕ) : ℤ) = (3:ℤ)
  simp only [Nat.cast_sum,coord hp]
  rw [Fin.sum_univ_succ]
  simp [Small.bary]

private def level (P : Configuration (Fin m) 3) (d : I) :=
  univ.filter fun i => Small.bary (P i) d = 0

private noncomputable def project (P : Configuration (Fin m) 3) (d : I) (i : Fin #(level P d)) :=
  encode (P ((level P d).equivFin.symm i).val)

variable (mem : ∀ i, P i ∈ model7)

include mem in
private theorem tally_pop (u : Site) (ht : ∑ j, (u j).val = 3) :
    tally (fun i => encode (P i)) u = Cover.pop P (Tetra.tail u) := by
  unfold tally Cover.pop
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and]
  have h (k : Fin 3) : ((encode (P i) k.succ).val : ℤ) = P i k := by
    rw [coord (mem i)]
    simp [Small.bary]
  constructor
  · intro eq
    funext k
    rw [← h k,eq]
    rfl
  · intro eq
    have e (k : Fin 3) : (encode (P i) k.succ).val = (u k.succ).val := by
      have ee : ((encode (P i) k.succ).val : ℤ) = (u k.succ).val := (h k).trans (congrFun eq k)
      exact_mod_cast ee
    funext j
    refine Fin.cases ?_ (fun k => Fin.ext (e k)) j
    have hi := total (mem i)
    rw [Fin.sum_univ_succ] at ht hi
    simp only [e] at hi
    apply Fin.ext
    omega

include mem in
private theorem tally_cap (hg : Flats (fun j i => P i j)) (u : Site) :
    tally (fun i => encode (P i)) u ≤ 4 := by
  by_cases h : ∑ j, (u j).val = 3
  · rw [tally_pop mem _ h]
    exact model_pop hg _
  · have ne (i) : encode (P i) ≠ u := by
      rintro rfl
      exact h (total (mem i))
    simp [tally,ne]

private def chart (hg : Flats (fun j i => P i j)) (mem : ∀ i, P i ∈ model7) : Face.Chart :=
  let w (u : Site) : Fin 5 := ⟨_,Nat.lt_succ_of_le (tally_cap mem hg u)⟩
  ⟨fun j => w (vertex j),fun i j => w (along i j),fun j => w (Family.center j)⟩

private def entry (u : Site) (i : I) : ℕ :=
  (if u = vertex i then 1 else 0) + (if u = Family.center i then 1 else 0) +
  ∑ j, if i = j then 0 else if u = along i j then 1 else 0

private theorem size (hg : Flats (fun j i => P i j)) : (chart hg mem).size = m := by
  have single : model7.all (fun y => decide ((∑ i, entry (encode y) i) = 1)) = true :=
    by decide +kernel
  have w (u) : tally (fun i => encode (P i)) u = ∑ t, if encode (P t) = u then 1 else (0:ℕ) :=
    by simp [tally,sum_boole]
  unfold Chart.size
  simp only [chart,w]
  have edge (i) : (∑ j, if i = j then 0 else ∑ t, if encode (P t) = along i j then 1 else (0:ℕ)) =
      ∑ t, ∑ j, if i = j then 0 else if encode (P t) = along i j then 1 else (0:ℕ) := by
    rw [sum_comm (s:=univ) (t:=univ) (f := fun t j =>
      if i = j then 0 else if encode (P t) = along i j then 1 else (0:ℕ))]
    apply sum_congr rfl
    intro j _
    by_cases he : i = j <;> simp [he]
  simp only [edge,← sum_add_distrib]
  rw [sum_comm]
  simpa [entry] using sum_congr (s₁:=univ) rfl
    (fun t _ => of_decide_eq_true (List.all_eq_true.mp single _ (mem t)))

private def atom (u : Site) (a b c d : I) : ℕ :=
  (if u = vertex a then 1 else 0) + (if u = along a b then 1 else 0) +
  (if u = along b a then 1 else 0) + (if u = vertex b then 1 else 0) +
  (if u = along a c then 1 else 0) + (if u = Family.center d then 1 else 0) +
  (if u = along b c then 1 else 0) + (if u = along c a then 1 else 0) +
  (if u = along c b then 1 else 0) + (if u = vertex c then 1 else 0)

variable {a b c d : I}

set_option maxHeartbeats 2400000 in
private theorem face_size (hg : Flats (fun j i => P i j)) (hd : Distinct a b c d) :
    ((chart hg mem).face a b c d).mass = #(level P d) := by
  have cert : ∀ a b c d : I, Distinct a b c d → model7.all (fun y =>
      decide (atom (encode y) a b c d = if Small.bary y d = 0 then 1 else 0)) = true := by
    decide +kernel
  simpa only [chart,Chart.face,Facet.mass,tally,level,atom,sum_add_distrib,
    sum_boole,Nat.cast_id] using sum_congr (s₁:=univ) rfl
      (fun i _ => of_decide_eq_true (List.all_eq_true.mp (cert a b c d hd) _ (mem i)))

include mem in
private theorem project_tally (u : Site) (h : u d = 0) :
    tally (project P d) u = tally (fun i => encode (P i)) u := by
  let S := level P d
  let e := S.equivFin.symm
  apply card_bij (fun i _ => (e i).val)
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => e.injective (Subtype.ext he)
  · intro j hj
    have he : encode (P j) = u := (mem_filter.mp hj).2
    have hm : j ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [← coord (mem j),he,h]; rfl⟩
    refine ⟨S.equivFin ⟨j,hm⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp [e]⟩
    change encode (P (e (S.equivFin ⟨j,hm⟩)).val) = u
    simpa only [e,Equiv.symm_apply_apply] using he

private theorem face_table (hg : Flats (fun j i => P i j)) (hd : Distinct a b c d) :
    (chart hg mem).face a b c d = table (project P d) a b c d := by
  obtain ⟨_,_,ha,_,hb,hc⟩ := hd
  unfold table
  rw [project_tally mem (vertex a) (by simp [vertex,ha.symm]),
    project_tally mem (along a b) (by simp [along,ha.symm,hb.symm]),
    project_tally mem (along b a) (by simp [along,ha.symm,hb.symm]),
    project_tally mem (vertex b) (by simp [vertex,hb.symm]),
    project_tally mem (along a c) (by simp [along,ha.symm,hc.symm]),
    project_tally mem (Family.center d) (by simp [Family.center]),
    project_tally mem (along b c) (by simp [along,hb.symm,hc.symm]),
    project_tally mem (along c a) (by simp [along,ha.symm,hc.symm]),
    project_tally mem (along c b) (by simp [along,hb.symm,hc.symm]),
    project_tally mem (vertex c) (by simp [vertex,hc.symm])]
  rfl

private theorem fourth_row {n : ℕ} {X Y : Configuration (Fin n) 3}
    (gen : ∀ j, Generated Y (fun _ => True) (fun i => X i j)) :
    Generated Y (fun _ => True) (fun i => 3 - ∑ j, X i j) := by
  choose u c hu v hv using gen
  let D := ∏ j, u j
  let w j := ∏ k ∈ univ.erase j, u k
  have eq (i j) : D * X i j = w j * (c j + ∑ k, v j k * Y i k) := by
    rw [← hv j i trivial,← mul_assoc]
    exact congrArg (· * X i j) (prod_erase_mul _ u (mem_univ j)).symm
  refine ⟨D,D * 3 - ∑ j, w j * c j,prod_ne_zero_iff.mpr (fun j _ => hu j),
    fun k => -(∑ j, w j * v j k),fun i _ => ?_⟩
  simp only [mul_sub,mul_sum,eq,mul_add,sum_add_distrib,neg_mul,sum_neg_distrib,
    sum_mul,mul_assoc]
  rw [sum_comm (f:=fun j k => w j * (v j k * Y i k))]
  ring

include mem in
private theorem recover {Y : Configuration (Fin #(level P d)) 3}
    (gen : ∀ j, Generated Y (fun _ => True)
      (fun i => P ((level P d).equivFin.symm i).val j)) (j : I) :
    Generated Y (fun _ => True) (fun i => tetraCoord (project P d) i j) := by
  simp only [tetraCoord,project,coord (mem _)]
  cases j using Fin.cases with
  | zero =>
    simp only [Small.bary,Fin.cons_zero]
    exact fourth_row (X:=fun i => P ((level P d).equivFin.symm i).val) gen
  | succ j =>
    simp only [Small.bary,Fin.cons_succ]
    exact gen j

/-- A large coordinate face has rank two. Otherwise forgetting
the constant row would put all its labels on a single line. -/
private theorem narrow (hg : Flats (fun j i => P i j)) (hd : Distinct a b c d)
    {r s t : ℤ} (hs : s ≠ 0)
    (dep : ∀ i ∈ level P d, r + s * Small.bary (P i) a + t * Small.bary (P i) b = 0) :
    #(level P d) ≤ 9 := by
  rw [← three_exact]
  apply hg (r:=1) (by decide) _ (fun _ i => Small.bary (P i) b)
  intro l
  let R := Fin.cons (α:=fun _ : I => ℤ) 0 (fun j => if j = l then 1 else 0)
  have original (i) : P i l = ∑ k, R k * Small.bary (P i) k := by
    rw [Fin.sum_univ_succ]
    simp [R,Small.bary]
  refine ⟨s,3*s*R c - R a*r + R c*r,hs,
    fun _ => s*(R b-R c) - (R a-R c)*t,fun i hi => ?_⟩
  have h0 := (mem_filter.mp hi).2
  have tot : ∑ k, Small.bary (P i) k = 3 := by rw [Fin.sum_univ_succ]; simp [Small.bary]
  rw [Small.order_sum hd] at tot
  have hc : Small.bary (P i) c = 3 - Small.bary (P i) a - Small.bary (P i) b := by omega
  dsimp only
  rw [original i,Small.order_sum hd,h0,hc,Fin.sum_univ_one]
  linear_combination (R a-R c) * dep i hi

include mem in
private theorem axes (hg : Flats (fun j i => P i j)) (hd : Distinct a b c d)
    (lo : 19 ≤ #(level P d)) :
    Full ![fun i => tetraCoord (project P d) i a,fun i => tetraCoord (project P d) i b] := by
  intro r v dep
  have eq (i) (hi : i ∈ level P d) :
      r + v 0 * Small.bary (P i) a + v 1 * Small.bary (P i) b = 0 := by
    have h := dep ((level P d).equivFin ⟨i,hi⟩)
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,tetraCoord,project,
      Equiv.symm_apply_apply,coord (mem i),add_assoc] using h
  have v0 : v 0 = 0 := by
    by_contra ne
    have := narrow hg hd ne eq
    omega
  have v1 : v 1 = 0 := by
    by_contra ne
    have := narrow hg (a:=b) (b:=a) (c:=c) (d:=d)
      (by unfold Distinct at hd ⊢; grind) (r:=r) (t:=v 0) ne
      (fun i hi => by linear_combination eq i hi)
    omega
  refine ⟨?_,fun j => by fin_cases j <;> assumption⟩
  simpa [Fin.sum_univ_two,v0,v1] using dep ⟨0,by omega⟩

private theorem shadow (hg : Flats (fun j i => P i j)) (hd : Distinct a b c d)
    (lo : 19 ≤ #(level P d)) (lift : Lift P (level P d)) :
    Shadow ((chart hg mem).face a b c d) := by
  obtain ⟨hi,sites,hs,Y,hy,rules,gen⟩ := lift
  refine ⟨Actual.bounded _ _ _ _ _,_,lo,hi,face_size mem hg hd,sites,hs,Y,hy,rules,
    project P d,a,b,c,d,hd,fun i => total (mem _),?_,recover mem gen,axes mem hg hd lo,
    face_table mem hg hd⟩
  intro i
  have h := (mem_filter.mp ((level P d).equivFin.symm i).property).2
  apply Fin.ext
  apply Int.ofNat_injective
  exact (coord (mem _) d).trans h

variable [Fact q.Prime] {W : Fin m → Fin 2 → ZMod q}

private theorem lines (hq : 2^1048576 < q) (hg : Flats (fun j i => P i j))
    (hu : Hollow q (Plane.point (reduce q P) W)) : Actual.Lines (chart hg mem) := by
  rintro i j k l ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨hi,hk,hm,ne,mid⟩ := Tetra.line_sites i j k l h1 h2 h3 h4 h5 h6
  simp only [chart,tally_pop mem _ hi,tally_pop mem _ hk,tally_pop mem _ hm]
  exact model_line hq hg hu _ _ _ ne mid

end Simplex

open Simplex

/-- The entire matching argument for the eighth spatial model.
The lift hypothesis concerns one facet at a time, including its
exact map back to the original labels. -/
theorem model_seven [Fact q.Prime] {W : Fin m → Fin 2 → ZMod q}
    (hq : 2^1048576 < q) (hg : Flats (fun j i => P i j))
    (hu : Hollow q (Plane.point (reduce q P) W)) (mem : ∀ i, P i ∈ model7)
    (lifts : ∀ d : Fin 4, let S := univ.filter (fun i => Small.bary (P i) d = 0)
      19 ≤ #S → Simplex.Lift P S) : m ≤ 42 := by
  rw [← Simplex.size mem hg]
  apply Actual.bound (Simplex.lines mem hq hg hu)
  intro a b c d hd lo
  rw [Simplex.face_size mem hg hd] at lo
  exact table_complete _ (Simplex.shadow mem hg hd lo (lifts d lo)).final_filter

assert_kernel_only model_seven
#print axioms Zakharov.Transport.model_seven
end Zakharov.Transport
