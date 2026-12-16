import TetraStereo.Combinatorics.GeoProjectFour
import TetraStereo.Combinatorics.GeoChildren
import TetraStereo.Combinatorics.GeoTetraFit

/-!
# Local gains on a split side of a projected triangle

Compress on the parent, then compress on one of its two children. A
nine-label child has rank at least two. A gain on this child relative to
the rank-two parent remains a gain relative to the original global base.
-/
namespace Zakharov.Family
open Finset Specialize
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {I : Support (Fin n)}
  {g : Family 4 (mass I)} {z : Row (Fin n)}

theorem Base.child_gain (B : Base f 3) (D : Base g 2)
    (he : g.data = (f.subfamily (inc I)).data)
    (hz : f.data I z) {t : ℤ} (eq : level I z t = 9) (ne : ∃ i, I i ∧ z i ≠ t) :
    f.PatchGain B.b (Child I z t) := by
  let Z : Row (Fin (mass I)) := fun i => z (inc I i)
  let J : Support (Fin (mass I)) := fun i => Z i = t
  have glob (r : Row (Fin n)) (hr : f.data I r) : g.Global (fun i => r (inc I i)) := by
    unfold Global
    rw [he]
    exact (f.patch_global I r).mpr hr
  have hZ : g.Global Z := glob z hz
  have size : mass J = 9 := by
    rw [mass_filter]
    exact (inc_count I z t).trans eq
  have away : ∃ i, Z i ≠ t := by
    obtain ⟨i,hi,h⟩ := ne
    exact ⟨Fintype.equivFin _ ⟨i,hi⟩,by simpa [Z] using h⟩
  have flat : ∀ i, J i → Z i = t := fun _ hi => hi
  obtain ⟨G,e⟩ := cut_at hZ flat away (by omega)
  obtain ⟨k,⟨Q⟩⟩ := G.integral_base ⟨0,by omega⟩
  have big : 2 ≤ k := by
    letI : Nontrivial (Fin (mass J)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    have := Q.positive
    by_contra! h
    obtain rfl : k = 1 := by omega
    obtain ⟨r,hr,i,j,nr,two⟩ := Q.segment
    have lim := G.two_levels stable_two hr nr two
    rw [L_two] at lim
    omega
  obtain ⟨r,hr,ng⟩ := rank_cut_gain Q e (D.span_total hZ) flat away big
  let R (i : Fin n) := if h : I i then r (Fintype.equivFin _ ⟨i,h⟩) else 0
  have back (i) : R (inc I i) = r i := by
    rw [show R _ = _ from dif_pos (inc_mem I i)]
    simp [inc]
  refine ⟨R,?_,?_⟩
  · rw [he] at hr
    apply (f.affine _ _).mpr
    refine (((f.subfamily (inc I)).affine J r).mp hr).mono ?_
    rintro j ⟨c,a,ha⟩
    refine ⟨c,a,fun i hi => ?_⟩
    let l := Fintype.equivFin (Subtype I) ⟨i,hi.1⟩
    have el : inc I l = i := inc_equiv I i hi.1
    have hJ : J l := by change z (inc I l) = t; rw [el]; exact hi.2
    rw [← el,back]
    exact ha l hJ
  · rintro ⟨m,c,hm,w,hw⟩
    choose C a ha using fun l => D.span _ (glob _ (restrict (B.mem l) (fun _ _ => trivial)))
    refine ng ⟨m,c+∑ l, w l*C l,hm,fun j => ∑ l, w l*a l j,fun i hi => ?_⟩
    rw [← back,hw _ ⟨inc_mem I i,hi⟩]
    simp only [ha,mul_add,mul_sum,sum_mul,mul_assoc,sum_add_distrib,add_assoc]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun l j => w l * (a l j * D.b j i))]

variable {G : Family 4 n} {x : Row (Fin n)}

theorem Base.middle8 (D : Base G 2) (hx : G.Global x)
    {a m t : Fin n} (ha : x a = 0) (hm : x m = 1) (ht : x t = 2) :
    #(univ.filter fun i => x i = 1) ≤ 8 := by
  letI : Nontrivial (Fin n) := ⟨a,t,fun e => by rw [e] at ha;omega⟩
  obtain ⟨z,hz,i,hi⟩ := G.third_level x a m t (by omega) (by omega)
  have free := G.plane_free (show x a < x m by omega) hi
  have mem (j : Fin 2) : G.Global (![x,z] j) := by
    fin_cases j
    · exact hx
    · exact hz
  let S := univ.filter fun i => x i = 1
  have memS (j) (hj : j ∈ S) : x j = 1 := (mem_filter.mp hj).2
  have hmS : m ∈ S := mem_filter.mpr ⟨mem_univ _,hm⟩
  have bound : #S ≤ L 2 * #(S.image z) := by
    refine card_le_mul_card_image S _ fun v _ => recurs_le stable_two
      (free.fiber (e:=2) mem _ ![1,v] ?_)
    intro j hj l
    fin_cases l
    · exact memS j (mem_filter.mp hj).1
    · exact (mem_filter.mp hj).2
  obtain ⟨u,hu,lo⟩ := S.exists_min_image z ⟨m,hmS⟩
  obtain ⟨v,hv,up⟩ := S.exists_max_image z ⟨m,hmS⟩
  by_contra! hh
  obtain ⟨j,hj,lt1,lt2⟩ : ∃ j ∈ S, z u < z j ∧ z j < z v := by
    by_contra! h
    have sub : S.image z ⊆ {z u,z v} := by
      intro l hl
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      simp only [mem_insert,mem_singleton]
      have := lo p hp
      have := up p hp
      have := h p hp
      omega
    have le : #(S.image z) ≤ 2 := (card_le_card sub).trans (card_insert_le _ _)
    rw [L_two] at bound
    change 8 < #S at hh
    omega
  obtain ⟨w,hw,nw⟩ := G.gain_middle (fun _ : Fin 1 => x) (fun _ => True) x z
    (fun _ => ⟨1,0,fun _ _ => by simp⟩) trivial trivial trivial trivial trivial
    ha ht (memS u hu) (memS j hj) (memS v hv) lt1 lt2
  have span (r) (hr : G.Global r) : Generated (fun i j => D.b j i) (fun _ => True) r := by
    obtain ⟨c,b,hb⟩ := D.span r hr
    exact ⟨1,c,one_ne_zero,b,fun i _ => by rw [one_mul,hb]⟩
  obtain ⟨A,C,hA,b,hb⟩ := free.reverse_generated (Y:=fun i j => D.b j i)
    (fun l => span _ (mem l)) (span w hw)
  refine nw ⟨A,hA,fun l => l.elim (b 1) (fun k => k.elim C (fun _ => b 0)),?_⟩
  intro y hy
  rw [hb y hy]
  simp [layers,extra,Fintype.sum_option,Fin.sum_univ_two]
  ring

assert_kernel_only Base.child_gain
assert_kernel_only Base.middle8
end Zakharov.Family
