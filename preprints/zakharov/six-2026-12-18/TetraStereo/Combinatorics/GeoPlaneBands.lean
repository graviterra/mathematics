import TetraStereo.Combinatorics.GeoPlaneBase

/-!
# Three populated bands in a hollow planar projection

A nonconstant affine functional on a triangle cannot have two different
sites at each extreme. Thus a planar projection with two distinct sites on
each of three levels must admit a nonconstant two-level row.
-/
namespace Zakharov.Family
open Filter Finset Plane
open scoped Classical
variable {n d : ℕ} {g : Family d n} {x y z : Fin n → ℤ}

private theorem distinct_corners {a b c i j : Fin n}
    (h : Triangle y z) (hz : Form y z x) (nn : ∀ t, 0 ≤ x t)
    (ay : y a = 0) (az : z a = 0) (by' : y b = 2) (bz : z b = 0)
    (cy : y c = 0) (cz : z c = 2) (hi : x i = 0) (hj : x j = 0)
    (hne : y i ≠ y j ∨ z i ≠ z j) :
    (x a = 0 ∧ x b = 0) ∨ (x a = 0 ∧ x c = 0) ∨ (x b = 0 ∧ x c = 0) := by
  obtain ⟨u,v,w,hw⟩ := hz
  have key (t) (ht : x t = 0) : (x a = 0 ∨ y t + z t = 2) ∧
      (x b = 0 ∨ y t = 0) ∧ (x c = 0 ∨ z t = 0) := by
    have eq : x a * (2-y t-z t) + x b * y t + x c * z t = 0 := by
      rw [hw a,hw b,hw c,ay,az,by',bz,cy,cz]
      rw [hw t] at ht
      linear_combination 2 * ht
    have := mul_nonneg (nn a) (show 0 ≤ 2-y t-z t by have := h.1 t; omega)
    have := mul_nonneg (nn b) (h.1 t).1
    have := mul_nonneg (nn c) (h.1 t).2.1
    have ea := mul_eq_zero.mp (show x a * (2-y t-z t) = 0 by omega)
    have eb := mul_eq_zero.mp (show x b * y t = 0 by omega)
    have ec := mul_eq_zero.mp (show x c * z t = 0 by omega)
    exact ⟨by omega,eb,ec⟩
  have := key i hi
  have := key j hj
  omega

theorem Plane.Triangle.one_extreme (h : Triangle y z) (hz : Form y z x)
    (range : ∀ i, 0 ≤ x i ∧ x i ≤ 2) :
    ∃ t : ℤ, (t = 0 ∨ t = 2) ∧ ∀ i j, x i = t → x j = t → y i = y j ∧ z i = z j := by
  by_contra! hn
  obtain ⟨a,ay,az⟩ := h.2.1
  obtain ⟨b,by',bz⟩ := h.2.2.1
  obtain ⟨c,cy,cz⟩ := h.2.2.2
  obtain ⟨i,j,hi,hj,hij⟩ := hn 0 (Or.inl rfl)
  obtain ⟨s,t,hs,ht,hst⟩ := hn 2 (Or.inr rfl)
  have h₀ := distinct_corners h hz (fun k => (range k).1) ay az by' bz cy cz hi hj (by omega)
  have hform : Form y z (fun k => 2-x k) := by
    obtain ⟨u,v,w,hw⟩ := hz
    exact ⟨-u,-v,2-w,fun k => by dsimp only; rw [hw]; ring⟩
  have h₂ := distinct_corners (i:=s) (j:=t) h hform
    (fun k => sub_nonneg.mpr (range k).2) ay az by' bz cy cz (by simp [hs]) (by simp [ht]) (by omega)
  omega

private theorem five_points (R : Base g 2) (hx : g.Global x)
    (many : ∀ t : ℤ, 0 ≤ t → t ≤ 2 →
      ∃ i j, x i = t ∧ x j = t ∧ (fun l => R.b l i) ≠ (fun l => R.b l j)) :
    4 < (univ.image (fun i l => R.b l i)).card := by
  choose i j hi hj ne using fun t : Fin 3 =>
    many t.val (by omega) (by omega)
  let v (r : Fin 3 × Bool) := if r.2 then i r.1 else j r.1
  have val (r : Fin 3 × Bool) : x (v r) = r.1.val := by
    unfold v
    split
    · exact hi _
    · exact hj _
  let p (i : Fin n) (l : Fin 2) := R.b l i
  have inj : Function.Injective (fun r => p (v r)) := by
    rintro ⟨r,u⟩ ⟨s,w⟩ he
    obtain ⟨c,a,ha⟩ := R.span x hx
    have eq : x (v (r,u)) = x (v (s,w)) := by
      rw [ha,ha]
      simp only [show ∀ l, R.b l (v (r,u)) = R.b l (v (s,w)) from fun l => congrFun he l]
    rw [val,val] at eq
    change (r.val:ℤ) = (s.val:ℤ) at eq
    have : r = s := by omega
    subst s
    cases u <;> cases w <;> first | rfl | exact False.elim (ne r he) | exact False.elim (ne r he.symm)
  have le : (univ.image (fun r => p (v r))).card ≤ (univ.image p).card :=
    card_le_card (image_subset_iff.mpr (fun _ _ => mem_image.mpr ⟨_,mem_univ _,rfl⟩))
  rw [card_image_of_injective _ inj] at le
  exact lt_of_lt_of_le (by simp) le

theorem Base.bands (R : Base g 2) (hx : g.Global x)
    (range : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (many : ∀ t : ℤ, 0 ≤ t → t ≤ 2 →
      ∃ i j, x i = t ∧ x j = t ∧ (fun l => R.b l i) ≠ (fun l => R.b l j)) :
    ∃ r, g.Global r ∧ ∃ i j, r i ≠ r j ∧ ∀ k, r k = r i ∨ r k = r j := by
  obtain ⟨i₀,j₀,_,_,hne⟩ := many 0 (by decide) (by decide)
  letI : Nontrivial (Fin n) := ⟨i₀,j₀,fun e => hne (by rw [e])⟩
  by_cases wide : Wide (R.b 0) (R.b 1)
  · obtain ⟨y,z,fr,h, _⟩ := classify R.b R.hollow (five_points R hx many) wide
    have form : Form (R.b 0) (R.b 1) x := by
      obtain ⟨c,a,ha⟩ := R.span x hx
      refine ⟨a 0,a 1,c,fun i => ?_⟩
      rw [ha,Fin.sum_univ_two]
      ring
    obtain ⟨t,ht,only⟩ := h.one_extreme (form.comp fr.xform fr.yform) range
    obtain ⟨i,j,hi,hj,ne⟩ := many t (by omega) (by omega)
    obtain ⟨hy,hz⟩ := only i j hi hj
    exfalso
    apply ne
    funext l
    have hf : Form y z (R.b l) := by
      fin_cases l
      · exact fr.xform
      · exact fr.yform
    obtain ⟨a,b,c,hf⟩ := hf
    rw [hf,hf,hy,hz]
  · unfold Wide at wide
    push_neg at wide
    obtain ⟨a,b,nz,p,q,h⟩ := wide
    let r := fun i => a * R.b 0 i + b * R.b 1 i
    have hr : g.Global r := linear (R.mem 0) (R.mem 1) a b
    have ne : ∃ j, r i₀ ≠ r j := by
      by_contra! he
      have nonzero : ∀ᶠ j in (u : Filter ℕ),
          (a:ZMod (g.p j)) ≠ 0 ∨ (b:ZMod (g.p j)) ≠ 0 :=
        nz.elim (fun ha => (g.eventually_ne ha).mono (fun _ h => Or.inl h))
                (fun hb => (g.eventually_ne hb).mono (fun _ h => Or.inr h))
      obtain ⟨j,free,hz⟩ := (R.free.and nonzero).exists
      have hv := (free (-(r i₀ : ZMod (g.p j))) ![a,b] (fun k => by
        rw [he k]
        simp only [r,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
          Int.cast_add, Int.cast_mul,neg_add_cancel])).2
      exact hz.elim (fun h => h (hv 0)) (fun h => h (hv 1))
    obtain ⟨j,hj⟩ := ne
    refine ⟨r,hr,i₀,j,hj,fun k => ?_⟩
    change ∀ i, r i = p ∨ r i = q at h
    have := h i₀
    have := h j
    have := h k
    omega

theorem Base.bands_of_mass {e : ℕ} {g : Family (2+e) n} (R : Base g 2) (st : Stabilizes e)
    (hx : g.Global x) (range : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (mass : ∀ t : ℤ, 0 ≤ t → t ≤ 2 → L e < #(univ.filter fun i => x i = t)) :
    ∃ r, g.Global r ∧ ∃ i j, r i ≠ r j ∧ ∀ k, r k = r i ∨ r k = r j := by
  apply R.bands hx range
  intro t ht ht'
  let S := univ.filter fun i => x i = t
  obtain ⟨i,hi⟩ : S.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt (mass t ht ht'))
  by_contra! hn
  refine (mass t ht ht').not_ge (recurs_le st (R.fiber S (fun l => R.b l i) ?_))
  intro j hj l
  exact congrFun (hn j i (mem_filter.mp hj).2 (mem_filter.mp hi).2) l

assert_kernel_only Base.bands_of_mass
assert_kernel_only Base.bands
assert_kernel_only Plane.Triangle.one_extreme
end Zakharov.Family
