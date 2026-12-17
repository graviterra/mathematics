import TetraStereo.Combinatorics.GeoPyramid

/-!
# Balancing a triangular side of the exceptional pyramid

Begin with every label on the side. Balance the vertical coordinate by
adding copies of the bottom and apex, then the transverse coordinate by
adding copies of the endpoints of the middle segment. Its centre is the
integral right-hand side.
-/
namespace Zakharov.Cover
open Finset Family Ten
open scoped Classical

theorem side_comparison {n : ℕ} (I : Support (Fin n)) (z t : Row (Fin n))
    (bot : ∃ i, I i ∧ z i = 0) (top : ∃ i, I i ∧ z i = 2)
    (row : ∀ k : Fin 3, ∃ i, I i ∧ z i = 1 ∧ t i = k.val) :
    ∃ w : Comparison (Fin n), w.imageSupport = I ∧ w.agrees z ∧ w.agrees t := by
  obtain ⟨b,hb,zb⟩ := bot
  obtain ⟨a,ha,za⟩ := top
  obtain ⟨l,hl,zl,tl⟩ := row 0
  obtain ⟨c,hc,zc,tc⟩ := row 1
  obtain ⟨r,hr,zr,tr⟩ := row 2
  change t l = 0 at tl
  change t c = 1 at tc
  change t r = 2 at tr
  let p := ∑ i : Subtype I, (z i.val - 1)
  let Ω := Subtype I ⊕ Fin p.toNat ⊕ Fin (-p).toNat
  let A : Ω → Fin n := Sum.elim Subtype.val (Sum.elim (fun _ => b) (fun _ => a))
  have bal : ∑ j, (z (A j) - 1) = 0 := by
    simp only [Fintype.sum_sum_type,Ω,A,Sum.elim_inl,Sum.elim_inr,zb,za,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    change p + _ = 0
    omega
  let q := ∑ i : Ω, (t (A i) - 1)
  let Λ := Ω ⊕ Fin q.toNat ⊕ Fin (-q).toNat
  let V : Λ → Fin n := Sum.elim A (Sum.elim (fun _ => l) (fun _ => r))
  have mem (i : Λ) : I (V i) := by
    rcases i with ((i|(_|_))|(_|_))
    · exact i.property
    · exact hb
    · exact ha
    · exact hl
    · exact hr
  have vz : ∑ j, (z (V j) - 1) = 0 := by
    simp only [Fintype.sum_sum_type,Λ,V,Sum.elim_inl,Sum.elim_inr,zl,zr,bal,sub_self,sum_const_zero,add_zero]
  have vt : ∑ j, (t (V j) - 1) = 0 := by
    simp only [Fintype.sum_sum_type,Λ,V,Sum.elim_inl,Sum.elim_inr,tl,tr,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    change q + _ = 0
    omega
  let e := (Fintype.equivFin Λ).symm
  have onto (i : Fin n) (hi : I i) : ∃ u, V (e u) = i :=
    ⟨e.symm (.inl (.inl ⟨i,hi⟩)),by rw [e.apply_symm_apply]; rfl⟩
  have mix : ∃ u v, V (e u) ≠ V (e v) := by
    obtain ⟨u,hu⟩ := onto a ha
    obtain ⟨v,hv⟩ := onto b hb
    refine ⟨u,v,?_⟩
    rw [hu,hv]
    intro h
    rw [h,zb] at za
    contradiction
  let w : Comparison (Fin n) :=
    ⟨Fintype.card Λ,fun i => V (e i),mix,Unit,fun _ => c,fun _ => onto c hc,fun _ => 1,by simp⟩
  have agrees (d : Row (Fin n)) (hd : d c = 1)
      (sum : ∑ j, (d (V j) - 1) = 0) : w.agrees d := by
    change (∑ i, d (V (e i))) = (Fintype.card Λ : ℤ) * ∑ _ : Unit, 1 * d c
    rw [e.sum_comp (fun u => d (V u))]
    simp only [sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,mul_one,sub_eq_zero] at sum
    simp [hd,sum]
  refine ⟨w,?_,agrees z zc vz,agrees t tc vt⟩
  funext i
  apply propext
  constructor
  · rintro ⟨u,rfl⟩
    exact mem (e u)
  · exact onto i

assert_kernel_only side_comparison

end Zakharov.Cover
