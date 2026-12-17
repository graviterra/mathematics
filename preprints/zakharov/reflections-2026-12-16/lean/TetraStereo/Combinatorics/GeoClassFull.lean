import TetraStereo.Combinatorics.GeoClassTrioSpan

/-! # Any number of full patches can share the same two directions -/
namespace Zakharov.Specialize.Triple

open Finset
open scoped Classical
variable {ι κ : Type} [Fintype κ] {p : ℕ}
variable {B : κ → ι → ℤ} {I : ι → Prop} {T U F : ι → ℤ}
variable {Y Z W : ι → ZMod p}

theorem Mix.modular (h : Mix B I (fun i => (T i : ZMod p)) (fun i => (U i : ZMod p))
    (fun i => (F i : ZMod p))) : ModSpan p (extra (extra B T) U) I F := by
  obtain ⟨a,b,c,hc⟩ := h
  refine ⟨fun j => j.elim b (fun k => k.elim a c),fun i hi => ?_⟩
  simp only [Fintype.sum_option,extra,Option.elim]
  simpa only [add_comm,add_left_comm,add_assoc] using hc i hi

theorem Mix.change [Fact p.Prime]
    (ht : Mix B I Y Z (fun i => (T i : ZMod p)))
    (hu : Mix B I Y Z (fun i => (U i : ZMod p)))
    (nt : ¬ModSpan p B I T) (nu : ¬ModSpan p (extra B T) I U)
    (hw : Mix B I Y Z W) :
    Mix B I (fun i => (T i : ZMod p)) (fun i => (U i : ZMod p)) W := by
  obtain ⟨a,b,k,hk⟩ := ht
  obtain ⟨c,d,l,hl⟩ := hu
  obtain ⟨e,f,m,hm⟩ := hw
  dsimp only at hk hl
  have n : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact nt ⟨k,fun i hi => by simpa [h.1,h.2] using hk i hi⟩
  have independent (s : ZMod p) (ha : c = s*a) (hb : d = s*b) : False := by
    apply nu
    refine ⟨fun j => j.elim s (fun t => l t - s*k t),fun i hi => ?_⟩
    simp only [Fintype.sum_option,extra,Option.elim,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
    rw [hl i hi,hk i hi,ha,hb]
    ring
  have det : a*d-b*c ≠ 0 := by
    intro h
    rcases n with h0|h0
    · exact independent (c/a) (div_mul_cancel₀ _ h0).symm
        (by field_simp; linear_combination h)
    · exact independent (d/b) (by field_simp; linear_combination -h)
        (div_mul_cancel₀ _ h0).symm
  let s := (e*d-f*c)/(a*d-b*c)
  let t := (a*f-b*e)/(a*d-b*c)
  have hs : s*a+t*c = e := by
    unfold s t
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff det]
    ring
  have ht : s*b+t*d = f := by
    unfold s t
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff det]
    ring
  refine ⟨s,t,fun j => m j-s*k j-t*l j,fun i hi => ?_⟩
  simp only [hk i hi,hl i hi,hm i hi,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
  rw [← hs,← ht]
  ring

theorem Mix.equiv [Fact p.Prime]
    (ht : Mix B I Y Z (fun i => (T i : ZMod p)))
    (hu : Mix B I Y Z (fun i => (U i : ZMod p)))
    (nt : ¬ModSpan p B I T) (nu : ¬ModSpan p (extra B T) I U) :
    SameSpan I (fun k i => (extra (extra B T) U k i : ZMod p))
      (Sum.elim (fun k i => (B k i : ZMod p)) (![Y,Z] : Fin 2 → ι → ZMod p)) := by
  constructor
  · intro t
    cases t with
    | inl k =>
      refine ⟨fun j => if j = some (some k) then 1 else 0,fun i _ => ?_⟩
      simp [extra]
    | inr k =>
      have h : Mix B I Y Z (![Y,Z] k) := by
        fin_cases k
        · exact ⟨1,0,0,fun i _ => by change Y i = _; simp⟩
        · exact ⟨0,1,0,fun i _ => by change Z i = _; simp⟩
      obtain ⟨a,b,c,hc⟩ := ht.change hu nt nu h
      refine ⟨fun j => j.elim b (fun k => k.elim a c),fun i hi => ?_⟩
      simp only [Sum.elim_inr,Fintype.sum_option,extra,Option.elim]
      simpa only [add_comm,add_left_comm,add_assoc] using hc i hi
  · intro t
    cases t with
    | none =>
      obtain ⟨a,b,c,hc⟩ := hu
      refine ⟨Sum.elim c ![a,b],fun i hi => ?_⟩
      simpa [extra,Fintype.sum_sum_type,Fin.sum_univ_two,add_comm] using hc i hi
    | some k =>
      cases k with
      | none =>
        obtain ⟨a,b,c,hc⟩ := ht
        refine ⟨Sum.elim c ![a,b],fun i hi => ?_⟩
        simpa [extra,Fintype.sum_sum_type,Fin.sum_univ_two,add_comm] using hc i hi
      | some k =>
        refine ⟨fun j => if j = Sum.inl k then 1 else 0,fun i _ => ?_⟩
        simp [extra]

assert_kernel_only Mix.change
assert_kernel_only Mix.equiv
end Zakharov.Specialize.Triple
