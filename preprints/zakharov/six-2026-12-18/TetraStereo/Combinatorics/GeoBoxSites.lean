import TetraStereo.Combinatorics.GeoSliceReduction

/-!
# Compressing repeated lattice sites for the finite classification

Strict positivity descends by summation over fibers and lifts by
dividing their weights equally. Both certificates of coverage pull
back along the quotient map from labels to sites.
-/
namespace Zakharov.Slice
open Finset Family
open scoped Classical
variable {m r k : ℕ} {I : Fin m → Fin r}

private theorem grouped_avg (I : Fin m → Fin r) (θ : Fin m → ℝ) (z : Fin r → ℝ) :
    ∑ i, θ i * z (I i) =
      ∑ j, (∑ i ∈ univ.filter (fun i => I i = j), θ i) * z j := by
  rw [← sum_fiberwise univ I]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

private theorem pull_hollow (surj : Function.Surjective I)
    {c : Fin k → Row (Fin r)} (ho : HollowImage c) :
    HollowImage (fun l i => c l (I i)) := by
  intro θ pos tot z avg
  let w (j) := ∑ i ∈ univ.filter (fun i => I i = j), θ i
  refine ho w (fun j => ?_) ((sum_fiberwise univ I θ).trans tot) z ?_
  · obtain ⟨i,hi⟩ := surj j
    exact sum_pos (fun i _ => pos i) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · intro l
    exact (grouped_avg I θ (fun j => (c l j : ℝ))).symm.trans (avg l)

private theorem push_hollow (surj : Function.Surjective I)
    {b : Fin k → Row (Fin m)} {c : Fin k → Row (Fin r)}
    (rep : ∀ l i, c l (I i) = b l i) (ho : HollowImage b) : HollowImage c := by
  intro θ pos tot z avg
  let S (j) := univ.filter (fun i => I i = j)
  have hp (j) : (0:ℝ) < (S j).card := by
    obtain ⟨i,hi⟩ := surj j
    exact_mod_cast card_pos.mpr (show (S j).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  let w (i) := θ (I i) / (S (I i)).card
  have wt (j) : (∑ i ∈ S j, w i) = θ j := by
    calc
      _ = ∑ _i ∈ S j, θ j / (S j).card := by
        refine sum_congr rfl fun i hi => ?_
        unfold w
        rw [(mem_filter.mp hi).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (hp j).ne']
  refine ho w (fun i => div_pos (pos _) (hp _)) ?_ z ?_
  · rw [← sum_fiberwise univ I]
    exact (sum_congr rfl fun j _ => wt j).trans tot
  · intro l
    simp only [← rep]
    rw [grouped_avg I w (fun j => (c l j : ℝ))]
    exact (sum_congr rfl fun j _ => congrArg (· * (c l j : ℝ)) (wt j)).trans (avg l)

theorem pull_solved {b : Fin 3 → Row (Fin m)} {c : Fin 3 → Row (Fin r)}
    (rep : ∀ l i, c l (I i) = b l i) (surj : Function.Surjective I) :
    solved c → solved b := by
  rintro (⟨p,hf,ho,aff⟩|⟨sites,hs,Y,mem,gen⟩)
  · left
    refine ⟨fun l i => p l (I i),?_,pull_hollow surj ho,fun l => ?_⟩
    · intro d a eq
      apply hf d a
      intro j
      obtain ⟨i,rfl⟩ := surj j
      exact eq i
    · obtain ⟨u,a,h⟩ := aff l
      exact ⟨u,a,fun i => by simpa only [rep] using h (I i)⟩
  · right
    refine ⟨sites,hs,fun i => Y (I i),fun i => mem (I i),fun l => ?_⟩
    obtain ⟨d,u,hd,a,h⟩ := gen l
    exact ⟨d,u,hd,a,fun i _ => by simpa only [rep] using h (I i) trivial⟩

theorem box_sites {b : Fin 3 → Row (Fin m)} (hf : Full b) (ho : HollowImage b) :
    ∃ (r : ℕ) (c : Fin 3 → Row (Fin r)) (I : Fin m → Fin r),
    (∀ l i, c l (I i) = b l i) ∧ Function.Surjective I ∧ Full c ∧ HollowImage c ∧
    Function.Injective (fun j l => c l j) ∧ (solved c → solved b) ∧
    r = (univ.image (fun i l => b l i)).card := by
  let U := univ.image (fun i l => b l i)
  let E := Fintype.equivFin (↥U)
  let J (i : Fin m) : ↥U := ⟨fun l => b l i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  let I (i) := E (J i)
  let c (l : Fin 3) (j) := (E.symm j).val l
  have rep (l i) : c l (I i) = b l i := by simp [c,I,J]
  have surj : Function.Surjective I := by
    intro j
    obtain ⟨i,_,eq⟩ := mem_image.mp (E.symm j).property
    exact ⟨i,E.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext eq)⟩
  refine ⟨_,c,I,rep,surj,?_,push_hollow surj rep ho,?_,pull_solved rep surj,?_⟩
  · intro d a eq
    exact hf d a fun i => by simpa only [rep] using eq (I i)
  · intro j j' he
    exact E.symm.injective (Subtype.ext he)
  · exact Fintype.card_coe U

assert_kernel_only pull_solved
assert_kernel_only box_sites
end Zakharov.Slice
