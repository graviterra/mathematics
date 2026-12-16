import TetraStereo.Combinatorics.TwoExpose

/-! # Strict separation of a finite rational cone modulo a subspace

Insert the next vector x into a family already positive under f. If
f(x) ≤ 0 then the old family still has no positive relation modulo the
larger subspace W + span(x). Indeed a positive combination landing
there would have strictly negative x coefficient. Separate the old
family modulo the larger subspace, then add a functional reading one
at x and scale the former functional to retain strict positivity.
-/
namespace Zakharov.Lattice
open Finset
open scoped Classical
variable {ι V : Type} [AddCommGroup V] [Module ℚ V]

def NoPositiveSum (x : ι → V) (S : Finset ι) (W : Submodule ℚ V) : Prop :=
  ∀ a : ι → ℚ, (∀ j ∈ S, 0 ≤ a j) → (∃ j ∈ S, 0 < a j) → (∑ j ∈ S, a j • x j) ∉ W

private theorem NoPositiveSum.add_one {x : ι → V} {S : Finset ι} {W : Submodule ℚ V} {i : ι}
    (h : NoPositiveSum x (insert i S) W) (hi : i ∉ S)
    (a : ι → ℚ) (ha : ∀ j ∈ S, 0 ≤ a j) (c : ℚ) (hc : 0 ≤ c)
    (pos : 0 < c ∨ ∃ j ∈ S, 0 < a j) : c • x i + (∑ j ∈ S, a j • x j) ∉ W := by
  let u (j : ι) := if j = i then c else a j
  have old (j) (hj : j ∈ S) : u j = a j := if_neg (by rintro rfl; contradiction)
  have now : u i = c := if_pos rfl
  have eq : (∑ j ∈ insert i S, u j • x j) = c • x i + (∑ j ∈ S, a j • x j) := by
    rw [sum_insert hi,now]
    exact congrArg (_ + ·) (sum_congr rfl (fun j hj => by rw [old j hj]))
  rw [← eq]
  apply h u
  · intro j hj
    rcases mem_insert.mp hj with rfl|mem
    · rwa [now]
    rw [old j mem]
    exact ha j mem
  rcases pos with hp|⟨j,hj,hp⟩
  · exact ⟨i,mem_insert_self _ _,now.symm ▸ hp⟩
  exact ⟨j,mem_insert_of_mem hj,(old j hj).symm ▸ hp⟩

theorem strict_cone (x : ι → V) (S : Finset ι) (W : Submodule ℚ V)
    (h : NoPositiveSum x S W) : ∃ f ∈ W.dualAnnihilator, ∀ j ∈ S, 0 < f (x j) := by
  induction S using Finset.induction_on generalizing W with
  | empty => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | @insert i S hi ih =>
    have aug := h.add_one hi
    have old : NoPositiveSum x S W := by
      intro a ha hp
      simpa using aug a ha 0 le_rfl (.inr hp)
    obtain ⟨f,hf,fp⟩ := ih W old
    by_cases pos : 0 < f (x i)
    · refine ⟨f,hf,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|mem
      · exact pos
      exact fp j mem
    let T := W ⊔ Submodule.span ℚ {x i}
    have bigger : NoPositiveSum x S T := by
      intro a ha hp mem
      obtain ⟨w,hw,y,hy,eq⟩ := Submodule.mem_sup.mp mem
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
      have ht : 0 < t * f (x i) := by
        have e := congrArg f eq
        rw [map_add,(Submodule.mem_dualAnnihilator f).mp hf _ hw,zero_add,map_smul,
          smul_eq_mul,map_sum] at e
        rw [e]
        refine sum_pos' (fun j hj => ?_) ?_
        · rw [map_smul,smul_eq_mul]
          exact mul_nonneg (ha j hj) (fp j hj).le
        obtain ⟨k,hk,hkp⟩ := hp
        exact ⟨k,hk,by rw [map_smul,smul_eq_mul]; exact mul_pos hkp (fp k hk)⟩
      have neg : t < 0 := lt_of_not_ge fun hn =>
        ht.not_ge (mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt pos))
      apply aug a ha (-t) (neg_nonneg.mpr neg.le) (.inr hp)
      rw [← eq,neg_smul,add_comm,add_neg_cancel_right]
      exact hw
    obtain ⟨g,hg,gp⟩ := ih T bigger
    have zero : g (x i) = 0 := (Submodule.mem_dualAnnihilator g).mp hg _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have keep : g ∈ W.dualAnnihilator := (Submodule.mem_dualAnnihilator g).mpr
      (fun _ hw => (Submodule.mem_dualAnnihilator g).mp hg _ (Submodule.mem_sup_left hw))
    have out : x i ∉ W := by
      simpa using aug 0 (by simp) 1 zero_le_one (.inl zero_lt_one)
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at out
    push_neg at out
    obtain ⟨v,hv,ne⟩ := out
    let u := (v (x i))⁻¹ • v
    have hu : u ∈ W.dualAnnihilator := W.dualAnnihilator.smul_mem _ hv
    have one : u (x i) = 1 := by simp [u,ne]
    let C := (∑ j ∈ S, |(-u (x j)) / g (x j)|) + 1
    refine ⟨u + C • g,W.dualAnnihilator.add_mem hu (W.dualAnnihilator.smul_mem _ keep),
      fun j hj => ?_⟩
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rcases mem_insert.mp hj with rfl|mem
    · simp [one,zero]
    have lt : (-u (x j)) / g (x j) < C :=
      lt_of_le_of_lt ((le_abs_self _).trans
        (single_le_sum (f:=fun l => |(-u (x l)) / g (x l)|) (fun _ _ => abs_nonneg _) mem))
        (lt_add_one _)
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp ((div_lt_iff₀ (gp j mem)).mp lt)

assert_kernel_only strict_cone
#print axioms Zakharov.Lattice.strict_cone
end Zakharov.Lattice
