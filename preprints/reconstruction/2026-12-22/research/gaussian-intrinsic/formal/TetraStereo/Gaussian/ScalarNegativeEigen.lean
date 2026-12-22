import TetraStereo.Gaussian.ScalarNegativeRecurrence
import TetraStereo.Gaussian.ScalarNegativeCase

/-!
# Graviterra — the two gates and the three spectral components

Each gate deletes a single copy, and the two gates together delete
two. The candidate has two nonzero eigenspaces supported on single
copies, while the smallest named superspaces used for their histories
are the opposite gates.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat Shear ScalarTerms ScalarTable ScalarIteration

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "W" => V Five u hu
local notation "S" => model Five u hu
local notation "X" => candidate u hu
local notation "B" => broadcast (I := Five) u hu
local notation "M" => mask (I := Five) u hu

theorem gate_size (i : Five) : rank (gate u hu i) = 4/5 := by
  let A := (univ : Set (Unit → W))
  have a : (ambient S).alg.has A := (ambient S).alg.full
  have p : part (act (B i) Unit) A = gate u hu i := by
    ext x
    exact ⟨fun h => congrFun h.2 (),fun h => ⟨mem_univ _,funext fun _ => h⟩⟩
  have n : rank A = rank (diagonal A i) + rank (part (act (B i) Unit) A) :=
    nullity (ranks S) (act_has (broadcast_graph u hu i)) a
  have d := diagonal_rank a (fun _ _ _ => mem_univ _) i
  change (Fintype.card Five : ℝ) * rank (diagonal A i) = rank A at d
  have f : rank A = (Fintype.card Unit : ℝ) := (ranks S).whole
  rw [p,f] at n
  rw [f] at d
  norm_num [Five] at d n
  linarith only [d,n]

theorem gate_joint : rank (gate u hu 0 ∩ gate u hu 1) = 3/5 := by
  have e : plus (gate u hu 0) (gate u hu 1) = univ := by
    apply eq_univ_of_forall
    intro v
    let w := M {0} ∘ v
    refine ⟨v-w,?_,w,?_,sub_add_cancel _ _⟩
    · change B 0 (v () - M {0} (v ())) = 0
      rw [map_sub,at_mask u hu _ (Finset.mem_singleton_self 0),sub_self]
    exact off_mask u hu _ (show (1 : Five) ∉ ({0} : Finset Five) by decide)
  have t (i : Five) : Named (gate u hu i) := gate_has u hu (broadcast_graph u hu i)
  have m : rank (plus (gate u hu 0) (gate u hu 1)) + rank (gate u hu 0 ∩ gate u hu 1) =
      rank (gate u hu 0) + rank (gate u hu 1) := modular (ranks S) (t 0) (t 1)
  have f : rank (univ : Set (Unit → W)) = (Fintype.card Unit : ℝ) := (ranks S).whole
  rw [e,f,Fintype.card_unit,Nat.cast_one,gate_size,gate_size] at m
  linarith only [m]

theorem mask_kernel (i : Five) {v : W} (h : B i v = 0) : M {i} v = 0 := by
  apply separate u hu
  intro j
  by_cases e : j = i
  · subst j
    rw [at_mask u hu _ (Finset.mem_singleton_self i),h]
  exact off_mask u hu _ (Finset.mem_singleton.not.mpr e)

theorem simple_part (x : W) : M {0} (X x) = M {0} x := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply mask_kernel
  rw [map_sub,first_value,sub_self]

theorem double_part (x : W) : M {1} (X x) = M {1} x + M {1} x := by
  apply sub_eq_zero.mp
  rw [← map_add,← map_sub]
  apply mask_kernel
  rw [map_sub,second_value,map_add,sub_self]

theorem vanishing_part (x : W) :
    (fun _ => x - M {0} x - M {1} x) ∈ gate u hu 0 ∩ gate u hu 1 := by
  constructor
  · change B 0 (x - M {0} x - M {1} x) = 0
    rw [map_sub,map_sub,at_mask u hu _ (Finset.mem_singleton_self 0),
      off_mask u hu _ (show (0 : Five) ∉ ({1} : Finset Five) by decide),sub_self,sub_zero]
  change B 1 (x - M {0} x - M {1} x) = 0
  rw [map_sub,map_sub,at_mask u hu _ (Finset.mem_singleton_self 1),
    off_mask u hu _ (show (1 : Five) ∉ ({0} : Finset Five) by decide),sub_zero,sub_self]

variable [Module ℚ (V Five u hu)]

theorem powers (x : W) (n : ℕ) :
    X^[n+1] x = M {0} x + (2:ℚ)^(n+1) • M {1} x := by
  induction n generalizing x with
  | zero =>
    rw [pow_one,two_smul,← add_assoc]
    rfl
  | succ n ih =>
    rw [iterate_succ_apply,ih,simple_part,double_part,pow_succ (2:ℚ) (n+1),mul_smul,two_smul]

theorem old_gate {i : Five} (h : i = 0 ∨ i = 1) :
    (tests u hu).completed.has (gate u hu i) :=
  (tests u hu).seen _ (h.imp (congrArg (gate u hu)) (congrArg (gate u hu)))

theorem lower (q : ℝ) (hq : 1 ≤ q) :
    (q-1)*(3/5) ≤ History.curve (tests u hu).completed X q := by
  rw [← gate_joint u hu]
  exact null_line (tests u hu).inside (tests u hu).closed (candidate_keeps u hu)
    (tests u hu).linear ((tests u hu).completed.cap (old_gate u hu (.inl rfl))
      (old_gate u hu (.inr rfl))) (fun _ h => placed u hu h.1 h.2) hq

theorem upper_line (q : ℝ) (hq : 1 ≤ q) :
    q - 11/5 ≤ History.curve (tests u hu).completed X q := by
  have a := old_gate u hu (i := 0) (.inl rfl)
  have b := old_gate u hu (i := 1) (.inr rfl)
  have e : (11:ℝ)/5 =
      rank (gate u hu 0 ∩ gate u hu 1) + rank (gate u hu 1) + rank (gate u hu 0) := by
    rw [gate_joint,gate_size,gate_size]
    norm_num
  rw [e]
  refine expansion_line (tests u hu).inside (tests u hu).closed (candidate_keeps u hu)
    (tests u hu).linear ((tests u hu).completed.cap a b) b a ?_ hq
  intro x
  refine ⟨_,M {0} x,M {1} x,vanishing_part u hu x,
    off_mask u hu _ (show (1 : Five) ∉ ({0} : Finset Five) by decide),
    off_mask u hu _ (show (0 : Five) ∉ ({1} : Finset Five) by decide),?_⟩
  intro n
  cases n with
  | zero => simp; abel
  | succ n => rw [powers,if_neg (Nat.succ_ne_zero _),zero_add]

#print axioms gate_size
#print axioms gate_joint
#print axioms mask_kernel
#print axioms simple_part
#print axioms double_part
#print axioms vanishing_part
#print axioms powers
#print axioms old_gate
#print axioms lower
#print axioms upper_line

end Graviterra.Gaussian.Cycle.Fork
end
