import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessChart
import TetraStereo.Engine.RingRotorRefWitnessAttach

/-! # Helmert coordinates symmetric in all sites except an anchor -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

namespace Chart
variable {h : ℝ}

def offset (T : Finset Ω) (h : ℝ) : ℝ := (h-1) / (T.card+1:ℝ)

def axis (T : Finset Ω) (d : Ω) (h : ℝ) (i : Ω) : Ω → ℝ :=
  (Pi.single i 1 : Ω → ℝ) - h • (Pi.single d 1 : Ω → ℝ) + offset T h • (∑ j ∈ insert d T, (Pi.single j 1 : Ω → ℝ))

omit [Fintype Ω] in
theorem axis_on {a : Ω} (ha : a ∈ insert d T) (h : ℝ) (i : Ω) :
    axis T d h i a = (if a = i then 1 else 0) - (if a = d then h else 0) + offset T h := by
  simp [axis,Finset.sum_apply,Pi.single_apply,ha,mul_ite]

omit [Fintype Ω] in
theorem axis_sum (hd : d ∉ T) (hi : a ∈ T) (h : ℝ) :
    ∑ j ∈ insert d T, axis T d h a j = 0 := by
  have e (j) (hj : j ∈ insert d T) := axis_on hj h a
  rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [hd,hi,offset,Finset.card_insert_of_notMem]
  field_simp
  ring

theorem axis_dot (T : Finset Ω) (d : Ω) (h : ℝ) (i : Ω) (x : Ω → ℝ) :
    axis T d h i ⬝ᵥ x = x i - h * x d + offset T h * (∑ j ∈ insert d T, x j) := by
  rw [axis,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,sum_dotProduct]
  simp

theorem axis_orth (hd : d ∉ T) (hi : a ∈ T) (hj : b ∈ T) (hh : (T.card:ℝ)*h^2+2*h=1) :
    axis T d h a ⬝ᵥ axis T d h b = if a = b then 1 else 0 := by
  have ne : a ≠ d := fun e => hd (e ▸ hi)
  have ne' : d ≠ b := fun e => hd (e.symm ▸ hj)
  rw [axis_dot,axis_sum hd hj,axis_on (Finset.mem_insert_of_mem hi),
    axis_on (Finset.mem_insert_self d T),if_neg ne,if_neg ne',if_pos rfl,offset]
  field_simp
  linear_combination hh

end Chart

def same (S : Finset Ω) (t : ℝ) : Prop := ∀ i ∈ S, B.c i = t

omit [DecidableEq ι] in
theorem edge_axis (hd : d ∉ T) {h t : ℝ} (ht : B.same (insert d T) t) {i : Ω}
    {j : ι} (hj : j ∈ B.edges T) :
    (B.vec j ⬝ᵥ Chart.axis T d h i)^2 =
      if B.l j = i ∨ B.r j = i then t^2 else 0 := by
  obtain ⟨l,r⟩ := B.mem_edges.mp hj
  have dl : B.l j ≠ d := fun e => hd (e ▸ l)
  have dr : B.r j ≠ d := fun e => hd (e ▸ r)
  rw [dot_vec,ht _ (Finset.mem_insert_of_mem l),ht _ (Finset.mem_insert_of_mem r),
    Chart.axis_on (Finset.mem_insert_of_mem l),Chart.axis_on (Finset.mem_insert_of_mem r),
    if_neg dl,if_neg dr]
  have ne := B.apart j
  split_ifs <;> first | (exfalso; tauto) | (exfalso; grind) | ring

theorem star_axis {h t : ℝ} (ht : B.same (insert d T) t) (hd : d ∉ T) {i : Ω} (hi : i ∈ T)
    {j : ι} (hj : j ∈ B.fresh T d) :
    (B.vec j ⬝ᵥ Chart.axis T d h i)^2 =
      t^2 * (if i = B.neighbor d j then (1+h)^2 else h^2) := by
  obtain ⟨ha,he⟩ := B.corner hj
  have dn : B.neighbor d j ≠ d := fun e => hd (e ▸ ha)
  have di : d ≠ i := fun e => hd (e.symm ▸ hi)
  rw [dot_vec]
  rcases he with ⟨p,q⟩|⟨q,p⟩ <;>
    rw [p,q,ht _ (Finset.mem_insert_self _ _),ht _ (Finset.mem_insert_of_mem ha),
      Chart.axis_on (Finset.mem_insert_of_mem ha),Chart.axis_on (Finset.mem_insert_self d T),
      if_neg di,if_pos rfl,if_neg dn] <;>
    by_cases e : i = B.neighbor d j
  all_goals first | (rw [if_pos e,if_pos e.symm]; ring) | (rw [if_neg e,if_neg (Ne.symm e)]; ring)

assert_kernel_only Chart.axis
assert_kernel_only Chart.axis_on
assert_kernel_only Chart.axis_sum
assert_kernel_only Chart.axis_dot
assert_kernel_only Chart.axis_orth
assert_kernel_only same
assert_kernel_only edge_axis
assert_kernel_only star_axis
end TetraStereo.Engine.RingSaddle.Passage.Network
end
