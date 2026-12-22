import TetraStereo.Engine.RingRotorRefMultiGridDifference

/-!
# Two disjoint interlaced grids of positive profiles

Each block of 2r consecutive inverse squared scales splits into two
probability measures on r nodes.  The difference of the two leading
unmatched moments is independent of the translation of the block.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Sharp

open Finset

namespace Grid

theorem node_inj (t b : ℕ) : Function.Injective (node t b) := by
  intro i j eq
  unfold node at eq
  have h : 2*i+b = 2*j+b := Nat.cast_injective (add_left_cancel eq)
  omega

def mass (r t b : ℕ) : ℝ → ℝ :=
  Function.extend (node (t+1) b) (fun i => weight r b i / denom r) 0

theorem mass_at (r t b i : ℕ) :
    mass r t b (node (t+1) b i) = weight r b i / denom r :=
  (node_inj (t+1) b).extend_apply _ _ _

def grid (r t b : ℕ) (hr : 1 ≤ r) (hb : b ≤ 1) : Profile where
  nodes := (range r).image (node (t+1) b)
  mass := mass r t b
  pos := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    unfold node
    positivity
  positive := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [mass_at]
    exact div_pos (weight_pos hb hi) (denom_pos r hr)
  total := by
    rw [sum_image (node_inj _ _).injOn]
    simp only [mass_at, div_eq_mul_inv]
    rw [← sum_mul, total r b hr hb, mul_inv_cancel₀ (denom_pos r hr).ne']

theorem card (r t b : ℕ) (hr : 1 ≤ r) (hb : b ≤ 1) :
    (grid r t b hr hb).nodes.card = r := by
  rw [grid,card_image_of_injective _ (node_inj _ _),card_range]

theorem moment (r t b j : ℕ) (hr : 1 ≤ r) (hb : b ≤ 1) :
    (grid r t b hr hb).mom j = raw r (t+1) b j / denom r := by
  simp only [Profile.mom,ScaleMoments.moment,grid,raw]
  rw [sum_image (node_inj _ _).injOn, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i _ => by rw [mass_at,div_eq_mul_inv,mul_right_comm]

theorem equal (r t j : ℕ) (hr : 1 ≤ r) (hj : j < 2*r-1) :
    (grid r t 0 hr (by decide)).mom j = (grid r t 1 hr le_rfl).mom j := by
  rw [moment,moment,lower r (t+1) j hr hj]

theorem gap (r t : ℕ) (hr : 1 ≤ r) :
    (grid r t 1 hr le_rfl).mom (2*r-1) - (grid r t 0 hr (by decide)).mom (2*r-1) =
      ((2*r-1).factorial : ℝ) / denom r := by
  rw [moment,moment,← sub_div,top r (t+1) hr]

theorem node_mem {r t b : ℕ} {hr : 1 ≤ r} {hb : b ≤ 1} {u : ℝ}
    (hu : u ∈ (grid r t b hr hb).nodes) :
    ∃ i < r, ((t+1+(2*i+b) : ℕ) : ℝ) = u := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact ⟨i,mem_range.mp hi,by rw [Nat.cast_add]; rfl⟩

assert_kernel_only node_inj
assert_kernel_only mass_at
assert_kernel_only grid
assert_kernel_only card
assert_kernel_only moment
assert_kernel_only equal
assert_kernel_only gap
assert_kernel_only node_mem

end Grid

open Grid

theorem grids (r : ℕ) (hr : 1 ≤ r) : ∃ g : Grids r, 1 ∉ g.O.nodes := by
  refine ⟨⟨grid r 0 0 hr (by decide), grid r 0 1 hr le_rfl,
    grid r (2*r) 0 hr (by decide), grid r (2*r) 1 hr le_rfl,
    Grid.card .., Grid.card .., Grid.card .., Grid.card ..,
    fun j hj => equal r 0 j hr hj, fun j hj => equal r (2*r) j hr hj, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have e := (gap r 0 hr).trans (gap r (2*r) hr).symm
    exact (add_comm _ _).trans (sub_eq_sub_iff_add_eq_add.mp e).symm
  · have pos : 0 < ((2*r-1).factorial : ℝ) / denom r :=
      div_pos (by exact_mod_cast Nat.factorial_pos _) (denom_pos r hr)
    rw [← gap r 0 hr] at pos
    exact (sub_pos.mp pos).ne
  · rw [disjoint_left]
    intro u hu hv
    obtain ⟨i,hi,e⟩ := node_mem hu
    obtain ⟨j,hj,f⟩ := node_mem hv
    have h := Nat.cast_injective (e.trans f.symm)
    omega
  · rw [disjoint_left]
    intro u hu hv
    obtain ⟨i,hi,e⟩ := node_mem hu
    obtain ⟨j,hj,f⟩ := node_mem hv
    have h := Nat.cast_injective (e.trans f.symm)
    omega
  · intro hu
    obtain ⟨i,hi,e⟩ := node_mem (hr := hr) (t := 0) (b := 1) (hb := le_rfl) hu
    rw [← Nat.cast_one (R := ℝ)] at e
    have h := Nat.cast_injective e
    omega

assert_kernel_only grids

end TetraStereo.Engine.RingSaddle.Passage.Sharp
end
