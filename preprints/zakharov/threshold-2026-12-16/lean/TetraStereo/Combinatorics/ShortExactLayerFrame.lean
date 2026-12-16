import TetraStereo.Combinatorics.ShortExactLayerFull

/-!
# Two local directions modulo a shared direction

Start the common frame with the binary direction. If the two lifts
belong to one plane, extend that plane arbitrarily. Otherwise take
both lifts as the other axes.
-/
namespace Zakharov.Transport.Trio
open Specialize.Triple
variable {K : Type} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {d x y : E K}

theorem extend_pair (h : Indep d x) (out : ¬Pair d x y) : Frame d x y := by
  letI := Fintype.ofFinite K
  obtain ⟨n,_,hn⟩ := Specialize.Triple.normal h
  have ny : n y ≠ 0 := mt (hn y).mp out
  intro v
  have mem : Pair d x (v - (n v / n y) • y) := by
    rw [← hn,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ny,sub_self]
  obtain ⟨a,b,e⟩ := mem
  exact ⟨a,b,_,sub_eq_iff_eq_add.mp e⟩

omit [Finite K] in
private theorem supported_axis (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (U : Fin 3 → E K) (i : Fin 3) : Supported p U (U i) :=
  fun _ _ h => h i

theorem layer_frame (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (hx : Indep d x) (hy : Indep d y) :
    ∃ U : Fin 3 → E K, U 0 = d ∧ Frame (U 0) (U 1) (U 2) ∧
      Adapted p U d x ∧ Adapted p U d y := by
  letI := Fintype.ofFinite K
  have left (z : E K) (f : Frame d x z) : Adapted p ![d,x,z] d x :=
    ⟨d,x,z,f,⟨1,0,by simp⟩,⟨0,1,by simp⟩,supported_axis p _ 0,
      supported_axis p _ 1,supported_axis p _ 2⟩
  by_cases mem : Pair d x y
  · obtain ⟨z,hz⟩ := outside d x
    have f := extend_pair hx hz
    obtain ⟨a,b,e⟩ := mem
    have nb : b ≠ 0 := fun h => hy.2 a (by simpa [h] using e)
    have px : Pair d y x := by
      refine ⟨-(b⁻¹*a),b⁻¹,?_⟩
      rw [e,smul_add,inv_smul_smul₀ nb,smul_smul,neg_smul]
      abel
    exact ⟨![d,x,z],rfl,f,left z f,d,x,z,f,⟨1,0,by simp⟩,px,
      supported_axis p _ 0,supported_axis p _ 1,supported_axis p _ 2⟩
  · have f := extend_pair hx mem
    have g : Frame d y x := by
      intro v
      obtain ⟨a,b,c,e⟩ := f v
      exact ⟨a,c,b,by rw [e]; abel⟩
    exact ⟨![d,x,y],rfl,f,left y f,d,y,x,g,⟨1,0,by simp⟩,⟨0,1,by simp⟩,
      supported_axis p _ 0,supported_axis p _ 2,supported_axis p _ 1⟩

assert_kernel_only extend_pair
assert_kernel_only layer_frame
end Zakharov.Transport.Trio
