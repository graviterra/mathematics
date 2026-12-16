import TetraStereo.Combinatorics.ShortTransportReadout
import TetraStereo.Combinatorics.ShortTransportEscape
import TetraStereo.Combinatorics.ShortTransportGlobal

/-!
# A local readout that cannot be made global on the same points

Four labels form two parallel fibers. Inside a single fiber its scale can
be inverted to produce a binary reading. A prime-valued affine reading on
both fibers would have to absorb a scale outside the prime field.
-/
namespace Zakharov.Transport
open Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

def tilted (α : K) (s : Fin 2 × Fin 2) : Fin 5 → K :=
  ![(s.1.val : K),(if s.1 = 0 then 1 else α) * s.2.val,0,0,0]

private theorem bit_sum {g : Fin p → Fin 2} {i j : Fin p} (h : g i ≠ g j) :
    (∑ k, ((g k).val : ZMod p)) ≠ 0 := by
  intro zero
  have dvd : p ∣ ∑ k, (g k).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum] using zero
  obtain ⟨s,hs,t,ht⟩ : ∃ s, (g s).val = 0 ∧ ∃ t, (g t).val = 1 := by
    by_cases hi : (g i).val = 0
    · exact ⟨i,hi,j,by omega⟩
    · exact ⟨j,by omega,i,by omega⟩
  have pos : 0 < ∑ k, (g k).val :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨t,mem_univ _,by omega⟩
  have lt : ∑ k, (g k).val < ∑ _ : Fin p, 1 :=
    sum_lt_sum (fun k _ => by omega) ⟨s,mem_univ _,by omega⟩
  exact (Nat.le_of_dvd pos dvd).not_gt (by simpa using lt)

theorem tilted_readout {α : K} (ha : α ≠ 0) : Readout p (tilted α) := by
  rintro f ⟨i,j,hij⟩
  by_cases h : ∀ k, (f k).1 = (f i).1
  · have ne : (f i).2 ≠ (f j).2 := fun e => hij (Prod.ext (h j).symm e)
    let a : K := if (f i).1 = 0 then 1 else α
    have na : a ≠ 0 := by unfold a; split <;> simp [ha]
    refine ⟨fun k => (f k).2.val,⟨0,fun l => if l = 1 then a⁻¹ else 0,fun k => ?_⟩,
      bit_sum (g:=fun k => (f k).2) ne⟩
    simp [ite_mul,tilted,h k,show (if (f i).1 = 0 then 1 else α) = a from rfl,na]
  · push_neg at h
    obtain ⟨k,hk⟩ := h
    refine ⟨fun k => (f k).1.val,⟨0,fun l => if l = 0 then 1 else 0,fun k => ?_⟩,
      bit_sum (g:=fun k => (f k).1) hk⟩
    simp [ite_mul,tilted]

private theorem collapse {α : K} (ha : α ∉ Set.range (algebraMap (ZMod p) K))
    (r : Fin 2 × Fin 2 → ZMod p) (c : K) (u : Fin 5 → K)
    (e : ∀ i, algebraMap (ZMod p) K (r i) = c + ∑ j, u j * tilted α i j) :
    r (0,0) = r (0,1) := by
  by_contra ne
  have d : r (0,1) - r (0,0) ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  let φ := algebraMap (ZMod p) K
  have nz := (map_ne_zero_iff φ φ.injective).mpr d
  have first : φ (r (0,1) - r (0,0)) = u 1 := by
    rw [map_sub]
    simp [φ,e,Fin.sum_univ_succ,tilted]
  have second : φ (r (1,1) - r (1,0)) = u 1 * α := by
    rw [map_sub]
    simp [φ,e,Fin.sum_univ_succ,tilted]
  apply ha
  refine ⟨(r (1,1) - r (1,0)) / (r (0,1) - r (0,0)),?_⟩
  change φ _ = α
  rw [map_div₀,div_eq_iff nz,first,second,mul_comm]

theorem tilted_not_global {α : K} (ha : α ∉ Set.range (algebraMap (ZMod p) K)) :
    ¬ Global p (tilted α) := by
  intro h
  let i : Fin p := ⟨0,(Fact.out : p.Prime).pos⟩
  let j : Fin p := ⟨1,(Fact.out : p.Prime).one_lt⟩
  have ne : j ≠ i := by simp [i,j]
  let f (k : Fin p) : Fin 2 × Fin 2 := if k = i then (0,0) else (0,1)
  obtain ⟨r,⟨c,u,he⟩,bad⟩ := h f ⟨i,j,by simp [f,ne]⟩
  have eq (k) : r (f k) = r (0,1) := by
    simp [f,apply_ite r,collapse ha r c u he]
  exact bad (by simp [eq,nsmul_eq_mul])

/-- The same four-point configuration separates the two conditions in
each characteristic. This is a statement about fixed coordinates. -/
theorem tilted_gap (p : ℕ) [Fact p.Prime] :
    ∃ α : AlgebraicClosure (ZMod p), Readout p (tilted α) ∧ ¬ Global p (tilted α) := by
  obtain ⟨α,_,h⟩ := escape (p:=p) (e:=1) (by decide)
  have ha : α ∉ Set.range (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) := by
    rintro ⟨a,rfl⟩
    apply h
    rw [pow_one,← map_pow,ZMod.pow_card]
  exact ⟨α,tilted_readout (fun e => ha ⟨0,(map_zero _).trans e.symm⟩),tilted_not_global ha⟩

assert_kernel_only tilted_readout
assert_kernel_only tilted_not_global
assert_kernel_only tilted_gap
#print axioms Zakharov.Transport.tilted_gap
end Zakharov.Transport
