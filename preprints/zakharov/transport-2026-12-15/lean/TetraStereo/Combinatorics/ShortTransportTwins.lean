import TetraStereo.Combinatorics.ShortTransportExample

/-!
# Local readings on two copies of a four-dimensional maximizer

The first coordinate identifies the copy. On each copy separately the
other coordinates recover a prime-field hollow configuration. A global
reading must have values in the prime field on *both* copies. Their
different scales then force the reading to be constant on each copy.
-/
namespace Zakharov.Transport
open Finset EmptySimplexPacking

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {ι : Type} {Y : ι → Fin 4 → ZMod p} {α : K}

def twins (Y : ι → Fin 4 → ZMod p) (α : K) (s : Fin 2 × ι) : Fin 5 → K :=
  Fin.cons (s.1.val : K) (fun j : Fin 4 =>
    (if s.1 = 0 then 1 else α) * algebraMap (ZMod p) K (Y s.2 j))

theorem twins_readout (hY : Hollow p Y) (ha : α ≠ 0) : Readout p (twins Y α) := by
  rintro f ⟨i,j,hij⟩
  by_cases h : ∀ k, (f k).1 = (f i).1
  · have ne : (∑ k, Y (f k).2) ≠ 0 := by
      intro hz
      exact hij (Prod.ext (h j).symm (hY (fun k => (f k).2) hz i j))
    obtain ⟨l,hl⟩ := Function.ne_iff.mp ne
    let a : K := if (f i).1 = 0 then 1 else α
    have na : a ≠ 0 := by unfold a; split <;> simp [ha]
    refine ⟨fun k => Y (f k).2 l,⟨0,fun t => if t = l.succ then a⁻¹ else 0,fun k => ?_⟩,
      by simpa only [sum_apply,Pi.zero_apply] using hl⟩
    simp [ite_mul,twins,h k,show (if (f i).1 = 0 then 1 else α) = a from rfl,na]
  · push_neg at h
    obtain ⟨k,hk⟩ := h
    let g : Fin p → Fin 2 × Fin 2 := fun t => ((f t).1,0)
    obtain ⟨r,⟨c,u,e⟩,hr⟩ := tilted_readout (p:=p) (one_ne_zero : (1:K) ≠ 0)
      g ⟨k,i,fun he => hk (congrArg (fun t : Fin 2 × Fin 2 => t.1) he)⟩
    refine ⟨r,⟨c,fun t => if t = 0 then u 0 else 0,fun t => ?_⟩,hr⟩
    rw [e]
    simp [g,tilted,twins,Fin.sum_univ_succ]

/-- Every prime-valued affine reading of the complete configuration factors
through the two-element set of copies. The original points are arbitrary. -/
theorem twins_collapse (ha : α ∉ Set.range (algebraMap (ZMod p) K))
    (r : Fin 2 × ι → ZMod p) (c : K) (u : Fin 5 → K)
    (he : ∀ s, algebraMap (ZMod p) K (r s) = c + ∑ j, u j * twins Y α s j)
    (b : Fin 2) (i j : ι) : r (b,i) = r (b,j) := by
  let φ := algebraMap (ZMod p) K
  have copy (t : ι) : φ (r (1,t)) = c + u 0 + α * (φ (r (0,t)) - c) := by
    simp [φ,he,twins,Fin.sum_univ_succ]
    ring
  have eq : φ (r (1,i) - r (1,j)) = α * φ (r (0,i) - r (0,j)) := by
    rw [map_sub,map_sub,copy,copy]
    ring
  have h0 : r (0,i) = r (0,j) := by
    by_contra ne
    have nz := (map_ne_zero_iff φ φ.injective).mpr (sub_ne_zero.mpr ne)
    apply ha
    refine ⟨(r (1,i) - r (1,j)) / (r (0,i) - r (0,j)),?_⟩
    change φ _ = α
    rw [map_div₀,div_eq_iff nz,eq]
  fin_cases b
  · exact h0
  · apply φ.injective
    change φ (r (1,i)) = φ (r (1,j))
    rw [copy,copy,h0]

theorem twins_not_global [Nontrivial ι] (ha : α ∉ Set.range (algebraMap (ZMod p) K)) :
    ¬ Global p (twins Y α) := by
  intro h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne ι
  let i : Fin p := ⟨0,(Fact.out : p.Prime).pos⟩
  let j : Fin p := ⟨1,(Fact.out : p.Prime).one_lt⟩
  have ne : j ≠ i := by simp [i,j]
  let f (k : Fin p) : Fin 2 × ι := (0,if k = i then x else y)
  obtain ⟨r,⟨c,u,he⟩,bad⟩ := h f ⟨i,j,by simp [f,ne,hxy]⟩
  have eq (k) : r (f k) = r (0,y) := twins_collapse ha r c u he 0 _ y
  exact bad (by simp [eq,nsmul_eq_mul])

theorem twins_gap (ha : α ∉ Set.range (algebraMap (ZMod p) K)) :
    ∃ X : Fin (2 * weak p 4) → Fin 5 → K, Readout p X ∧ ¬ Global p X := by
  have lo : 2^4 ≤ weak p 4 := le_csSup (wBounded Fact.out 4) (Link.cube p 4)
  letI : Nontrivial (Fin (weak p 4)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨Z,hZ⟩ := weakAttained (Fact.out : p.Prime) 4
  let e : Fin (2 * weak p 4) ≃ Fin 2 × Fin (weak p 4) := Fintype.equivOfCardEq (by simp)
  refine ⟨twins Z α ∘ e,?_,?_⟩
  · rintro f ⟨i,j,hij⟩
    have nz : α ≠ 0 := fun h => ha ⟨0,(map_zero _).trans h.symm⟩
    exact twins_readout hZ nz (e ∘ f) ⟨i,j,fun he => hij (e.injective he)⟩
  · intro h
    apply twins_not_global (Y:=Z) ha
    rintro f ⟨i,j,hij⟩
    obtain ⟨r,⟨c,u,he⟩,hr⟩ := h (e.symm ∘ f) ⟨i,j,fun h => hij (e.symm.injective h)⟩
    exact ⟨r ∘ e.symm,⟨c,u,fun t => by simpa using he (e.symm t)⟩,hr⟩

theorem twins_closed (p : ℕ) [Fact p.Prime] :
    ∃ X : Fin (2 * weak p 4) → Fin 5 → AlgebraicClosure (ZMod p),
      Readout p X ∧ ¬ Global p X := by
  obtain ⟨α,_,h⟩ := escape (p:=p) (e:=1) (by decide)
  apply twins_gap (α:=α)
  rintro ⟨a,rfl⟩
  apply h
  rw [pow_one,← map_pow,ZMod.pow_card]

assert_kernel_only twins_readout
assert_kernel_only twins_collapse
assert_kernel_only twins_not_global
assert_kernel_only twins_gap
assert_kernel_only twins_closed
#print axioms Zakharov.Transport.twins_closed
end Zakharov.Transport
