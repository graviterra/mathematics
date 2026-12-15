import TetraStereo.Combinatorics.EmptySimplexGeometry
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The actual difference lattice and its quotient by the edges

An edge is the difference of two homogeneous vertices. No invariant-factor
presentation or quotient-size equality is assumed.
-/
namespace EmptySimplex
open Finset
variable {n : ℕ}

def difference (S : Simplex n) : AddSubgroup (Fin n → ℤ) where
  carrier := {x | (∑ i, x i) = 0 ∧ (fun i ↦ (x i : ZMod S.D)) ∈ S.H}
  zero_mem' := by simp; exact S.H.zero_mem
  add_mem' := by
    rintro x y ⟨hx,mx⟩ ⟨hy,my⟩
    refine ⟨by simp [sum_add_distrib,hx,hy], ?_⟩
    simpa only [Pi.add_apply,Int.cast_add] using S.H.add_mem mx my
  neg_mem' := by
    rintro x ⟨hx,mx⟩
    refine ⟨by simp [sum_neg_distrib,hx], ?_⟩
    simpa only [Pi.neg_apply,Int.cast_neg] using S.H.neg_mem mx

def quotientMap (S : Simplex n) : difference S →+ S.H where
  toFun x := ⟨fun i ↦ (x.val i : ZMod S.D),x.property.2⟩
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def basisVec (i j : Fin n) : ℤ := if j = i then 1 else 0

theorem onto (S : Simplex n) (o : Fin n) : Function.Surjective (quotientMap S) := by
  intro c
  let v : Fin n → ℤ := fun i ↦ (c.val i).val
  let L : ℤ := ∑ i, v i
  have hz : (L : ZMod S.D) = 0 := by simpa [L,v] using S.degree c.val c.property
  let x : Fin n → ℤ := fun i ↦ v i - L * basisVec o i
  have he : (fun i ↦ (x i : ZMod S.D)) = c.val := by
    ext i
    simp [x,v,hz]
  have hm : x ∈ difference S := by
    refine ⟨?_, he ▸ c.property⟩
    simp [x, sum_sub_distrib, basisVec,L]
  exact ⟨⟨x,hm⟩, Subtype.ext he⟩

def edge (S : Simplex n) (o i : Fin n) : difference S :=
  ⟨fun j ↦ (S.D : ℤ) * (basisVec i j - basisVec o j), by
    refine ⟨?_,?_⟩
    · simp [← mul_sum, sum_sub_distrib, basisVec]
    · simp; exact S.H.zero_mem⟩

def edges (S : Simplex n) (o : Fin n) := AddSubgroup.closure (Set.range (edge S o))

theorem kernel_edges (S : Simplex n) (o : Fin n) :
    (quotientMap S).ker = edges S o := by
  apply le_antisymm
  · intro x hx
    have he : (quotientMap S) x = 0 := hx
    have hd (i : Fin n) : (S.D : ℤ) ∣ x.val i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrArg Subtype.val he) i)
    choose w hw using hd
    have eq : x = ∑ i, w i • edge S o i := by
      apply Subtype.ext
      have he' := map_sum (difference S).subtype (fun i ↦ w i • edge S o i) univ
      rw [show (↑(∑ i, w i • edge S o i) : Fin n → ℤ) =
        ∑ i, (difference S).subtype (w i • edge S o i) from he']
      funext j
      let ev : (Fin n → ℤ) →+ ℤ := ⟨⟨fun z ↦ z j,rfl⟩,fun _ _ ↦ rfl⟩
      change x.val j = ev (∑ i, (difference S).subtype (w i • edge S o i))
      rw [map_sum]
      have ht : ∀ i, ev ((difference S).subtype (w i • edge S o i)) =
          x.val i * (basisVec i j - basisVec o j) := by
        intro i
        change w i • ((S.D : ℤ) * (basisVec i j - basisVec o j)) = _
        rw [hw i,zsmul_eq_mul,Int.cast_id]
        ring
      simp_rw [ht,mul_sub]
      rw [sum_sub_distrib, ← sum_mul, x.property.1]
      simp [basisVec]
    rw [eq]
    exact AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure
      (Set.mem_range_self i)) _
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    change quotientMap S (edge S o i) = 0
    ext j
    simp [quotientMap,edge]

theorem edge_quotient (S : Simplex n) (o : Fin n) :
    Nonempty ((difference S ⧸ edges S o) ≃+ ↥S.H) := by
  rw [← kernel_edges S o]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective (quotientMap S) (onto S o)⟩

assert_kernel_only onto
assert_kernel_only kernel_edges
assert_kernel_only edge_quotient

end EmptySimplex
