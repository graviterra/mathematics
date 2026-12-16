import TetraStereo.Combinatorics.ShortKernelFive

/-!
# Small integral generators of the rational kernel on 48 labels

Adjoin coordinate equations to force zeros off a chosen support. Whenever
one remaining coordinate can be nonzero, a maximal minor gives an
integral witness of bounded height. Subtracting a rational multiple of
that witness eliminates the coordinate. At most one generator is needed
for each label, with no lower bound on the rank of the given matrix.
-/

namespace Zakharov.Link
open Finset
open scoped Classical
set_option exponentiation.threshold 2685

variable {I : Type} [Fintype I]

private abbrev J := Fin 48
private def rational (v : J → ℤ) : J → ℚ := fun j => v j
private def inside (s : Finset J) (x : J → ℚ) := ∀ j, j ∉ s → x j = 0

private theorem cost :
    (Fintype.card J).factorial * (2^2685) ^ Fintype.card J ≤ 2^130000 := by
  rw [Fintype.card_fin]
  have h : (48 : ℕ).factorial ≤ (2^6)^48 :=
    (Nat.factorial_le_pow 48).trans (Nat.pow_le_pow_left (by decide) _)
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact Last.power (by decide)

/-- Appended unit rows preserve every required zero coordinate. -/
private theorem pivot (A : Matrix I J ℤ) (hA : ∀ i j, (A i j).natAbs ≤ 2^2685)
    (s : Finset J) (k : J) (x : J → ℚ)
    (hx : x ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin)
    (hz : inside s x) (hk : x k ≠ 0) :
    ∃ v : J → ℤ, (∀ j, (v j).natAbs ≤ 2^130000) ∧
      rational v ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin ∧
      inside s (rational v) ∧ rational v k ≠ 0 := by
  let B : Matrix (I ⊕ ↥sᶜ) J ℤ := Matrix.of fun i j =>
    Sum.elim (fun a => A a j) (fun a => if a.val = j then 1 else 0) i
  let g : J → ℤ := fun j => if j = k then 1 else 0
  have h1 : 1 ≤ (2:ℕ)^2685 := Nat.one_le_pow _ _ (by decide)
  have hb (i j) : (B i j).natAbs ≤ 2^2685 := by
    cases i with
    | inl i => exact hA i j
    | inr i =>
      change (if i.val = j then (1:ℤ) else 0).natAbs ≤ _
      split
      · exact h1
      · exact Nat.zero_le _
  have he (i) : ∑ j, (B i j : ℚ) * x j = 0 := by
    cases i with
    | inl i => exact congrFun (LinearMap.mem_ker.mp hx) i
    | inr i => simpa [B,ite_mul] using hz i.val (mem_compl.mp i.property)
  have hg : ∑ j, (g j : ℚ) * x j ≠ 0 := by simpa [g,ite_mul] using hk
  obtain ⟨v,hv,ne,bd⟩ := SmallLinear.separate B g h1 hb x he hg
  refine ⟨v,fun j => (bd j).trans cost,?_,?_,?_⟩
  · apply LinearMap.mem_ker.mpr
    funext i
    have q : ∑ j, A i j * v j = 0 := hv (.inl i)
    change ∑ j, (A i j : ℚ) * (v j : ℚ) = 0
    exact_mod_cast q
  · intro j hj
    have q := hv (.inr ⟨j,mem_compl.mpr hj⟩)
    have eq : v j = 0 := by simpa [B,Matrix.row,dotProduct,ite_mul] using q
    simp [rational,eq]
  · have q : v k ≠ 0 := by simpa [dotProduct,g,ite_mul] using ne
    simpa [rational] using q

private theorem generate (A : Matrix I J ℤ) (hA : ∀ i j, (A i j).natAbs ≤ 2^2685)
    (s : Finset J) :
    ∃ F : Finset (J → ℤ), F.card ≤ s.card ∧
      (∀ v ∈ F, (∀ j, (v j).natAbs ≤ 2^130000) ∧
        rational v ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin) ∧
      ∀ x ∈ LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin, inside s x →
        x ∈ Submodule.span ℚ (rational '' (F : Set (J → ℤ))) := by
  let K := LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅,le_rfl,fun _ h => False.elim (notMem_empty _ h),fun x _ hs => ?_⟩
    have eq : x = 0 := funext fun j => hs j (notMem_empty _)
    rw [eq]
    exact Submodule.zero_mem _
  | @insert k s hk ih =>
    obtain ⟨F,hF,hb,hsp⟩ := ih
    by_cases h : ∃ x ∈ K, inside (insert k s) x ∧ x k ≠ 0
    · obtain ⟨x,hx,hs,hn⟩ := h
      obtain ⟨v,bv,hv,sv,nv⟩ := pivot A hA _ k x hx hs hn
      refine ⟨insert v F,?_,?_,fun y hy sy => ?_⟩
      · rw [card_insert_of_notMem hk]
        exact (card_insert_le _ _).trans (Nat.succ_le_succ hF)
      · intro w hw
        rcases mem_insert.mp hw with rfl|hw
        · exact ⟨bv,hv⟩
        · exact hb w hw
      · let c := y k / rational v k
        have sub : y - c • rational v ∈ K := K.sub_mem hy (K.smul_mem c hv)
        have zero : inside s (y - c • rational v) := by
          intro j hj
          by_cases eq : j = k
          · subst j
            simp [c,div_mul_cancel₀ _ nv]
          · have hj' : j ∉ insert k s := by simp [eq,hj]
            simp [sy j hj',sv j hj']
        let V := Submodule.span ℚ (rational '' (↑(insert v F) : Set (J → ℤ)))
        have le : Submodule.span ℚ (rational '' (F : Set (J → ℤ))) ≤ V := by
          apply Submodule.span_mono
          rintro _ ⟨w,hw,rfl⟩
          exact ⟨w,mem_insert_of_mem hw,rfl⟩
        have mem : rational v ∈ V := Submodule.subset_span ⟨v,mem_insert_self _ _,rfl⟩
        simpa only [sub_add_cancel] using V.add_mem (le (hsp _ sub zero)) (V.smul_mem c mem)
    · refine ⟨F,hF.trans (card_le_card (subset_insert _ _)),hb,fun x hx hs => hsp x hx ?_⟩
      intro j hj
      by_cases eq : j = k
      · subst j
        exact not_not.mp fun ne => h ⟨x,hx,hs,ne⟩
      · exact hs j (by simp [eq,hj])

theorem small_kernel (A : Matrix I (Fin 48) ℤ) (hA : ∀ i j, (A i j).natAbs ≤ 2^2685) :
    ∃ F : Finset (Fin 48 → ℤ), (∀ v ∈ F, ∀ j, (v j).natAbs ≤ 2^130000) ∧
      Submodule.span ℚ ((fun v : Fin 48 → ℤ => fun j => (v j : ℚ)) '' (F : Set (Fin 48 → ℤ))) =
        LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin := by
  obtain ⟨F,_,hb,hs⟩ := generate A hA univ
  refine ⟨F,fun v hv => (hb v hv).1, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (hb v hv).2
  · exact fun x hx => hs x hx (fun j hj => False.elim (hj (mem_univ j)))

assert_kernel_only small_kernel
#print axioms Zakharov.Link.small_kernel
end Zakharov.Link
