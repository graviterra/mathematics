import TetraStereo.Combinatorics.ShortLastRank
import TetraStereo.Combinatorics.ShortBuild

/-!
# Completing a family of bounded affine functions

In dimension d+1, any d prescribed integral affine functions independent
modulo constants can be completed by a single coordinate. This neither
requires full dimension nor changes the prescribed rows.
-/
namespace Zakharov.Last
open Short ShortDimension
open scoped Classical

variable {ι κ K : Type} [Field K] {d n k : ℕ}

/-- The first row is constant. The following d rows are the fixed coordinates. -/
def coords (A : Matrix (Fin (d+1)) ι ℤ) (i : ι) (j : Fin d) := A j.succ i

private theorem complete [Fintype ι] (V S : Submodule K (ι → K)) (hs : S ≤ V)
    (h : Module.finrank K V ≤ Module.finrank K S + 1) :
    ∃ y : ι → K, ∀ W : Submodule K (ι → K), S ≤ W → y ∈ W → V ≤ W := by
  by_cases he : V ≤ S
  · exact ⟨0,fun _ hW _ => he.trans hW⟩
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp (show ¬ (V : Set (ι → K)) ⊆ S from he)
  refine ⟨y,fun W hW hw => ?_⟩
  have hlt : S < V ⊓ W :=
    lt_of_le_not_ge (le_inf hs hW) (fun hle => hn (hle (show y ∈ V ⊓ W from ⟨hy,hw⟩)))
  have heq : V ⊓ W = V :=
    Submodule.eq_of_le_of_finrank_le inf_le_left
      (h.trans (Submodule.finrank_lt_finrank_of_lt hlt))
  exact heq ▸ (show V ⊓ W ≤ W from inf_le_right)

private theorem see (Y : ι → Fin d → K) (j : Fin d) :
    (fun i => Y i j) ∈ LinearMap.range (ev Y) := by
  refine ⟨(0,Pi.single j 1),?_⟩
  funext i
  simp [ev,Pi.single_apply,ite_mul]

theorem frame [Fintype ι] (A : Matrix (Fin (d+1)) ι ℤ) (X : ι → Fin (d+1) → K)
    (ho : ∀ i, A 0 i = 1)
    (hl : LinearIndependent K (A.map (Int.castRingHom K)).row)
    (ha : ∀ j, affine X (A.row j)) :
    ∃ x : ι → K, LinearMap.range (ev X) ≤ LinearMap.range (ev (point (coords A) x)) := by
  let S := Submodule.span K (Set.range (A.map (Int.castRingHom K)).row)
  have hs : S ≤ LinearMap.range (ev X) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨c,u,h⟩ := ha j
    exact ⟨(c,u),funext fun i => (h i).symm⟩
  have hd : Module.finrank K S = d+1 := by
    unfold S
    rw [finrank_span_eq_card hl,Fintype.card_fin]
  obtain ⟨x,hx⟩ := complete _ _ hs (by rw [hd]; exact dim_le X)
  refine ⟨x,hx _ ?_ (see (point (coords A) x) 0)⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  cases j using Fin.cases with
  | zero =>
    refine ⟨(1,0),?_⟩
    funext i
    simp [ev,Matrix.row,ho]
  | succ j => exact see (point (coords A) x) j.succ

theorem restrict {X Y : ι → Fin d → K}
    (h : LinearMap.range (ev X) ≤ LinearMap.range (ev Y)) (f : κ → ι) :
    LinearMap.range (ev (X ∘ f)) ≤ LinearMap.range (ev (Y ∘ f)) := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨z,hz⟩ := h (show ev X w ∈ LinearMap.range (ev X) from ⟨w,rfl⟩)
  exact ⟨z,funext fun i => congrFun hz (f i)⟩

theorem change [Fintype ι] (T : Tree n k ι) {X Y : ι → Fin d → K}
    (h : LinearMap.range (ev X) ≤ LinearMap.range (ev Y)) (ht : T.fits X) :
    T.fits Y := by
  induction T with
  | node A _ _ _ below ih =>
    rw [Tree.fits] at ht ⊢
    refine ⟨fun j => ?_,fun S => ih S (restrict h Subtype.val) (ht.2 S)⟩
    obtain ⟨c,u,hu⟩ := ht.1 j
    obtain ⟨⟨c',u'⟩,he⟩ := h (show ev X (c,u) ∈ LinearMap.range (ev X) from ⟨_,rfl⟩)
    exact ⟨c',u',fun i => (hu i).trans (congrFun he.symm i)⟩

theorem same.fits [Fintype ι] {x : ι → K} {y : ι → ℚ} (hs : same x y) (hK : faithful K)
    (P : ι → Fin d → ℤ) (hd : d ≤ 4) (hP : ∀ i j, (P i j).natAbs ≤ 2^894)
    (T : Tree 126 k ι) (hk : k ≤ 5) :
    T.fits (point P x) ↔ T.fits (point P y) := by
  induction T with
  | @node k t ι _ A ht ha _ below ih =>
    rw [Tree.fits, Tree.fits]
    refine and_congr (forall_congr' fun j => hs.affine_iff hK P hd hP _ ?_)
      (forall_congr' fun S => ih S (hs.pull Subtype.val) (P ∘ Subtype.val)
        (fun i => hP i.val) (by omega))
    intro i
    cases j using Fin.cases with
    | zero =>
      change (A 0 i).natAbs ≤ _
      rw [ha.one]
      decide +kernel
    | succ j =>
      have hb : cap 126 4 < 2^2685 := by decide +kernel
      exact (ha.small j i).trans ((box_mono le_rfl
        (cost_mono (by decide : 0 < 126) (show j.val ≤ 4 by omega))).trans hb.le)

assert_kernel_only frame
assert_kernel_only change
assert_kernel_only same.fits

end Zakharov.Last
