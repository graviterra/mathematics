import TetraStereo.Gaussian.MatrixSlotsResidual

/-!
# Graviterra — a relative companion criterion

Suppose an invariant relation on d+1 rows contains all arrays over Q.
If zero first d rows force the last row into Q, every solution whose
successive rows are related by the orbit generator starts in Q. This
is the exact conclusion needed for subquotients.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Residual
open Function Set ScalarMeets ScalarTable ScalarTerms

variable {V J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype J] {D : Old V} {C : E → V →+ V}
  {q : ℕ → E} {U : ℕ → V →+ V} {d : ℕ}

abbrev Rows (d : ℕ) (J : Type) := Fin (d+1) × J

def row (a : Fin (d+1)) (w : Rows d J → V) : J → V := fun j => w (a,j)

def before : Fin d × J → Rows d J := fun j => (j.1.castSucc,j.2)
def after : Fin d × J → Rows d J := fun j => (j.1.succ,j.2)

variable {P : Set (Rows d J → V)} {Q : Set (J → V)}

lemma vertical_last (T : Ranks H) (hp : H.alg.has P) (hq : H.alg.has Q)
    (last : ∀ w ∈ P, (∀ i : Fin d, row i.castSucc w = 0) → row (Fin.last d) w ∈ Q) :
    S.G.d (part (select before) P) ≤ S.G.d Q := by
  let W := part (select before) P
  let L := select (V := V) (fun j : J => (Fin.last d,j))
  have hw : H.alg.has W := part_has (select_has H.alg before) hp
  have hl : H.alg.has (plot L) := select_has H.alg _
  have first (w) (h : w ∈ W) (i : Fin d) : row i.castSucc w = 0 :=
    funext fun j => congrFun h.2 (i,j)
  have inj : part L W = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨H.zero hw,L.map_zero⟩)
    rintro w ⟨h,z⟩
    funext ⟨i,j⟩
    exact Fin.lastCases (motive := fun a => w (a,j) = 0)
      (congrFun z j) (fun a => congrFun (first w h a) j) i
  have eq := nullity T hl hw
  rw [inj,T.empty,add_zero] at eq
  exact eq.trans_le (mono T (image_has hl hw) hq
    (image_subset_iff.mpr fun w h => last w h.1 (first w h)))

#print axioms vertical_last

theorem companion (M : Setup H D C q U) (hp : H.alg.has P) (hq : H.alg.has Q)
    (keep : ∀ Z : V →+ V, H.alg.has (ScalarTerms.graph Z) → Preserves D Z →
      ∀ u ∈ P, Z ∘ u ∈ P)
    (base : ∀ w, (∀ i, row i w ∈ Q) → w ∈ P)
    (stable : ∀ x ∈ Q, U 0 ∘ x ∈ Q)
    (last : ∀ w ∈ P, (∀ i : Fin d, row i.castSucc w = 0) → row (Fin.last d) w ∈ Q)
    {w : Rows d J → V} (inside : w ∈ P)
    (step : ∀ i : Fin d, row i.succ w = U 0 ∘ row i.castSucc w) : row 0 w ∈ Q := by
  let K := part (residual before after (U 0)) P
  let L := select (V := V) (fun j : J => ((0 : Fin (d+1)),j))
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have hk : H.alg.has K := part_has
    (minus_has M.ranks (select_has H.alg after) (map_has hu before)) hp
  have hl : H.alg.has (plot L) := select_has H.alg _
  have le : S.G.d (L '' K) ≤ S.G.d Q := by
    have e := nullity M.ranks hl hk
    exact (le_add_of_nonneg_right (nonneg M.ranks (part_has hl hk))).trans
      (e.symm.trans_le ((vertical M hp keep before after).trans
        (vertical_last M.ranks hp hq last)))
  have cover : Q ⊆ L '' K := by
    intro v hv
    let X : AddMonoid.End V := U 0
    have a (n : ℕ) : (X^n : AddMonoid.End V) ∘ v ∈ Q := by
      induction n with
      | zero => rw [pow_zero]; exact hv
      | succ n ih => rw [pow_succ']; exact stable _ ih
    let y : Rows d J → V := fun j => (X ^ j.1.val) (v j.2)
    refine ⟨y,⟨base y (fun i => a i.val),(res_zero ..).mpr ?_⟩,?_⟩
    · rintro ⟨i,j⟩
      change (X^(i.val+1)) (v j) = X ((X^i.val) (v j))
      rw [pow_succ']
      rfl
    funext j
    change (X^0) (v j) = v j
    rw [pow_zero]
    rfl
  have eq : Q = L '' K := by
    by_contra ne
    exact (M.ranks.strict hq (image_has hl hk) cover ne).not_ge le
  rw [eq]
  exact ⟨w,⟨inside,(res_zero ..).mpr (fun j => congrFun (step j.1) j.2)⟩,rfl⟩

#print axioms companion

end Graviterra.MatrixSlots.Residual
