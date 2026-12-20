import TetraStereo.Combinatorics.FrameThreshold
import TetraStereo.Combinatorics.CubeAdaptPaths

/-! # The path axioms for the represented seed

The coordinate criterion works with different alphabets in each slot.
The specialization to bits reads the actual seed on any supporting cube.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection
noncomputable section

theorem coordinatePath {α ι : Type*} [Finite ι] {β : ι → Type*}
    (e : α ≃ (∀ i, β i)) (d : ι → ℝ) {P : ℝ → Setoid α}
    (r : ∀ t x y, (P t).r x y ↔ ∀ i, t ≤ d i → e x i = e y i) :
    CubeAdapt.Path P := by
  classical
  constructor
  · intro a b h x y f
    exact (r b x y).mpr fun i hi => (r a x y).mp f i (h.trans hi)
  · intro a x y
    let p : (∀ i, β i) ≃ (∀ i, β i) :=
      Equiv.piCongrRight (fun i => Equiv.swap (e x i) (e y i))
    let q := (e.trans p).trans e.symm
    apply Nat.card_congr
    refine Equiv.subtypeEquiv q ?_
    intro z
    rw [r,r]
    have eq : e (q z) = p (e z) := e.apply_symm_apply _
    rw [eq]
    constructor
    · intro h i hi
      change Equiv.swap (e x i) (e y i) (e z i) = e y i
      rw [h i hi,Equiv.swap_apply_left]
    intro h i hi
    exact (Equiv.swap (e x i) (e y i)).injective
      ((h i hi).trans (Equiv.swap_apply_left _ _).symm)
  · obtain ⟨a,ha⟩ := (Set.finite_range d).bddBelow
    exact ⟨a,fun x y h => e.injective (funext fun i =>
      (r _ x y).mp h i (ha (Set.mem_range_self i)))⟩
  · obtain ⟨a,ha⟩ := (Set.finite_range d).bddAbove
    obtain ⟨b,hb⟩ := exists_gt a
    exact ⟨b,fun x y => (r _ x y).mpr fun i hi =>
      (hb.not_ge (hi.trans (ha (Set.mem_range_self i)))).elim⟩
  intro t x y h
  let J := {i | e x i ≠ e y i}
  by_cases ne : J.Nonempty
  · obtain ⟨i,hi,hmax⟩ := J.exists_max_image d (Set.toFinite _) ne
    have lt : d i < t := lt_of_not_ge fun ht => hi ((r _ x y).mp h i ht)
    obtain ⟨u,hu,hu'⟩ := exists_between lt
    refine ⟨u,hu',(r _ x y).mpr ?_⟩
    intro j hj
    by_contra f
    exact hu.not_ge (hj.trans (hmax j f))
  obtain ⟨u,hu⟩ := exists_lt t
  exact ⟨u,hu,(r _ x y).mpr fun i _ => by_contra fun f => ne ⟨i,f⟩⟩

variable {s : Finset ℕ} {a : Code} {b : ℕ → Bool} {w : ℕ → ℝ}

def cubePath (s : Finset ℕ) (a : Code) (t : ℝ) : Setoid (Cube s) :=
  (framePath a t).comap (fun x => splice s x (fun _ => false))

theorem cubePath_frame (s : Finset ℕ) (e : Equiv.Perm (Cube s)) (b : ℕ → Bool)
    (hw : ∀ i, 0 ≤ w i) (t : ℝ) (x y : Cube s) :
    (cubePath s (frame s (lift s e) b w) t).r x y ↔
      ∀ i : s, t ≤ loss s b w i → e.symm x i = e.symm y i := by
  let z := fun _ : ℕ => false
  have q (x : Cube s) : splice s x z = (lift s e).val (splice s (e.symm x) z) := by
    change _ = splice s (e (restrict s (splice s (e.symm x) z))) (splice s (e.symm x) z)
    rw [restrict_splice,Equiv.apply_symm_apply]
    funext i
    by_cases hi : i ∈ s <;> simp [splice,hi]
  change (framePath _ t).r (splice s x z) (splice s y z) ↔ _
  rw [q x,q y,framePath_frame _ _ _ hw]
  constructor
  · intro h i hi
    simpa [splice,i.property] using h i hi
  intro h i hi
  by_cases hs : i ∈ s
  · simpa [splice,hs] using h ⟨i,hs⟩ hi
  simp [splice,hs]

theorem On.path (x : On s a) : CubeAdapt.Path (cubePath s a) := by
  obtain ⟨g,b,w,hg,hw,rfl⟩ := x.frameForm
  obtain ⟨e,rfl⟩ := exists_lift hg
  exact coordinatePath (β := fun _ : s => Bool) e.symm (fun i => loss s b w i)
    (cubePath_frame s e b hw)

#print axioms coordinatePath
#print axioms cubePath_frame
#print axioms On.path
end
end Graviterra.Seed
