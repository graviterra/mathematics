import TetraStereo.Combinatorics.FrameBridgeAction

/-! # Exact finite support on the world of bits

Every finite-cube path has a unique extension with zero-time spectators.
Consequently the support test below describes exactly the admissible
world paths, independently of any code or chosen loss coordinates.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection
noncomputable section

abbrev PathSpace := ℝ → Setoid World

def crop (s : Finset ℕ) (P : PathSpace) : ℝ → Setoid (Cube s) :=
  fun r => (P r).comap (fun x => splice s x (fun _ => false))

structure LocalPath (s : Finset ℕ) (P : PathSpace) : Prop where
  valid : CubeAdapt.Path (crop s P)
  exact_support : ∀ r x y, (P r).r x y ↔
    (crop s P r).r (restrict s x) (restrict s y) ∧ (r ≤ 0 → ∀ i ∉ s, x i = y i)

variable {s : Finset ℕ} {a : Code} {P Q : PathSpace}

theorem On.localPath (h : On s a) : LocalPath s (framePath a) := by
  refine ⟨h.path,?_⟩
  obtain ⟨g,b,w,hg,hw,rfl⟩ := h.frameForm
  obtain ⟨e,rfl⟩ := exists_lift hg
  intro r x y
  obtain ⟨x,rfl⟩ := (lift s e).val.surjective x
  obtain ⟨y,rfl⟩ := (lift s e).val.surjective y
  rw [framePath_frame _ _ _ hw]
  change _ ↔ (cubePath _ _ r).r _ _ ∧ _
  have eq (z : World) : e.symm (restrict s ((lift s e).val z)) = restrict s z := by
    change e.symm (restrict s (splice s (e (restrict s z)) z)) = _
    rw [restrict_splice,Equiv.symm_apply_apply]
  rw [cubePath_frame _ _ _ hw,eq,eq]
  have out := (lift_within e).1.outside
  constructor
  · intro t
    refine ⟨fun i hi => t i hi, fun hr i hi => ?_⟩
    rw [out _ _ hi,out _ _ hi]
    exact t i (by simpa [loss,hi] using hr)
  rintro ⟨v,u⟩ i hi
  by_cases hy : i ∈ s
  · exact v ⟨i,hy⟩ hi
  have hr := u (by simpa [loss,hy] using hi) i hy
  rwa [out _ _ hy,out _ _ hy] at hr

theorem LocalPath.unique (h : LocalPath s P) (q : LocalPath s Q) (e : crop s P = crop s Q) :
    P = Q := by
  funext r
  apply Setoid.ext
  intro x y
  rw [h.exact_support,q.exact_support,e]

theorem localPath_iff : LocalPath s P ↔ ∃ a, On s a ∧ framePath a = P := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := (path_iff_seed _).mp h.valid
    exact ⟨a,ha,ha.localPath.unique h e⟩
  rintro ⟨a,ha,rfl⟩
  exact ha.localPath

theorem LocalPath.enlarge {u : Finset ℕ} (h : LocalPath s P) (e : s ⊆ u) : LocalPath u P := by
  obtain ⟨a,ha,rfl⟩ := localPath_iff.mp h
  exact (ha.mono e).localPath

theorem LocalPath.move (h : LocalPath s P) {g : Perm} (hg : Within s g.val) :
    LocalPath s (fun r => transport g (P r)) := by
  obtain ⟨a,ha,rfl⟩ := localPath_iff.mp h
  exact localPath_iff.mpr ⟨_,On.relabel hg ha,funext (framePath_move g ha)⟩

#print axioms On.localPath
#print axioms LocalPath.unique
#print axioms localPath_iff
#print axioms LocalPath.enlarge
#print axioms LocalPath.move
end
end Graviterra.Seed
