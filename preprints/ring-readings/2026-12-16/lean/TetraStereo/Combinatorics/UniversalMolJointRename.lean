import TetraStereo.Combinatorics.UniversalMolJointPose

/-!
# Comparing poses after a permitted change of labels

One move applies to all sites simultaneously. The same proper motion
must then match every site. This equivalence can be restricted to any
set of valid poses, even when some moves leave the valid set.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open HexagonStrip HexagonCage

structure Scheme (n : ℕ) where
  moves : List (Fin n → Fin n)
  identity : id ∈ moves
  comp : ∀ {g h}, g ∈ moves → h ∈ moves → g ∘ h ∈ moves
  inverse : ∀ {g}, g ∈ moves → ∃ h ∈ moves, g ∘ h = id ∧ h ∘ g = id

def trivial (n : ℕ) : Scheme n where
  moves := [id]
  identity := by simp
  comp := by simp
  inverse := by simp

variable {n : ℕ}

def Related (G : Scheme n) (p q : Fin n → V) : Prop :=
  ∃ g ∈ G.moves, Proper p (q ∘ g)

theorem of_proper (G : Scheme n) {p q : Fin n → V} (h : Proper p q) :
    Related G p q :=
  ⟨id,G.identity,h⟩

theorem proper_comp {p q : Fin n → V} (h : Proper p q) (g : Fin n → Fin n) :
    Proper (p ∘ g) (q ∘ g) := by
  obtain ⟨R,b,d,e⟩ := h
  exact ⟨R,b,d,fun i => e (g i)⟩

theorem Related.refl (G : Scheme n) (p : Fin n → V) : Related G p p :=
  of_proper G ((values_iff p p).mp rfl)

variable {G : Scheme n} {p q r : Fin n → V}

theorem Related.symm (h : Related G p q) : Related G q p := by
  obtain ⟨g,gm,pr⟩ := h
  obtain ⟨k,km,gk,_⟩ := G.inverse gm
  have eq := proper_comp pr k
  rw [Function.comp_assoc,gk,Function.comp_id] at eq
  exact ⟨k,km,(values_iff _ _).mp ((values_iff _ _).mpr eq).symm⟩

theorem Related.trans (h : Related G p q) (k : Related G q r) : Related G p r := by
  obtain ⟨g,gm,hp⟩ := h
  obtain ⟨f,fm,hq⟩ := k
  exact ⟨f ∘ g,G.comp fm gm,(values_iff _ _).mp
    (((values_iff _ _).mpr hp).trans ((values_iff _ _).mpr (proper_comp hq g)))⟩

theorem related_trivial : Related (trivial n) p q ↔ Proper p q := by
  simp [Related,trivial]

theorem Scheme.bijective (G : Scheme n) {g : Fin n → Fin n} (hg : g ∈ G.moves) :
    Function.Bijective g := by
  obtain ⟨k,_,gk,kg⟩ := G.inverse hg
  have l : Function.LeftInverse k g := fun i => congrFun kg i
  have r : Function.RightInverse k g := fun i => congrFun gk i
  exact ⟨l.injective,r.surjective⟩

assert_kernel_only of_proper
assert_kernel_only proper_comp
assert_kernel_only Related.refl
assert_kernel_only Related.symm
assert_kernel_only Related.trans
assert_kernel_only related_trivial
assert_kernel_only Scheme.bijective

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
