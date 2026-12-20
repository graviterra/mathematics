import TetraStereo.Combinatorics.SeedRoute
import TetraStereo.Combinatorics.SeedEmbedding

/-! A simultaneous motion of every source slot onto the intended
copy slot. Nonlinear permutations of the visible bits are allowed. -/
namespace Graviterra.Seed
open SignedOrbit SignedSelection AlphabetPlacement
noncomputable section

theorem bridge {e f : ℕ ↪ ℕ} {s t : Finset ℕ} {u : Cube s ≃ Cube t}
    {g h : Perm} (a : Sends u g)
    (b : Sends ((plant e s).symm.trans (u.trans (plant f t))) h)
    {l : Label} (hl : Supported s l) :
    rename h (embed e l) = embed f (rename g l) := by
  obtain ⟨p,hp⟩ := plant_exists e s
  obtain ⟨r,hr⟩ := plant_exists f t
  have c := hp.comp b
  have d := a.comp hr
  rw [show (plant e s).trans ((plant e s).symm.trans (u.trans (plant f t))) =
      u.trans (plant f t) by ext x; simp] at c
  rw [embed_eq hl hp,embed_eq (sendSupport a.input a.rest hl) hr,
    ← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← rename_mul,← rename_mul]
  exact c.unique d hl

variable (P : Placement) (m : ℕ)

theorem wire :
    ∃ g : Perm, ∀ a : Ix P m, ∀ l : Label, Supported (P.source a.1) l →
      rename g (embed (slot a.2.val) l) =
        embed (slot (lane P a)) (rename (P.send (col P a)) l) := by
  choose u hu using fun a : Ix P m => sendsOf (P.input (col P a)) (P.rest _)
  let E (a : Ix P m) : Cube (src P a) ≃ Cube (dst P a) :=
    (plant (slot a.2.val) (P.source a.1)).symm.trans
      ((u a).trans (plant (slot (lane P a)) (P.target (col P a))))
  obtain ⟨g,hg⟩ := simultaneousMoves (srcSeparate P) (dstSeparate P) E
  exact ⟨g,fun a _ hl => bridge (hu a) (hg a) hl⟩

#print axioms wire
#print axioms bridge
end
end Graviterra.Seed
