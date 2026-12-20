import TetraStereo.Combinatorics.FiniteRanks

/-!
A sequence of raw relations is a single relation on the countable
product. No equivalence by rank is used here. An input supported at one
index recovers its order test. For images and sums choose witnesses at
each index, then transpose to obtain the witness in the product.
-/
namespace Graviterra.RankForcing.ProductRaw
open RationalPoints
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {m n : ℕ}

def pack (A : ℕ → Rel W n) : Rel (ℕ → W) n where
  carrier := {x | ∀ k, (fun i => x i k) ∈ A k}
  zero_mem' := fun k => (A k).zero_mem
  add_mem' := by intro x y hx hy k; exact (A k).add_mem (hx k) (hy k)
  smul_mem' := fun c _ hx k => (A k).smul_mem c (hx k)

lemma mem_pack {A : ℕ → Rel W n} {x : Fin n → ℕ → W} :
    x ∈ pack A ↔ ∀ k, (fun i => x i k) ∈ A k := Iff.rfl

theorem le_iff {A B : ℕ → Rel W n} :
    pack A ≤ pack B ↔ ∀ k, A k ≤ B k := by
  constructor
  · intro h k x hx
    let y : Fin n → ℕ → W := fun i j => if j = k then x i else 0
    have hy : y ∈ pack A := by
      apply mem_pack.mpr
      intro j
      by_cases e : j = k
      · subst j; simpa [y] using hx
      simpa only [y,if_neg e] using (A j).zero_mem
    simpa [y] using mem_pack.mp (h hy) k
  intro h x hx
  exact mem_pack.mpr fun k => h k (mem_pack.mp hx k)

theorem pack_top : pack (fun _ => (⊤ : Rel W n)) = ⊤ := by
  exact top_unique fun _ _ => mem_pack.mpr fun _ => Submodule.mem_top

theorem pack_bot : pack (fun _ => (⊥ : Rel W n)) = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  funext i k
  have h := mem_pack.mp hx k
  rw [Submodule.mem_bot] at h
  exact congrFun h i

theorem pack_sup (A B : ℕ → Rel W n) :
    pack (fun k => A k ⊔ B k) = pack A ⊔ pack B := by
  apply le_antisymm
  · intro z hz
    choose x hx y hy he using fun k => Submodule.mem_sup.mp (mem_pack.mp hz k)
    exact Submodule.mem_sup.mpr ⟨fun i k => x k i, mem_pack.mpr hx,
      fun i k => y k i, mem_pack.mpr hy, funext fun i => funext fun k => congrFun (he k) i⟩
  exact sup_le (le_iff.mpr fun _ => le_sup_left) (le_iff.mpr fun _ => le_sup_right)

theorem pack_inf (A B : ℕ → Rel W n) :
    pack (fun k => A k ⊓ B k) = pack A ⊓ pack B := by
  apply le_antisymm
  · exact le_inf (le_iff.mpr fun _ => inf_le_left) (le_iff.mpr fun _ => inf_le_right)
  intro x hx
  exact mem_pack.mpr fun k => ⟨mem_pack.mp hx.1 k, mem_pack.mp hx.2 k⟩

lemma mat_at (t : Fin m → Fin n → ℚ) (x : Fin n → ℕ → W) (k : ℕ) :
    (fun i => mat (ℕ → W) t x i k) = mat W t (fun i => x i k) := by
  funext i
  simp [mat, Finset.sum_apply]

theorem pack_push (t : Fin m → Fin n → ℚ) (A : ℕ → Rel W n) :
    pack (fun k => (A k).map (mat W t)) = (pack A).map (mat (ℕ → W) t) := by
  apply le_antisymm
  · intro y hy
    choose x hx he using fun k => Submodule.mem_map.mp (mem_pack.mp hy k)
    refine Submodule.mem_map.mpr ⟨fun i k => x k i, mem_pack.mpr hx, ?_⟩
    funext i k
    exact congrFun ((mat_at t (fun j l => x l j) k).trans (he k)) i
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  exact mem_pack.mpr fun k => Submodule.mem_map.mpr
    ⟨_, mem_pack.mp hx k, (mat_at t x k).symm⟩

theorem pack_pull (t : Fin m → Fin n → ℚ) (B : ℕ → Rel W m) :
    pack (fun k => (B k).comap (mat W t)) = (pack B).comap (mat (ℕ → W) t) := by
  ext x
  simp only [mem_pack, Submodule.mem_comap, mat_at]

#print axioms le_iff
#print axioms pack_top
#print axioms pack_bot
#print axioms pack_sup
#print axioms pack_inf
#print axioms pack_push
#print axioms pack_pull

end
end Graviterra.RankForcing.ProductRaw
