import TetraStereo.Combinatorics.GridCubePad

/-! Simultaneous localization of a uniform path, with no assumption
of a common coordinate system for different paths. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection Replication
  CubeAdapt
noncomputable section
variable {S : Rules} {h : Output S} {b : Finset ℕ} {A : Flag (termRank S)}
local notation "G" => realized S

inductive Located (h : Output S) (b : Finset ℕ) : Flag (termRank S) → Prop
  | zero : Located h b (origin (G))
  | basic {l : Label} : Supported b l → Located h b (primitiveFlag h l)
  | scaled {A c} : Located h b A → 0 ≤ c → Located h b (scale (G) c A)
  | add {A B} : Located h b A → Located h b B → Located h b (plus (G) A B)

theorem Located.generated (x : Located h b A) : Generated h A := by
  induction x with
  | zero => exact .zero
  | basic _ => exact .basic _
  | scaled _ p y => exact .scaled y p
  | add _ _ y z => exact .add y z

theorem Located.based (x : Located h b A) : Based b A := by
  induction x with
  | zero =>
    intro t
    change Block b (if t ≤ 0 then ⊤ else ⊥ : (Term.universal S).seqTable.family 1)
    split
    · exact blockFull
    · exact blockZero
  | basic w => exact basedPrimitive h w
  | scaled _ _ y => exact y.scale _
  | add _ _ y z => exact y.plus z

theorem Located.form (x : Located h b A) (P : Placement) (k : Fin P.count)
    (sub : b ⊆ P.source k) (a : ∀ l, Supported b l → P.block l = k) :
    Form h P k A := by
  induction x with
  | zero => exact .zero
  | basic u => exact .basic (a _ u) (supported_mono sub u)
  | scaled _ p y => exact .scaled y p
  | add _ _ y z => exact .add y z

theorem Located.rename (x : Located h b A) {g : SignedOrbit.Perm}
    (m : Within b g.val) : Located h b (relabel h g A) := by
  let σ : Term.rankPermutations S := ⟨SignedOrbit.rename g,h.action _⟩
  induction x with
  | zero =>
    rw [show relabel h g (origin (G)) = origin (G) from (rigid σ).zero]
    exact .zero
  | basic u =>
    unfold relabel
    rw [primitiveAct]
    exact .basic (rename_supported m u)
  | @scaled V c _ p y =>
    rw [show relabel h g (scale (G) c V) = scale (G) c (relabel h g V) from (rigid σ).scale _ p _]
    exact .scaled y p
  | add _ _ y z =>
    unfold relabel
    rw [act_add]
    exact .add y z

variable {ι : Type} [Fintype ι] (h : Output S) (u : ι ↪ ℕ)

lemma linear_local (l : List ι) (x : ι → ℝ) :
    Located h (Finset.univ.map u) (linear h u l x) := by
  induction l with
  | nil => exact .zero
  | cons i t ih =>
    have a (s : Bool) : Located h (Finset.univ.map u) (wire h 1 (u i) s) := by
      unfold wire
      rw [rename_one,Equiv.Perm.one_apply]
      exact .basic (mark_supported (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩) _ _)
    rw [linear_cons]
    refine .add ?_ ih
    rcases le_total 0 (x i) with p|p
    · rw [component_pos h _ p]; exact .scaled (a _) p
    rw [component_nonpos h _ p]; exact .scaled (a _) (neg_nonneg.mpr p)

lemma lift_scope (p : Equiv.Perm (BorrowedBit.Bits ι)) :
    Within (Finset.univ.map u) (lifted u p).val := by
  have a (f : Equiv.Perm (BorrowedBit.Bits ι)) :
      LocalMap (Finset.univ.map u) (lifted u f).val := by
    constructor
    · intro x k hn
      exact lifted_out u f x (fun i e => hn (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,e⟩))
    intro x y eq k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    have e : x ∘ u = y ∘ u :=
      funext fun j => eq _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    rw [lifted_at,lifted_at,e]
  exact ⟨a p,a p.symm⟩

variable {α : Type} [Finite α] {n : ℕ} (v : Fin n ↪ ℕ) (ref : α ≃ Word n)
    {P : ℝ → Setoid α}

def pathValue (p : Path P) := (family h v).value calibrated_half ref p

theorem path_located (p : Path P) :
    Located h (Finset.univ.map v) (pathValue h v ref p) := by
  obtain ⟨e,he,_⟩ := p.coordinates ((Nat.card_congr ref).trans (cardWord n))
  unfold pathValue
  rw [(family h v).eval calibrated_half ref p he]
  exact (linear_local h v Finset.univ.toList (times P)).rename
    (lift_scope v (permutation (e.symm.trans ref)))

#print axioms Located.generated
#print axioms Located.based
#print axioms Located.form
#print axioms Located.rename
#print axioms path_located
end
end Graviterra.GridMetric
