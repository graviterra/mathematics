import TetraStereo.Combinatorics.PositiveCost

/-! # Every finite submatrix of positive-bit cross moments is doubly substochastic

The full-bit total is unchanged by all finite relabelings inside its
support. Pair a single bit with it and use superadditivity. Padding the
support permits unrelated charts, infinitely many available positions
and arbitrary finite selections of rows and columns.
-/
namespace Graviterra.GridMetric
open SignedOrbit SignedSelection RankForcing RankForcing.Table Replication
  CubePaths BorrowedBit
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

def positions (s : Finset ℕ) : ↥s ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩

lemma lift_positions (s : Finset ℕ) (p : Equiv.Perm (Cube s)) :
    lifted (positions s) p = lift s p := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  funext k
  by_cases e : k ∈ s
  · have a := lifted_at (positions s) p x ⟨k,e⟩
    exact a.trans (by change p (restrict s x) ⟨k,e⟩ = splice s (p (restrict s x)) x k
                      rw [splice,dif_pos e])
  have a := lifted_out (positions s) p x (k := k) (fun i eq =>
    e ((show i.val = k from eq) ▸ i.property))
  exact a.trans (by change x k = splice s (p (restrict s x)) x k;rw [splice,dif_neg e])

lemma constant_inside {s : Finset ℕ} {f : Perm} (hf : Within s f.val) :
    mixed h (positions s) f (fun _ => 1) =
    (standardFlat h (positions s)).read (fun _ => 1) := by
  obtain ⟨p,rfl⟩ := exists_lift hf
  have a := (family h (positions s)).constant calibrated_half p 1
  change onCube h (positions s) p ((standardFlat h (positions s)).read (fun _ => 1)) = _ at a
  have e : permutation p = p := Equiv.ext (permutation_apply p.bijective)
  rw [onCube,e,lift_positions] at a
  exact a

lemma entry_swap (f g : Perm) (i j : ℕ) :
    entry h f g i j = entry h g f j i := cross_symm _ _ _

lemma row_inside {s : Finset ℕ} {f g : Perm} (hf : Within s f.val)
    (hg : Within s g.val) {i : ℕ} (hi : i ∈ s) :
    ∑ j ∈ s, entry h f g i j ≤ 1 := by
  let a : ↥s := ⟨i,hi⟩
  let u := positions s
  let x := indicator {a}
  let y : ↥s → ℝ := fun _ => 1
  have sum1 : ∑ j, x j * y j = 1 := by simp [x,y,indicator]
  have z : 0 ≤ x := by intro j; simp [x,indicator];split <;> norm_num
  have t := mixed_lower h u u f g x y (fun j => z j) (fun _ => zero_le_one)
  have fixed : mixed h u g y = mixed h u f y :=
    (constant_inside h hg).trans (constant_inside h hf).symm
  rw [fixed,mixed,mixed,relabel_cross] at t
  have eq : cross (G) ((standardFlat h u).read x) ((standardFlat h u).read y) = 1 := by
    simpa only [Finset.toList_toFinset,sum1] using
      linear_dot h u (Finset.nodup_toList (Finset.univ : Finset ↥s)) x y
  rw [eq] at t
  rw [← Finset.sum_attach]
  simpa [x,y,indicator,u,a,positions,ite_mul] using t

theorem row_le (f g : Perm) (i : ℕ) (cols : Finset ℕ) :
    ∑ j ∈ cols, entry h f g i j ≤ 1 := by
  obtain ⟨s,hf⟩ := f.property
  obtain ⟨t,hg⟩ := g.property
  let b := insert i (cols ∪ (s ∪ t))
  have fs : s ⊆ b := fun x hx => by simp [b,hx]
  have gt : t ⊆ b := fun x hx => by simp [b,hx]
  have cb : cols ⊆ b := fun x hx => by simp [b,hx]
  exact (Finset.sum_le_sum_of_subset_of_nonneg cb (fun j _ _ => entry_nonneg h f g i j)).trans
    (row_inside h (hf.mono fs) (hg.mono gt) (Finset.mem_insert_self _ _))

theorem column_le (f g : Perm) (j : ℕ) (rows : Finset ℕ) :
    ∑ i ∈ rows, entry h f g i j ≤ 1 := by
  simp_rw [entry_swap h f g]
  exact row_le h g f j rows

theorem off_diagonal (f g : Perm) (i j : ℕ) (cols : Finset ℕ) (e : j ∉ cols) :
    2 * ∑ k ∈ cols, entry h f g i k ≤ sq (G) (wire h f i true) (wire h g j true) := by
  have a := row_le h f g i (insert j cols)
  rw [Finset.sum_insert e] at a
  rw [sq_expansion,wire_energy,wire_energy]
  change _ ≤ 1 + 1 - 2 * entry h f g i j
  linarith only [a]

#print axioms constant_inside
#print axioms row_le
#print axioms column_le
#print axioms off_diagonal
end
end Graviterra.GridMetric
