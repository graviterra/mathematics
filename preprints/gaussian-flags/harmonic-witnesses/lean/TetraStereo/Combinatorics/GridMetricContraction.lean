import TetraStereo.Combinatorics.GridMetricDiagram
import TetraStereo.Combinatorics.GridMetricCentered
import TetraStereo.Combinatorics.GridMetricSwap

/-! Equality in contraction forces regrouping. Readings within one
block may be dependent. Only distinct blocks must be orthogonal. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection Replication
noncomputable section
section
variable {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R)
    (A B X Y : Flag R)

lemma plus_contracts (ab : cross G A B = 0) (xy : cross G X Y = 0)
    (ay : cross G A Y = 0) (bx : cross G B X = 0) :
    sq G (plus G A B) (plus G X Y) ≤ sq G A X + sq G B Y := by
  rw [sq_expansion,plus_energy,plus_energy,sq_expansion G A X,sq_expansion G B Y]
  linarith only [ab,xy,ay,bx,cross4 G A B X Y]

lemma scales_both (c : ℝ) (h : 0 ≤ c) :
    sq G (scale G c A) (scale G c B) = c^2 * sq G A B := by
  rw [sq_scales G A B h h]; ring

lemma plus_left : sq G (plus G A B) (scale G 2 A) = sq G A B := by
  rw [← twice_half,scales_both G _ _ _ (by norm_num)]
  norm_num
  exact half_left G A B

lemma plus_right : sq G (plus G A B) (scale G 2 B) = sq G A B := by
  rw [← twice_half,scales_both G _ _ _ (by norm_num)]
  norm_num
  exact half_right G A B

theorem sum_forced (u : sq G X (scale G 2 A) ≤ sq G A B)
    (v : sq G X (scale G 2 B) ≤ sq G A B) : X = plus G A B := by
  apply (sq_sep G _ _).mp
  have h := cat G (scale G 2 A) (scale G 2 B) X
  rw [scales_both G A B 2 (by norm_num)] at h
  have same : plus G A B = half G (scale G 2 A) (scale G 2 B) := by
    apply (sq_sep G _ _).mp
    have e := cat G (scale G 2 A) (scale G 2 B) (plus G A B)
    rw [scales_both G A B 2 (by norm_num),plus_left,plus_right] at e
    exact le_antisymm (by linarith only [e]) (cost_nonneg _ _ _)
  rw [same]
  exact le_antisymm (by linarith only [h,u,v]) (cost_nonneg _ _ _)
end

variable {S : Rules} {ι : Type} {A : Flag (termRank S)} {s t : Finset ℕ}
  {b : ι → Finset ℕ} {X Y : ι → Flag (termRank S)}
local notation "G" => realized S

lemma Based.enlarge (a : Based s A) (u : s ⊆ t) : Based t A := by
  intro p
  obtain ⟨x,e,h⟩ := a p
  exact ⟨x,e,fun i => Seed.hereMono u (h i)⟩

lemma iter_center (h : ∀ i, average (X i) = 0) (l : List ι) :
    average (iter X l) = 0 := by
  induction l with
  | nil => exact center_origin S
  | cons j l ih => rw [iter,average_add,h,ih,add_zero]

lemma iter_contracts (h : Output S) (u : ∀ i, Based (b i) (X i)) (v : ∀ i, Based (b i) (Y i))
    (x : ∀ i, average (X i) = 0) (y : ∀ i, average (Y i) = 0)
    {l : List ι} (d : l.Pairwise fun i j => Disjoint (b i) (b j))
    {r : ℝ} (e : ∀ i, sq (G) (X i) (Y i) ≤ r) :
    sq (G) (iter X l) (iter Y l) ≤ l.length*r := by
  classical
  induction l with
  | nil => simp [iter,sq_same]
  | cons j l ih =>
    obtain ⟨a,p⟩ := List.pairwise_cons.mp d
    let t := l.toFinset.biUnion b
    have dis : Disjoint (b j) t := by
      refine Finset.disjoint_left.mpr fun k hk ht => ?_
      obtain ⟨i,hi,z⟩ := Finset.mem_biUnion.mp ht
      exact Finset.disjoint_left.mp (a i (List.mem_toFinset.mp hi)) hk z
    have sub (i : ι) (hi : i ∈ l) : b i ⊆ t :=
      Finset.subset_biUnion_of_mem b (List.mem_toFinset.mpr hi)
    have z : Based t (iter X l) := basedIter _ (fun i hi => (u i).enlarge (sub i hi))
    have w : Based t (iter Y l) := basedIter _ (fun i hi => (v i).enlarge (sub i hi))
    rw [iter,iter,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (plus_contracts _ _ _ _ _
      (center_cross h dis (u j) z (x j) (iter_center x l))
      (center_cross h dis (v j) w (y j) (iter_center y l))
      (center_cross h dis (u j) w (x j) (iter_center y l))
      (center_cross h dis.symm z (v j) (iter_center x l) (y j))).trans
        (add_le_add (e j) (ih p))

theorem mean_contracts (h : Output S) (u : ∀ i, Based (b i) (X i)) (v : ∀ i, Based (b i) (Y i))
    (x : ∀ i, average (X i) = 0) (y : ∀ i, average (Y i) = 0)
    {l : List ι} (d : l.Pairwise fun i j => Disjoint (b i) (b j)) (hl : 0 < l.length)
    {r : ℝ} (e : ∀ i, sq (G) (X i) (Y i) ≤ r) :
    sq (G) (mean X l) (mean Y l) ≤ r := by
  rw [mean,mean,scales_both _ _ _ _ (by positivity),inv_pow,Real.sq_sqrt (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < (l.length:ℝ))).mpr
    (iter_contracts h u v x y d e)

#print axioms mean_contracts
#print axioms sum_forced
#print axioms iter_contracts
end
end Graviterra.GridMetric
