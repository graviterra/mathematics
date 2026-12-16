import TetraStereo.Combinatorics.UniversalOrbitRingSharpLocal

/-! # Exact shortest carbon bond and a strict gap for unlinked bonds -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip
noncomputable section

/-- Squared length in Å² of a double bond in this particular motif. -/
def minimumSq : ℝ := 178712712 / 100000000

variable {n : ℕ} {a b c d : Address n} {x y : V}

theorem probe_sq (k : Fin n) (i : Fin 3) :
    dist (point (probe k i).a) (point (probe k i).b)^2 = minimumSq := by
  have e : ∀ t : Fin 3, squareLen (grid (site t).b - grid (site t).a) = 178712712 := by
    decide +kernel
  have m := metric k (site i).a k (site i).b
  rw [same_grid,e] at m
  change dist (positions (coord k) (site i).a) (positions (coord k) (site i).b)^2 = _
  norm_num [minimumSq] at m ⊢
  linarith only [m]

theorem double_sq (e : bond a b = 2) : dist (point a) (point b)^2 = minimumSq := by
  obtain ⟨u,p,_⟩ := double_iff.mp e
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact probe_sq _ _
  rw [dist_comm]
  exact probe_sq _ _

theorem carbon_sq (ha : a.2.val < 24) (hb : b.2.val < 24) (ab : bond a b ≠ 0) :
    minimumSq ≤ dist (point a) (point b)^2 ∧
      (dist (point a) (point b)^2 = minimumSq → bond a b = 2) := by
  by_cases e : bond a b = 2
  · exact ⟨(double_sq e).ge,fun _ => e⟩
  obtain ⟨u,v,ne⟩ := endpoints ab
  have t := (clearance u v ne).1
  have lt : minimumSq < dist (point a) (point b)^2 := by
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity) t 2)
    simp [limits,e,ha,hb]
    split <;> norm_num [minimumSq]
  exact ⟨lt.le,fun eq => (lt.ne' eq).elim⟩

private theorem away (ha : Present a) (hb : Present b) (ne : a ≠ b) (h : bond a b = 0) :
    2 + weight a + weight b ≤ dist (point a) (point b)^2 := by
  apply le_trans _ (nonbonded ha hb ne h)
  unfold weight
  split_ifs <;> norm_num

private theorem remote_atom (ab : bond a b ≠ 0) (hc : Present c) (ac : a ≠ c) (bc : b ≠ c)
    (p : bond a c = 0) (q : bond b c = 0)
    (hx : x ∈ segment ℝ (point a) (point b)) :
    2 + weight c ≤ dist x (point c)^2 := by
  obtain ⟨ha,hb,_⟩ := endpoints ab
  have u := (bonded_length ab).2
  have v := (bonded_length (a := b) (b := a) (by rw [comm]; exact ab)).2
  rw [dist_comm] at v
  apply segment_bound hx
  · linarith only [away ha hc ac p,u]
  linarith only [away hb hc bc q,v]

theorem remote_bonds (ab : bond a b ≠ 0) (cd : bond c d ≠ 0)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (p : bond a c = 0) (q : bond b c = 0) (r : bond a d = 0) (s : bond b d = 0)
    (hx : x ∈ segment ℝ (point a) (point b)) (hy : y ∈ segment ℝ (point c) (point d)) :
    2 ≤ dist x y^2 := by
  obtain ⟨hc,hd,_⟩ := endpoints cd
  have u := (bonded_length cd).2
  have v := (bonded_length (a := d) (b := c) (by rw [comm]; exact cd)).2
  rw [dist_comm] at v
  rw [dist_comm]
  apply segment_bound hy
  · rw [dist_comm (point c) x]
    linarith only [remote_atom ab hc ac bc p q hx,u]
  rw [dist_comm (point d) x]
  linarith only [remote_atom ab hd ad bd r s hx,v]

assert_kernel_only probe_sq
assert_kernel_only double_sq
assert_kernel_only carbon_sq
assert_kernel_only remote_bonds
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
