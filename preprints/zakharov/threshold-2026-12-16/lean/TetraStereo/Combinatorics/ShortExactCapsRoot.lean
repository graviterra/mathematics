import TetraStereo.Combinatorics.ShortExactCapsTransfer

/-!
# Short terminal roots common to both fields

The presence of four independent global directions contradicts the
barrier in the source. A segment or a constant contradicts the cap on
a level in the auxiliary prime field. Thus the same terminal root on
the same labels must give either a plane or a three-dimensional chart.
-/

namespace Zakharov.Transport
open Short Last Finset EmptySimplexPacking
open scoped Classical

variable {m t p q : ℕ} {K F : Type} [Field K] [Field F]

theorem short_row_bound {A : Matrix (Fin (t+1)) (Fin m) ℤ}
    (ha : Rows 126 A) (ht : t ≤ 5) (j : Fin (t+1)) (i : Fin m) :
    (A j i).natAbs ≤ 2^2685 := by
  cases j using Fin.cases with
  | zero =>
    rw [ha.one]
    decide +kernel
  | succ j =>
    have hb : cap 126 4 < 2^2685 := by decide +kernel
    exact (ha.small j i).trans ((box_mono le_rfl
      (cost_mono (by decide : 0 < 126) (show j.val ≤ 4 by omega))).trans hb.le)

theorem transfer_root {d : ℕ} {X : Fin m → Fin d → K} {Y : Fin m → Fin d → F}
    (tr : RowsTransfer X Y) {A : Matrix (Fin (t+1)) (Fin m) ℤ}
    (hx : Root X A) (ht : t ≤ 5) : Root Y A :=
  ⟨hx.1,hx.2.1,fun j => tr _ id _ (short_row_bound hx.1 ht j) (hx.2.2 j)⟩

variable [Fact p.Prime] [Algebra (ZMod p) K] {X : Fin m → Fin 5 → K}

theorem root_prime_rows (hp : 2^1048576 < p)
    {A : Matrix (Fin (t+1)) (Fin m) ℤ} (h : Root X A) (ht : t ≤ 5) :
    PrimeRows X (A.map (Int.castRingHom (ZMod p))) := by
  have hi := ShortMinors.independent_mod (p:=p) A _ h.1.bound h.1.independent
    ((Short.product 126 t).trans_lt (small_cost_prime hp (ht.trans (by decide))))
  refine ⟨fun i => by simp [h.1.one],hi,fun j => ?_⟩
  obtain ⟨c,u,hu⟩ := h.2.2 j
  exact ⟨c,u,fun i => by simpa [Matrix.row] using hu i⟩

theorem root_rank_lt (hp : 2^1048576 < p) (hb : Barrier p X)
    {A : Matrix (Fin (t+1)) (Fin m) ℤ} (h : Root X A) (ht : t ≤ 5) : t < 4 := by
  by_contra! low
  have ha := root_prime_rows hp h ht
  let f := Fin.castLEEmb (show 4+1 ≤ t+1 by omega)
  refine hb.1 ⟨(A.map (Int.castRingHom (ZMod p))).submatrix f id,?_,
    ha.2.1.comp f f.injective,fun j => ha.2.2 (f j)⟩
  exact ha.1

theorem local_root (hp : 2^1048576 < p) (lo : 2 ≤ m) (hi : m ≤ 126)
    (hx : Readout p X) :
    ∃ t ≤ 5, ∃ A : Matrix (Fin (t+1)) (Fin m) ℤ, Root X A := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr lo
  obtain ⟨T,h⟩ := tree_of_readout hp (by simpa) hx
  cases T with
  | node A ht ha stop _ =>
    rw [Tree.fits] at h
    exact ⟨_,ht,A,ha,stop,h.1⟩

variable [Fact q.Prime] {Y : Fin m → Fin 5 → ZMod q}

theorem joint_root (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (lo : 42 < m) (large : 2 * L 4 < m) (hi : m ≤ 126)
    (hx : Readout p X) (hb : Barrier p X)
    (hy : Hollow q Y) (tr : RowsTransfer X Y) :
    ∃ t, (t = 2 ∨ t = 3) ∧ ∃ A : Matrix (Fin (t+1)) (Fin m) ℤ,
      Root X A ∧ Root Y A ∧ Profile m t := by
  obtain ⟨t,ht,A,h⟩ := local_root hp (by omega) hi hx
  have h' := transfer_root tr h ht
  have prof := profile_prime hq lo large hy h' (root_rank_lt hp hb h ht)
  exact ⟨t,(prof.window large lo).1,A,h,h',prof⟩

theorem joint_spatial (hq : 2^1048576 < q) (lo : 42 < m)
    (hy : Hollow q Y) {A : Matrix (Fin (3+1)) (Fin m) ℤ} (h : Root Y A) :
    ∃ b : Fin 3 → Row (Fin m), Full b ∧ Flats b ∧
      (∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i) ∧
      (Projects b ∨ Ten.Covered (fun i l => b l i)) := by
  obtain ⟨b,hb,ho,gen⟩ := saturation ⟨0,by omega⟩ h.1 h.2.1
  have hc := small_cost_prime hq (show 3 ≤ 6 by decide)
  have hg : Flats b := by
    intro r hr S v hv
    rw [← Last.through_four Fact.out hq _ (show 2+r ≤ 4 by omega)]
    exact flat_prime (t:=3) (d:=2) hy h.1 hc h.2.2 gen S v hv
  refine ⟨b,hb,hg,gen,Slice.Spatial.Grid.solid b hb ho ?_⟩
  have le := card_le_mul_card_image (f:=fun i l => b l i) univ 4 (fun z _ => by
    rw [← L_two]
    refine hg (r:=0) (by decide) _ (fun _ _ => 0) (fun j => ?_)
    exact ⟨1,z j,one_ne_zero,0,fun i hi => by
      simpa using congrFun (mem_filter.mp hi).2 j⟩)
  rw [card_univ,Fintype.card_fin] at le
  omega

assert_kernel_only short_row_bound
assert_kernel_only transfer_root
assert_kernel_only root_prime_rows
assert_kernel_only root_rank_lt
assert_kernel_only local_root
assert_kernel_only joint_root
assert_kernel_only joint_spatial
#print axioms Zakharov.Transport.joint_root
#print axioms Zakharov.Transport.joint_spatial
end Zakharov.Transport
