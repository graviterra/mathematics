import TetraStereo.Combinatorics.ShortExactPlaneSize

/-!
# Starting a local terminal test with prescribed rows

The initial rows remain actual rows of the terminal test. This is
stronger than an independent test at the same labels, because it
keeps the level parameter of the original projection.
-/
namespace Zakharov.Transport
open Last Short
variable {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    {X : Fin n → Fin 5 → K}

theorem grow (hp : 2^1048576 < p) (lo : 2 ≤ n) (hi : n ≤ 126) (h : Readout p X)
    {k : ℕ} (hk : k ≤ 5) {A : Matrix (Fin (k+1)) (Fin n) ℤ}
    (ha : Rows 126 A) (hf : ∀ i, affine X (A.row i)) :
    ∃ t ≤ 5, ∃ M : Matrix (Fin (t+1)) (Fin n) ℤ, Root X M ∧
      (∀ i, ∃ j, M.row j = A.row i) := by
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr lo
  by_contra! bad
  have extend (d : ℕ) (hd : d+k ≤ 6) :
      ∃ M : Matrix (Fin (d+k+1)) (Fin n) ℤ, Rows 126 M ∧ (∀ i, affine X (M.row i)) ∧
        (∀ i, ∃ j, M.row j = A.row i) := by
    induction d with
    | zero => rw [Nat.zero_add]; exact ⟨A,ha,hf,fun i => ⟨i,rfl⟩⟩
    | succ d ih =>
      obtain ⟨M,hm,af,sub⟩ := ih (by clear hp; omega)
      have no : ¬terminal M := by
        intro ht
        obtain ⟨i,ne⟩ := bad _ (by clear hp; omega) M ⟨hm,ht,af⟩
        obtain ⟨j,hj⟩ := sub i
        exact ne j hj
      obtain ⟨r,b,f,out⟩ := h.step (by simpa using hi) M hm no
      obtain ⟨D,ind,one,sm,ff,prev,_⟩ := ShortExtend.append_last M (cap 126) (affine X) r
        hm.independent out hm.one hm.small af b f
      rw [Nat.succ_add]
      refine ⟨D,⟨ind,one,sm⟩,ff,fun i => ?_⟩
      obtain ⟨j,hj⟩ := sub i
      exact ⟨j.castSucc,(prev j).trans hj⟩
  obtain ⟨D,hd,af,_⟩ := extend (6-k) (by clear hp; omega)
  have lim := small_cost_prime hp (show 6-k+k ≤ 6 by clear hp; omega)
  have hi' := ShortMinors.independent_mod (p:=p) D _ hd.bound hd.independent
    ((product 126 _).trans_lt lim)
  have pr : PrimeRows X (D.map (Int.castRingHom (ZMod p))) := by
    refine ⟨fun i => by simp [hd.one],hi',fun j => ?_⟩
    obtain ⟨c,u,e⟩ := af j
    exact ⟨c,u,fun i => by simpa [Matrix.row] using e i⟩
  have le := ShortExtend.row_count D X (by simpa [Matrix.map_map] using pr.independent) af
  clear hp
  omega

theorem pin (hp : 2^1048576 < p) (lo : 2 ≤ n) (hi : n ≤ 126) (h : Readout p X)
    (r : Row (Fin n)) (af : affine X r) (sm : ∀ i, (r i).natAbs ≤ 2)
    (a b : Fin n) (ha : r a = 0) (hb : r b = 2) :
    ∃ t ≤ 5, ∃ M : Matrix (Fin (t+1)) (Fin n) ℤ, Root X M ∧
      (fun i => (r i : ℚ)) ∈ integralRows M := by
  let A : Matrix (Fin (1+1)) (Fin n) ℤ := Matrix.of ![fun _ => 1,r]
  have rows : Rows 126 A := by
    refine ⟨Fintype.linearIndependent_iff.mpr (fun v hv j => ?_),fun _ => rfl,?_⟩
    · have z : v 0 = 0 := by simpa [Fin.sum_univ_two,A,Matrix.row,ha] using congrFun hv a
      have y : v 1 = 0 := by simpa [Fin.sum_univ_two,A,Matrix.row,hb,z] using congrFun hv b
      fin_cases j <;> assumption
    · intro i j
      fin_cases i
      exact (sm j).trans (by decide +kernel)
  obtain ⟨t,ht,M,hm,keep⟩ := grow hp lo hi h (by decide) rows (fun i => by
    fin_cases i
    · exact affine_one X
    · exact af)
  obtain ⟨j,hj⟩ := keep 1
  refine ⟨t,ht,M,hm,Submodule.subset_span ⟨j,?_⟩⟩
  funext i
  exact congrArg (Int.cast (R:=ℚ)) (congrFun hj i)

assert_kernel_only grow
assert_kernel_only pin
end Zakharov.Transport
