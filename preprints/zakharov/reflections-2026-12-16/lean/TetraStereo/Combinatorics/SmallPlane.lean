import TetraStereo.Combinatorics.ShortHeight
import TetraStereo.Combinatorics.FiveGrid

/-!
# Large four-dimensional lists force three directions in each terminal root

Only the inclusion of the terminal matrix's saturation in the recurring
row space is used. The two spaces need not have the same rank.
-/

namespace Zakharov.Last
open Family Finset Filter Specialize
open scoped Classical

variable {n d t k m : ℕ}

/-- A fixed lattice configuration gives a recurring family carrying all
its integral rows that are affine over the rationals. -/
theorem family_of_integral {X : Configuration (Fin n) d} (hX : UnitConfig X) :
    ∃ f : Family d n, ∀ r, Short.affine (fun i j => (X i j : ℚ)) r → f.Global r := by
  let H := 1 + ∑ i, ∑ j, (X i j).natAbs
  have pos : 1 ≤ H := Nat.le_add_right _ _
  have small (i j) : (X i j).natAbs ≤ H := by
    refine le_trans ?_ (Nat.le_add_left _ 1)
    exact (single_le_sum (f := fun j => (X i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, (X i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
  let M := (d+1).factorial * H^d
  choose p hp pr using fun j => Nat.exists_infinite_primes (max j (M+1))
  have big (j) : M < p j := (le_max_right _ _).trans (hp j)
  let f : Family d n := ⟨p,pr,fun j => (le_max_left _ _).trans (hp j),
    fun j => reduce (p j) X,fun j => by
      letI : Fact (p j).Prime := ⟨pr j⟩
      exact Short.good_prime hX pos small (big j)⟩
  refine ⟨f,fun r hr => (f.affine _ _).mpr (Eventually.of_forall fun j => ?_)⟩
  letI : Fact (p j).Prime := ⟨pr j⟩
  obtain ⟨c,a,e⟩ := Short.affine_reduce X pos small (big j) r hr
  exact ⟨c,a,fun i _ => e i⟩

private theorem in_layers (f : Family d n) {A : Matrix (Fin (t+1)) (Fin n) ℤ}
    (ha : Short.Rows m A) (r : Row (Fin n))
    (hr : (fun i => (r i : ℚ)) ∈ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row)) :
    Span (layers (fun j : Fin t => A.row j.succ)) (fun _ => True) r := by
  have large (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => hj.trans_le (f.grows j)
  apply (span_iff _ _ _ u f.p f.prime large).mpr
  refine (large (Short.cost m t)).mono fun j hj => ?_
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  have hv := ShortMinors.saturated_mod A (Short.bounds m t) ha.bound ha.independent
    ((Short.product m t).trans_lt hj) r hr
  obtain ⟨a,he⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod (f.p j))).mp hv
  refine ⟨fun i => i.elim (a 0) (fun l => a l.succ),fun i _ => ?_⟩
  simpa [Fintype.sum_option, Fin.sum_univ_succ, layers, extra, Matrix.row, ha.one] using
    congrFun he.symm i

/-- Saturate first, then quotient out constants by fixing the value at o.
The resulting coordinates have hollow image in the standard lattice. -/
theorem saturated_projection (o : Fin n)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A) (ht : Short.terminal A) :
    let S := Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row)
    ∃ k ≤ t, ∃ b : Fin k → Row (Fin n), Full b ∧ HollowImage b ∧
      (∀ l, (fun i => (b l i : ℚ)) ∈ S) ∧
      ∀ r : Row (Fin n), (fun i => (r i : ℚ)) ∈ S →
        ∃ c : ℤ, ∃ a : Fin k → ℤ, ∀ i, r i = c + ∑ l, a l * b l i := by
  -- The synthetic simplex supplies a prime sequence only for the rank inequality.
  let X : Configuration (Fin n) n := fun i j => if i = j then 1 else 0
  have hx : UnitConfig X := by
    intro w hw
    obtain ⟨i,j,ne⟩ := w.mixed
    rcases (hw (w.left i)).integral.binary (fun l => by simp [X,or_comm]; exact em _) with h|h
    · simpa [X] using h i
    · simpa [X,ne.symm] using h j
  obtain ⟨f,_⟩ := family_of_integral hx
  let S := Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row)
  let V : Submodule ℤ (Row (Fin n)) :=
    { carrier := {r | (fun i => (r i : ℚ)) ∈ S ∧ r o = 0}
      zero_mem' := ⟨by simp only [Pi.zero_apply,Int.cast_zero]; exact S.zero_mem,rfl⟩
      add_mem' := by
        rintro r s ⟨hr,er⟩ ⟨hs,es⟩
        exact ⟨by simpa [Pi.add_def] using S.add_mem hr hs,by simp [er,es]⟩
      smul_mem' := by
        rintro c r ⟨hr,er⟩
        exact ⟨by simpa [Pi.smul_def] using S.smul_mem (c : ℚ) hr,by simp [er]⟩ }
  let k := Module.finrank ℤ V
  let B : Module.Basis (Fin k) ℤ V := Module.finBasis ℤ V
  let b (l : Fin k) := (B l).val
  have h0 (l) : b l o = 0 := (B l).property.2
  have mem (l) : (fun i => (b l i : ℚ)) ∈ S := (B l).property.1
  have ev (a : Fin k → ℤ) (i : Fin n) :
      (∑ l, a l • B l : V).val i = ∑ l, a l * b l i := by
    rw [Submodule.coe_sum,sum_apply]
    simp [b]
  have fre : f.Free b := by
    apply f.free_of_integral
    intro c a he
    have hc : c = 0 := by simpa [h0] using he o
    refine ⟨hc,?_⟩
    apply Fintype.linearIndependent_iff.mp B.linearIndependent a
    apply Subtype.ext
    funext i
    rw [ev]
    simpa [hc] using he i
  have one : (fun _ : Fin n => (1 : ℚ)) ∈ S := by
    apply Submodule.subset_span
    exact ⟨0,by funext i; simp [Matrix.row,ha.one]⟩
  have gen (r : Row (Fin n)) (hr : (fun i => (r i : ℚ)) ∈ S) :
      ∃ c : ℤ, ∃ a : Fin k → ℤ, ∀ i, r i = c + ∑ l, a l * b l i := by
    have hv : (fun i => r i - r o) ∈ V := by
      refine ⟨?_,sub_self _⟩
      simpa [Pi.sub_def,Pi.smul_def] using S.sub_mem hr (S.smul_mem (r o : ℚ) one)
    let v : V := ⟨_,hv⟩
    refine ⟨r o,fun l => B.repr v l,fun i => ?_⟩
    rw [←ev,B.sum_repr]
    change r i = r o + (r i - r o)
    ring
  refine ⟨k,fre.of_span_bound (fun j : Fin t => A.row j.succ)
    (fun l => in_layers f ha _ (mem l)),b,fre.full,?_,mem,gen⟩
  intro θ pos tot z hz
  apply ht
  refine ⟨θ,pos,tot,fun r hr => ?_⟩
  obtain ⟨c,a,he⟩ := gen r hr
  refine ⟨c + ∑ l, a l * z l,?_⟩
  conv_lhs => enter [2,i]; rw [he i]
  simp only [Int.cast_add,Int.cast_sum,Int.cast_mul,mul_add,sum_add_distrib,
    ← sum_mul,tot,one_mul,mul_sum]
  rw [sum_comm]
  apply congrArg ((c:ℝ) + ·)
  apply sum_congr rfl
  intro l _
  simp_rw [mul_left_comm (θ _) (a l:ℝ)]
  rw [← mul_sum,hz]

theorem terminal_projection (f : Family d n) (o : Fin n)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A) (ht : Short.terminal A)
    (hf : ∀ r : Row (Fin n), (fun i => (r i : ℚ)) ∈ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row) → f.Global r) :
    ∃ k ≤ t, ∃ b : Fin k → Row (Fin n), (∀ i, f.Global (b i)) ∧ f.Free b ∧ HollowImage b := by
  obtain ⟨k,hk,b,full,ho,mem,_⟩ := saturated_projection o ha ht
  exact ⟨k,hk,b,fun l => hf _ (mem l),f.free_of_integral b full,ho⟩

private theorem plane_of_line (f : Family (d+1) n) (st : Stabilizes d) (many : 2 * L d < n)
    (b : Fin 1 → Row (Fin n)) (hg : ∀ l, f.Global (b l)) (fre : f.Free b)
    (ho : HollowImage b) :
    ∃ y : Fin 2 → Row (Fin n), (∀ i, f.Global (y i)) ∧ f.Free y ∧ HollowImage y := by
  have hn' : 1 < n := by have := L_positive d; omega
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn')
  let r := b 0
  obtain ⟨a,_,ha⟩ := univ.exists_min_image r univ_nonempty
  obtain ⟨c,_,hc⟩ := univ.exists_max_image r univ_nonempty
  have ne : r a ≠ r c := by
    intro e
    have h := fre.full (-(r a)) (fun _ => 1) (fun i => by
      simp only [Fin.sum_univ_one,one_mul]
      exact neg_add_eq_zero.mpr (le_antisymm (ha i (mem_univ _))
        ((hc i (mem_univ _)).trans_eq e.symm)))
    exact one_ne_zero (h.2 0)
  have diff : ¬ ∀ j, r j = r a ∨ r j = r c := fun h =>
    many.not_ge (f.two_levels st (hg 0) ne h)
  push Not at diff
  obtain ⟨t,hta,htc⟩ := diff
  have hat := lt_of_le_of_ne (ha t (mem_univ _)) hta.symm
  have htc' := lt_of_le_of_ne (hc t (mem_univ _)) htc
  obtain ⟨s,hs,i,hi⟩ := f.third_level r _ _ _ hat htc'
  refine ⟨![r,s],?_,f.plane_free hat hi,?_⟩
  · intro j
    fin_cases j
    · exact hg 0
    · exact hs
  · intro θ pos tot z hz
    refine ho θ pos tot (fun _ => z 0) ?_
    intro j
    fin_cases j
    exact hz 0

/-- For a family beyond the doubling bound, a terminal projection of
rank at most two extends to an independent hollow plane projection. -/
theorem plane_of_small (f : Family (d+1) n) (st : Stabilizes d) (many : 2 * L d < n)
    (hk : k ≤ 2) (b : Fin k → Row (Fin n)) (hg : ∀ l, f.Global (b l)) (fre : f.Free b)
    (ho : HollowImage b) :
    ∃ y : Fin 2 → Row (Fin n), (∀ i, f.Global (y i)) ∧ f.Free y ∧ HollowImage y := by
  interval_cases k
  · obtain ⟨y,hy,fy⟩ := f.plane st many
    exact ⟨y,hy,fy,fun θ pos tot _ _ => ho θ pos tot 0 (fun j => Fin.elim0 j)⟩
  · exact plane_of_line f st many b hg fre ho
  · exact ⟨b,hg,fre,ho⟩

theorem root_projection {X : Configuration (Fin n) d} (hX : UnitConfig X) (o : Fin n)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A) (ht : Short.terminal A)
    (hf : ∀ i, Short.affine (fun a j => (X a j : ℚ)) (A.row i)) :
    ∃ f : Family d n, ∃ k ≤ t, ∃ b : Fin k → Row (Fin n),
      (∀ i, f.Global (b i)) ∧ f.Free b ∧ HollowImage b := by
  obtain ⟨f,hf'⟩ := family_of_integral hX
  refine ⟨f,terminal_projection f o ha ht (fun r hr => hf' r ?_)⟩
  exact ShortTarget.affine_span (A.map (Int.castRingHom ℚ)) _ hf _ hr

/-- The terminal test can be arbitrary, provided it is realized on X.
There is no maximality assumption on the selected set of rows. -/
theorem small_root {n t : ℕ} (hn : 20 ≤ n) {X : Configuration (Fin n) 4}
    (hX : UnitConfig X) {A : Matrix (Fin (t+1)) (Fin n) ℤ}
    (ha : Short.Rows 126 A) (ht : Short.terminal A)
    (hf : ∀ i, Short.affine (fun a j => (X a j : ℚ)) (A.row i)) : 3 ≤ t := by
  by_contra! h
  obtain ⟨f,k,hk,b,hg,fre,ho⟩ := root_projection hX ⟨0,by omega⟩ ha ht hf
  obtain ⟨y,hy,fy,oy⟩ := plane_of_small f stable_three
    (by rw [three_exact]; omega) (by omega) b hg fre ho
  have := plane_cap4 three_exact.le f y hy fy oy
  omega

assert_kernel_only family_of_integral
assert_kernel_only saturated_projection
assert_kernel_only terminal_projection
assert_kernel_only plane_of_small
assert_kernel_only root_projection
assert_kernel_only small_root
#print axioms Zakharov.Last.small_root
end Zakharov.Last
