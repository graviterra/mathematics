import TetraStereo.Combinatorics.WideCompletions

/-!
# Population bounds over affine subsets of the image

A projection with k independent coordinates removes k ambient dimensions
on a fiber. More generally, retain r parameters describing the projection
on any subset, even with a common denominator.
-/
namespace Zakharov.Family
open Filter Finset EmptySimplexPacking
open scoped Classical
variable {k e n r : ℕ}

theorem Base.flat {f : Family (k+e) n} (B : Base f k)
    (S : Finset (Fin n)) (v : Fin r → Row (Fin n))
    (h : ∀ l, Generated (fun i a => v a i) (fun i => i ∈ S) (B.b l)) :
    Recurs (e+r) S.card := by
  intro M
  choose m c hm A ha using h
  have big : ∀ᶠ j in (u : Filter ℕ), M ≤ j :=
    (eventually_ge_atTop M).filter_mono (Ultrafilter.of_le _)
  have nz := eventually_all.mpr fun l => f.eventually_ne (hm l)
  obtain ⟨j,hM,hnz,Y,hy⟩ :=
    (big.and (nz.and (f.complements B.b B.mem B.free))).exists
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  letI : NeZero (f.p j) := ⟨(f.prime j).ne_zero⟩
  let g : Fin S.card ≃ ↥S := S.equivFin.symm
  let i (a : Fin S.card) := (g a).val
  let X (a : Fin S.card) : Fin (e+r) → ZMod (f.p j) :=
    Fin.append (fun t => Y t (i a)) (fun t => (v t (i a) : ZMod (f.p j)))
  refine ⟨f.p j,hM.trans (f.grows j),f.prime j,X,?_⟩
  intro a hz s t
  apply g.injective
  apply Subtype.ext
  apply f.hollow j (fun q => i (a q)) _ s t
  have hY (l : Fin e) : ∑ q, Y l (i (a q)) = 0 := by
    simpa [X,sum_apply] using congrFun hz (Fin.castAdd r l)
  have hV (l : Fin r) : ∑ q, (v l (i (a q)) : ZMod (f.p j)) = 0 := by
    simpa [X,sum_apply] using congrFun hz (Fin.natAdd e l)
  have hB (l : Fin k) : ∑ q, (B.b l (i (a q)) : ZMod (f.p j)) = 0 := by
    refine (mul_eq_zero.mp (show (m l : ZMod (f.p j)) *
      (∑ q, (B.b l (i (a q)) : ZMod (f.p j))) = 0 from ?_)).resolve_left (hnz l)
    have eq (q : Fin (f.p j)) :
        (m l : ZMod (f.p j)) * B.b l (i (a q)) = (c l : ZMod (f.p j)) +
          ∑ u, (A l u : ZMod (f.p j)) * (v u (i (a q)) : ZMod (f.p j)) := by
      simpa only [Int.cast_mul,Int.cast_add,Int.cast_sum,i] using
        congrArg (Int.cast (R := ZMod (f.p j))) (ha l _ (g (a q)).property)
    simp only [mul_sum,eq,sum_add_distrib]
    rw [sum_comm]
    simp [← mul_sum,hV,nsmul_eq_mul]
  funext l
  obtain ⟨d,c',w,hw⟩ := hy (fun i => f.X j i l)
    ⟨0,fun t => if t = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,hw,sum_add_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun q u => w u * (B.b u (i (a q)) : ZMod (f.p j)))]
  simp [← mul_sum,hB,hY,nsmul_eq_mul]

theorem Base.fiber {f : Family (k+e) n} (B : Base f k)
    (S : Finset (Fin n)) (z : Fin k → ℤ) (h : ∀ i ∈ S, ∀ l, B.b l i = z l) :
    Recurs e S.card := by
  refine B.flat (r := 0) S (fun l => Fin.elim0 l) ?_
  intro l
  exact ⟨1,z l,one_ne_zero,0,fun i hi => by simp [h i hi]⟩

theorem iterated_step (e k : ℕ) : L e * 2^k ≤ L (k+e) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ 2,Nat.succ_add]
    exact (Nat.mul_le_mul_left 2 ih).trans (dimension_step _)

theorem Base.site_bound {f : Family (k+e) n} (B : Base f k)
    (st : Stabilizes e) (hn : L (k+e) < n) :
    2^k < (univ.image (fun i l => B.b l i)).card := by
  have h := card_le_mul_card_image (f := fun i l => B.b l i) univ (L e) fun z _ =>
    recurs_le st (B.fiber _ z fun i hi => congrFun (mem_filter.mp hi).2)
  rw [card_univ,Fintype.card_fin] at h
  by_contra! hle
  exact hn.not_ge (h.trans ((Nat.mul_le_mul_left _ hle).trans (iterated_step e k)))

assert_kernel_only Base.flat
assert_kernel_only Base.fiber
assert_kernel_only iterated_step
assert_kernel_only Base.site_bound
end Zakharov.Family
