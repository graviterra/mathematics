import TetraStereo.Combinatorics.WideFibers

/-!
# Compression retaining all selected row values

Take labels on a flat and compress the remaining directions, retaining
every chosen parameter as a literal coordinate in the new family.
For nine labels over a line this transports a sum congruence unchanged.
-/
namespace Zakharov.Family
open Filter Finset EmptySimplexPacking
open scoped Classical
variable {k e n r m : ℕ}

private theorem restrict_with_coordinates {m' : ℕ} {f : Family (k+e) n} (B : Base f k)
    (S : Finset (Fin n)) (g : Fin m' ≃ ↥S) (v : Fin r → Row (Fin n))
    (h : ∀ l, Generated (fun i a => v a i) (fun i => i ∈ S) (B.b l)) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ ∃ X : Fin m' → Fin (e+r) → ZMod p,
      Hollow p X ∧ ∀ a l, X a (Fin.natAdd e l) = v l (g a).val := by
  intro M
  choose m c hm A ha using h
  have big : ∀ᶠ j in (u : Filter ℕ), M ≤ j :=
    (eventually_ge_atTop M).filter_mono (Ultrafilter.of_le _)
  have nz := eventually_all.mpr fun l => f.eventually_ne (hm l)
  obtain ⟨j,hM,hnz,Y,hy⟩ :=
    (big.and (nz.and (f.complements B.b B.mem B.free))).exists
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  letI : NeZero (f.p j) := ⟨(f.prime j).ne_zero⟩
  let i (a : Fin m') := (g a).val
  let X (a : Fin m') : Fin (e+r) → ZMod (f.p j) :=
    Fin.append (fun t => Y t (i a)) (fun t => (v t (i a) : ZMod (f.p j)))
  refine ⟨f.p j,hM.trans (f.grows j),f.prime j,X,?_,by intro a l; simp [X,i]⟩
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

theorem Base.compress_parameters {f : Family (k+e) n} (B : Base f k)
    (S : Finset (Fin n)) (g : Fin m ≃ ↥S) (v : Fin r → Row (Fin n))
    (h : ∀ l, Generated (fun i a => v a i) (fun i => i ∈ S) (B.b l)) :
    ∃ G : Family (e+r) m, ∀ l, G.Global (fun i => v l (g i).val) := by
  choose p hp pr X hx eq using restrict_with_coordinates B S g v h
  let G : Family (e+r) m := ⟨p,pr,hp,X,hx⟩
  refine ⟨G,fun l => (G.affine _ _).mpr ?_⟩
  refine Eventually.of_forall fun j => ⟨0,fun t => if t = Fin.natAdd e l then 1 else 0,?_⟩
  intro i _
  simp [G,eq]

theorem Base.line_nine {f : Family 5 n} (B : Base f 3)
    (S : Finset (Fin n)) (v : Row (Fin n))
    (h : ∀ l, Generated (fun i (_ : Fin 1) => v i) (fun i => i ∈ S) (B.b l))
    (size : S.card = 9)
    (third : ∀ g : Family 3 9, ∀ r, g.Global r → (3:ℤ) ∣ ∑ i, r i) :
    (3:ℤ) ∣ ∑ i ∈ S, v i := by
  let g : Fin 9 ≃ ↥S := (finCongr size.symm).trans S.equivFin.symm
  obtain ⟨G,hG⟩ := B.compress_parameters (e:=2) (r:=1) S g (fun _ => v) h
  have he : ∑ i : Fin 9, v (g i).val = ∑ i ∈ S, v i := by
    calc
      _ = ∑ i : ↥S, v i.val := Fintype.sum_equiv g _ _ (fun i => rfl)
      _ = _ := Finset.sum_attach S v
  rw [← he]
  exact third G _ (hG 0)

assert_kernel_only Base.compress_parameters
assert_kernel_only Base.line_nine
end Zakharov.Family
