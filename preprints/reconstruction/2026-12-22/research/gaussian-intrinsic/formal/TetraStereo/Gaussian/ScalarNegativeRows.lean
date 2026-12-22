import TetraStereo.Gaussian.ShearDyadicRows
import TetraStereo.Gaussian.ScalarNegativeScore
import TetraStereo.Gaussian.ScalarColumnPair
import TetraStereo.Gaussian.ScalarRealEnvelope

/-!
# Graviterra — the primal row formula for the opposite curve

For an old relation of coefficients, evaluate the polynomial rows at X.
The annihilator of this image consists of the initial values of the
adjoint histories. The terminal projection of the relation pays for
the fractional correction. All terms in the resulting expression use
only ranks on the original space.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable Shear.OrbitTest
variable {S T : Hat.System} {G : Type} [AddCommGroup G]
  {b : Space S →+ Space T →+ G}
  {X : Space S →+ Space S} {Y : Space T →+ Space T}
  {J : Type} [Fintype J] {n : ℕ} {P : Set (Index n J → Space S)}

def asEnd (X : Space S →+ Space S) : AddMonoid.End (Space S) := X

def polynomial (X : Space S →+ Space S) (n : ℕ) : (Index n J → Space S) →+ (J → Space S) where
  toFun v j := ∑ i : Fin (n+1), (asEnd X ^ i.val) (v (i,j))
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp [Finset.sum_add_distrib]

theorem polynomial_named (hx : (ambient S).alg.has (ScalarTerms.graph X)) (n : ℕ) :
    (ambient S).alg.has (plot (polynomial (J := J) X n)) := by
  let C : Fin (n+1) → AddMonoid.End (Space S) := fun i => asEnd X ^ i.val
  let A (j : J) := {v : Index n J ⊕ J → Space S |
    v (.inr j) = ∑ i : Fin (n+1), C i (v (.inl (i,j)))}
  have h (j : J) : (ambient S).alg.has (A j) := by
    letI : Nonempty (Index n J) := ⟨(0,j)⟩
    let f : Index n J ⊕ Unit → Index n J ⊕ J := Sum.elim Sum.inl (fun _ => .inr j)
    have r := row_has (ranks S) (C := C) (fun i => graph_pow (X := asEnd X) hx i.val) (fun i => (i,j))
    convert (ambient S).alg.pull f r using 1
    ext v
    change _ ↔ (fun _ : Unit => v (.inr j)) = row C (fun i => (i,j)) (v ∘ Sum.inl)
    have e := row_apply C (fun i => (i,j)) (v ∘ Sum.inl)
    exact ⟨fun z => funext fun _ => z.trans e.symm,fun z => (congrFun z ()).trans e⟩
  convert (ambient S).alg.all A h using 1
  ext v
  exact funext_iff

theorem adjoint_power (h : Adjoint b X Y) (x : Space S) (y : Space T) (k : ℕ) :
    b ((asEnd X ^ k) x) y = b x (Y^[k] y) := by
  induction k generalizing y with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ',iterate_succ_apply]
    exact (h _ _).trans (ih (Y y))

theorem evaluated (h : Adjoint b X Y) (v : Index n J → Space S) (w : J → Space T) :
    (∑ i, b (v i) (column Y w n i)) = ∑ j, b (polynomial X n v j) (w j) := by
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j _
  change _ = b (∑ i : Fin (n+1), (asEnd X ^ i.val) (v (i,j))) (w j)
  rw [map_sum,AddMonoidHom.finset_sum_apply]
  exact Finset.sum_congr rfl fun _ _ => (adjoint_power h _ _ _).symm

theorem dual_row (h : Adjoint b X Y) :
    select first '' list Y (perp b P) = perp b (polynomial X n '' P) := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [← evaluated h,as_column hw]
    exact hw.1 _ hv
  intro w hw
  refine ⟨column Y w n,⟨?_,(res_zero _ _ _ _).mpr fun p =>
    iterate_succ_apply' Y p.1.val _⟩,rfl⟩
  intro v hv
  rw [evaluated h]
  exact hw _ ⟨v,hv,rfl⟩

theorem dual_terminal :
    select last '' fibre (perp b P) = perp b (select last '' P) := by
  have e (v : Index n J → Space S) (w : Index n J → Space T) (z : select prev w = 0) :
      (∑ i, b (v i) (w i)) = ∑ j, b (select last v j) (select last w j) := by
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (Fin.last n)]
    · rfl
    · intro i _ hi
      induction i using Fin.lastCases with
      | last => exact (hi rfl).elim
      | cast i =>
        have t : w (i.castSucc,j) = 0 := congrFun z (i,j)
        rw [t,_root_.map_zero]
    simp
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [← e v w hw.2]
    exact hw.1 _ hv
  intro w hw
  let y (p : Index n J) := if p.1 = Fin.last n then w p.2 else 0
  have z : select prev y = (0 : Fin n × J → Space T) :=
    funext fun p => if_neg (Fin.castSucc_ne_last _)
  have g : select last y = w := funext fun _ => if_pos rfl
  refine ⟨y,⟨?_,z⟩,g⟩
  intro v hv
  rw [e v y z,g]
  exact hw _ ⟨v,hv,rfl⟩

def revenue (X : Space S →+ Space S) (t : ℝ) (A : Set (Index (n+1) J → Space S)) :=
  rank A - (1-t) * rank (select last '' A) - ((n:ℝ)+1+t) * rank (polynomial X (n+1) '' A)

theorem identity (hb : Perfect b) (h : Adjoint b X Y)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (hy : (ambient T).alg.has (ScalarTerms.graph Y))
    {A : Set (Index (n+1) J → Space S)} (ha : Named A) (t : ℝ) :
    profit Y t (perp b A) = revenue X t A := by
  have j := hb.named ha
  have p := hb.balance ha
  have q := hb.balance (image_has (select_has (ambient S).alg last) ha)
  have r := hb.balance (image_has (polynomial_named (J := J) hx (n+1)) ha)
  have k : rank (perp b A) = rank (select prev '' perp b A) + rank (fibre (perp b A)) :=
    nullity (ranks T) (select_has (ambient T).alg prev) j
  rw [terminal_rank j,dual_terminal] at k
  rw [profit,rank_first hy j,dual_row h,revenue,charge,blend]
  simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_succ] at p
  rw [eq_sub_of_add_eq k.symm,eq_sub_of_add_eq' q,eq_sub_of_add_eq' r]
  linarith only [p]

#print axioms polynomial_named
#print axioms adjoint_power
#print axioms evaluated
#print axioms dual_row
#print axioms dual_terminal
#print axioms identity

end Graviterra.ScalarIteration.Negative
end
