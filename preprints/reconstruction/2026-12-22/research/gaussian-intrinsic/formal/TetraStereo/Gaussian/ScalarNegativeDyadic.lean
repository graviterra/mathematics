import TetraStereo.Gaussian.ScalarNegativeGrid
import TetraStereo.Gaussian.HatArithmeticFree

/-!
# Graviterra — a perfect pairing for every free dyadic sequence

Choose coordinates independently at each finite stage. The ordinary
dot product is separating even over the finite dyadic quotient ring.
Every arithmetic integral
scalar is self-adjoint. No compatibility of the bases is needed.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative.Grid

open Set Function Hat Hat.Arithmetic
variable {V : Type} [AddCommGroup V] {N : ℕ}

def coordinates {I : Type} [Fintype I] (e : V ≃+ (I → RingAt N)) :
    V →+ V →+ RingAt N where
  toFun x := {
    toFun y := ∑ i, e x i * e y i
    map_zero' := by simp
    map_add' := by intros; simp [mul_add,Finset.sum_add_distrib] }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]

theorem coord_separates {I : Type} [Fintype I] (e : V ≃+ (I → RingAt N)) :
    Separates (coordinates e) := by
  classical
  intro x hx
  apply e.injective
  rw [map_zero]
  funext i
  have h := hx (e.symm (Pi.single i 1))
  change ∑ j, e x j * e (e.symm (Pi.single i 1)) j = 0 at h
  rw [e.apply_symm_apply,Finset.sum_eq_single i] at h
  · simpa only [Pi.single_eq_same,mul_one] using h
  · intro j _ h
    rw [Pi.single_eq_of_ne h,mul_zero]
  simp

theorem free_pair (h : Free N V) :
    ∃ b : V →+ V →+ RingAt N, Separates b ∧ ∀ x y, b x y = b y x := by
  obtain ⟨I,_,⟨e⟩⟩ := h
  refine ⟨coordinates e,coord_separates e,fun x y => ?_⟩
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {S : Hat.System} {d : ℕ → ℕ} (f : ∀ n, Free (d n) (S.V n))

abbrev DyadicTarget (S : Hat.System) (d : ℕ → ℕ) := Target S S (fun n => RingAt (d n))

def stages : Biform S S (fun n => RingAt (d n)) := fun n => (free_pair (f n)).choose

def dyadic : Space S →+ Space S →+ DyadicTarget S d := lift (stages f)

theorem dyadic_perfect : Perfect (dyadic f) :=
  perfect (stages f) (fun n => cyclic (free_pair (f n)).choose_spec.1)

theorem dyadic_scalar (a : ℕ → ℤ) : Adjoint (dyadic f) (scalarSeq S a) (scalarSeq S a) := by
  intro u v
  apply lifted_adjoint (stages f) (fun n => (a n : AddMonoid.End (S.V n)))
    (fun n => (a n : AddMonoid.End (S.V n))) _ u v
  intro n x y
  rw [AddMonoid.End.intCast_apply,AddMonoid.End.intCast_apply,map_zsmul,map_zsmul]
  rfl

theorem flip_small {G : ℕ → Type} [∀ n, AddCommGroup (G n)]
    {m : Matrix S S G} (h : m ∈ small S S G) : flip m ∈ small S S G := by
  obtain ⟨a,c,ha,hc,rfl⟩ := h
  exact ⟨flip c,flip a,hc,ha,add_comm _ _⟩

theorem transpose_zero {I : Type} [Fintype I] (x y : I → Space S)
    (h : (∑ i, dyadic f (x i) (y i)) = 0) : (∑ i, dyadic f (y i) (x i)) = 0 := by
  obtain ⟨u,rfl⟩ := vector_onto S I x
  obtain ⟨w,rfl⟩ := vector_onto S I y
  unfold dyadic at h ⊢
  rw [table_apply] at h ⊢
  have swap : table (stages f) w u = flip (table (stages f) u w) := by
    funext n z t
    exact Finset.sum_congr rfl fun _ _ => (free_pair (f n)).choose_spec.2 _ _
  rw [swap]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (flip_small ((QuotientAddGroup.eq_zero_iff _).mp h))

theorem dyadic_polar {I : Type} [Fintype I] (P : Set (I → Space S)) :
    perp (dyadic f).flip P = perp (dyadic f) P :=
  Subset.antisymm (fun x h y hy => transpose_zero f x y (h y hy))
    (fun x h y hy => transpose_zero f y x (h y hy))

theorem dyadic_reverse : Perfect (dyadic f).flip := by
  constructor
  · intro I _ P hp
    rw [dyadic_polar]
    exact (dyadic_perfect f).named hp
  intro I _ P hp
  rw [dyadic_polar]
  exact (dyadic_perfect f).balance hp

#print axioms transpose_zero
#print axioms dyadic_polar
#print axioms dyadic_reverse
#print axioms coord_separates
#print axioms free_pair
#print axioms dyadic_perfect
#print axioms dyadic_scalar

end Graviterra.ScalarIteration.Negative.Grid
end
