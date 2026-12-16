import TetraStereo.Combinatorics.ShortTransportGuard
import TetraStereo.Combinatorics.ShortTransportRemainder

/-!
# Choosing one target value with the same bounded zero tests

Choose a target root preserving all the disequalities. If this root
misses a required equality, take a paired pseudo-remainder of lower
degree and repeat. If every root violates a disequality, a product
using at most one factor per root occurrence gives a contradiction.
-/
namespace Zakharov.Transport
open Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] (R : Chain K L) {s D : ℕ} {x : K}

def Preserves (s D : ℕ) (x : K) (y : L) : Prop :=
  ∀ (A : K[X]) (B : L[X]), R.Paired s A B → A.natDegree ≤ D →
    B.natDegree ≤ D → (A.eval x = 0 ↔ B.eval y = 0)

def reserve (s D : ℕ) := s + D*(D+2) + 2*(D*D+1) + 1

private theorem avoid [IsAlgClosed L] {P : K[X]} {Q : L[X]}
    (hp : R.Paired s P Q) (hn : P ≠ 0) (hd : P.natDegree ≤ D)
    (root : P.eval x = 0) (ok : R.Sound (reserve s D)) :
    ∃ y : L, Q.eval y = 0 ∧ ∀ (A : K[X]) (B : L[X]), R.Paired s A B →
      A.natDegree ≤ D → B.natDegree ≤ D → A.eval x ≠ 0 → B.eval y ≠ 0 := by
  have lo : R.Sound s := ok.down (by unfold reserve; omega)
  have nq := (hp.nz lo).mp hn
  have deg := hp.degree lo
  have pos : 0 < P.natDegree := by
    by_contra! e
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero e)
    rw [eq,eval_C] at root
    exact hn (by rw [eq,root,map_zero])
  by_contra! bad
  obtain ⟨A,B,ha,da,na,div⟩ := guard R (x:=x) (D:=D) (s:=s) nq (deg ▸ hd) bad
  have ok' : R.Sound (s + D*(D+2) + 2*(D*D+1)) := ok.down (by unfold reserve; omega)
  obtain ⟨U,V,hu,du,ev,dv⟩ :=
    remainder R (hp.mono (Nat.le_add_right _ _)) ha hn pos root da ok'
  have nu : U ≠ 0 := by
    intro e
    exact na (ev.mp (by rw [e,eval_zero]))
  have nv := (hu.nz ok').mp nu
  have le := natDegree_le_of_dvd (dv.mpr div) nv
  rw [← deg,← hu.degree ok'] at le
  exact du.not_ge le

private theorem descend [IsAlgClosed L] (k : ℕ) {P : K[X]} {Q : L[X]}
    (hp : R.Paired s P Q) (hn : P ≠ 0) (hd : P.natDegree ≤ D) (hk : P.natDegree ≤ k)
    (root : P.eval x = 0) (ok : R.Sound (reserve s D + k * (2 * (D+1)))) :
    ∃ y : L, Preserves R s D x y := by
  induction k generalizing s P Q with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hk)
    rw [eq,eval_C] at root
    exact (hn (by rw [eq,root,map_zero])).elim
  | succ k ih =>
    rw [Nat.succ_mul] at ok
    have ok₀ : R.Sound (reserve s D) := ok.down (by omega)
    obtain ⟨y,hy,keep⟩ := avoid R hp hn hd root ok₀
    by_cases good : Preserves R s D x y
    · exact ⟨y,good⟩
    have fail : ∃ A : K[X], ∃ B : L[X], R.Paired s A B ∧ A.natDegree ≤ D ∧
        A.eval x = 0 ∧ B.eval y ≠ 0 := by
      by_contra! all
      apply good
      intro A B ha da db
      exact ⟨all A B ha da,fun h => by_contra fun nx => keep A B ha da db nx h⟩
    obtain ⟨A,B,ha,da,hx,ny⟩ := fail
    have pos : 0 < P.natDegree := by
      by_contra! e
      have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero e)
      rw [eq,eval_C] at root
      exact hn (by rw [eq,root,map_zero])
    have ok' : R.Sound (s + 2 * (D+1)) := ok.down (by unfold reserve; omega)
    obtain ⟨U,V,hu,du,ev,dv⟩ := remainder R hp ha hn pos root da ok'
    have nv : V ≠ 0 := by
      intro eq
      obtain ⟨W,rfl⟩ := dv.mp (eq.symm ▸ dvd_zero Q)
      exact ny (by rw [eval_mul,hy,zero_mul])
    have nu := (hu.nz ok').mpr nv
    obtain ⟨z,hz⟩ := ih hu nu (by omega) (by omega) (ev.mpr hx)
      (ok.down (by unfold reserve; omega))
    exact ⟨z,fun C E he => hz C E (he.mono (Nat.le_add_right _ _))⟩

private theorem free [Finite K] [Infinite L] (x : K) (ok : R.Sound (s+1))
    (none : ∀ (A : K[X]) (B : L[X]), R.Paired s A B →
      A.natDegree ≤ D → A ≠ 0 → A.eval x ≠ 0) :
    ∃ y : L, Preserves R s D x y := by
  let S := {z : K[X] × L[X] // R.Paired s z.1 z.2 ∧ z.1.natDegree ≤ D ∧ z.1 ≠ 0}
  let f : S → (Fin (D+1) → K) := fun z i => z.val.1.coeff i.val
  have inj : Function.Injective f := by
    intro a b he
    have eq : a.val.1 = b.val.1 := by
      ext i
      by_cases h : i ≤ D
      · exact congrFun he ⟨i,by omega⟩
      · rw [coeff_eq_zero_of_natDegree_lt (a.property.2.1.trans_lt (lt_of_not_ge h)),
            coeff_eq_zero_of_natDegree_lt (b.property.2.1.trans_lt (lt_of_not_ge h))]
    apply Subtype.ext
    refine Prod.ext eq ?_
    ext i
    exact sub_eq_zero.mp ((ok (R.sub (a.property.1 i) (b.property.1 i))).mp
      (by rw [eq,sub_self]))
  letI : Finite S := Finite.of_injective f inj
  letI : Fintype S := Fintype.ofFinite _
  obtain ⟨y,hy⟩ := Finset.exists_notMem
    (Finset.univ.biUnion fun z : S => z.val.2.roots.toFinset)
  refine ⟨y,fun A B ha da _ => ?_⟩
  have nz := ha.nz (ok.down (Nat.le_succ _))
  by_cases a : A = 0
  · have b := (not_iff_not.mp nz).mp a
    simp [a,b]
  have b := nz.mp a
  apply iff_of_false (none A B ha da a)
  intro h
  exact hy (Finset.mem_biUnion.mpr ⟨⟨(A,B),ha,da,a⟩, Finset.mem_univ _,
    Multiset.mem_toFinset.mpr ((mem_roots b).mpr h)⟩)

theorem select [Finite K] [Infinite L] [IsAlgClosed L] (x : K)
    (ok : R.Sound (reserve s D + D * (2 * (D+1)))) :
    ∃ y : L, Preserves R s D x y := by
  by_cases h : ∃ (A : K[X]) (B : L[X]), R.Paired s A B ∧
      A.natDegree ≤ D ∧ A ≠ 0 ∧ A.eval x = 0
  · obtain ⟨A,B,ha,da,na,e⟩ := h
    exact descend R D ha na da da e ok
  · push_neg at h
    exact free R x (ok.down (by unfold reserve; omega)) h

assert_kernel_only select
#print axioms Zakharov.Transport.select
assert_kernel_only descend
end Zakharov.Transport
