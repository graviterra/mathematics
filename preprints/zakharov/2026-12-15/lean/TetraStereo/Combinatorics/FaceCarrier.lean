import TetraStereo.Combinatorics.GeoReducedRational

/-!
# The carrier of a rational point is its smallest face

A nonempty list represents an average with rational barycentric weights.
A face must contain every term of another representation of any of its
averages. Equal-length lists suffice for this condition by repetition.
-/
namespace Zakharov.Geometric
open Finset
open scoped Classical

abbrev Points (n d : ℕ) := Fin n → Fin d → ℚ

variable {n d : ℕ} {X : Points n d} {q : Fin d → ℚ} {i : Fin n}

def Carries (X : Points n d) (q : Fin d → ℚ) (i : Fin n) : Prop :=
  ∃ (m : ℕ) (u : Fin m → Fin n), (∀ j, ∑ t, (X (u t) j - q j) = 0) ∧ ∃ t, u t = i

def Hull (X : Points n d) (q : Fin d → ℚ) (S : Fin n → Prop) : Prop :=
  ∃ (m : ℕ) (u : Fin m → Fin n), 0 < m ∧ (∀ t, S (u t)) ∧
    ∀ j, ∑ t, (X (u t) j - q j) = 0

def Facial (X : Points n d) (S : Fin n → Prop) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → Fin n), (∀ j, ∑ t, X (u t) j = ∑ t, X (v t) j) →
    (∀ t, S (u t)) → ∀ t, S (v t)

def OnFace (X : Points n d) (q : Fin d → ℚ) (i : Fin n) : Prop :=
  Hull X q (fun _ => True) ∧ ∀ S : Fin n → Prop, Facial X S → Hull X q S → S i

theorem carries_of_list {ι : Type} [Fintype ι] (u : ι → Fin n)
    (bal : ∀ j, ∑ t, (X (u t) j - q j) = 0) (t : ι) : Carries X q (u t) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,fun a => u (e a),fun j => ?_,e.symm t,by simp⟩
  rw [e.sum_comp (fun a => X (u a) j - q j)]
  exact bal j

theorem Facial.finite {S : Fin n → Prop} (hs : Facial X S)
    {ι : Type} [Fintype ι] (u v : ι → Fin n)
    (eq : ∀ j, ∑ t, X (u t) j = ∑ t, X (v t) j)
    (mem : ∀ t, S (u t)) (t : ι) : S (v t) := by
  let e := (Fintype.equivFin ι).symm
  have eq' (j) : ∑ a, X (u (e a)) j = ∑ a, X (v (e a)) j := by
    rw [e.sum_comp (fun a => X (u a) j),e.sum_comp (fun a => X (v a) j),eq]
  simpa using hs _ (fun a => u (e a)) (fun a => v (e a)) eq' (fun a => mem (e a)) (e.symm t)

/-- Repeat each list by the length of the other and compare the resulting sums. -/
theorem Facial.contains {S : Fin n → Prop} (hs : Facial X S)
    (base : Hull X q S) (hc : Carries X q i) : S i := by
  obtain ⟨m,u,hm,mem,hu⟩ := base
  obtain ⟨k,v,hv,t,rfl⟩ := hc
  apply hs.finite (ι:=Fin m × Fin k) (fun a => u a.1) (fun a => v a.2)
    _ (fun a => mem a.1) (⟨0,hm⟩,t)
  intro j
  have left : ∑ a : Fin m × Fin k, (X (u a.1) j - q j) = 0 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [hu]
  have right : ∑ a : Fin m × Fin k, (X (v a.2) j - q j) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [hv]
  rw [sum_sub_distrib] at left right
  exact (sub_eq_zero.mp left).trans (sub_eq_zero.mp right).symm

/-- Replacing one selected occurrence in each balanced list preserves
the sum of the combined list. Every replacement label is a carrier. -/
theorem facial_carries (X : Points n d) (q : Fin d → ℚ) : Facial X (Carries X q) := by
  intro m u v eq mem t
  unfold Carries at mem
  choose len w bal occ using mem
  choose pick hp using occ
  let L (a : Σ k, Fin (len k)) := if a.2 = pick a.1 then v a.1 else w a.1 a.2
  have row (j : Fin d) (k : Fin m) :
      ∑ a : Fin (len k), (X (L ⟨k,a⟩) j - q j) = X (v k) j - X (u k) j := by
    have cell (a : Fin (len k)) : X (L ⟨k,a⟩) j - q j =
        (X (w k a) j - q j) + if a = pick k then X (v k) j - X (u k) j else 0 := by
      by_cases e : a = pick k
      · simp [L,e,hp]
      · simp [L,e]
    simp only [cell,sum_add_distrib,bal,zero_add]
    simp
  have total (j : Fin d) : ∑ a, (X (L a) j - q j) = 0 := by
    rw [Fintype.sum_sigma]
    simp only [row,sum_sub_distrib,eq,sub_self]
  have got := carries_of_list L total ⟨t,pick t⟩
  simpa only [L,if_true] using got

theorem onFace_iff : OnFace X q i ↔ Carries X q i := by
  constructor
  · rintro ⟨⟨m,u,hm,_,bal⟩,all⟩
    exact all _ (facial_carries X q)
      ⟨m,u,hm,fun t => ⟨m,u,bal,t,rfl⟩,bal⟩
  · intro hc
    refine ⟨?_,fun _ hs base => hs.contains base hc⟩
    obtain ⟨m,u,bal,t,_⟩ := hc
    exact ⟨m,u,Nat.zero_lt_of_lt t.isLt,fun _ => trivial,bal⟩

assert_kernel_only facial_carries
assert_kernel_only onFace_iff
end Zakharov.Geometric
