import TetraStereo.Combinatorics.ShortParityCubeFaces
import TetraStereo.Combinatorics.ShortParityCubePoints

/-! # The forty-two lifted labels satisfy the intrinsic lattice test

The odd sign sum fixes at least one face of the projected cube.
Each such face admits a transverse coordinate change putting it into
one of the two forms already checked. A second fixed sign leaves at
most two possibilities in the third sign. Only a single triangle remains.
-/
namespace Zakharov.ParityCube
open Edel

private instance shiftDec (t x y : ℤ) : Decidable (Shift t x y) := by
  unfold Shift
  infer_instance

private instance doubleDec (t x y : ℤ) : Decidable (Double t x y) := by
  unfold Double DoublePair
  infer_instance

def r (i : I) := 2 - u i - v i

private theorem signs : ∀ i : I,
    (-1 ≤ a i ∧ a i ≤ 1) ∧ (-1 ≤ b i ∧ b i ≤ 1) ∧ (-1 ≤ c i ∧ c i ≤ 1) ∧
    (a i + b i + c i - 1)%2 = 0 := by decide +kernel

private theorem faces : ∀ i : I,
    (a i = 1 → Shift (b i) (u i) (v i)) ∧ (a i = -1 → Shift (b i) (r i) (v i)) ∧
    (b i = 1 → Shift (c i) (u i) (v i)) ∧ (b i = -1 → Shift (c i) (u i) (r i)) ∧
    (c i ≠ 0 → Double (a i) (u i) (v i)) := by decide +kernel

private theorem identify : ∀ i j : Fin 14, a (i,0) = a (j,0) →
    b (i,0) = b (j,0) → c (i,0) = c (j,0) → i = j := by decide +kernel

private theorem fiber : ∀ j : Fin 14, ∀ k : Fin 3,
    (u (j,k) = u (j,0) ∨ u (j,k) = u (j,1)) ∧
    (v (j,k) = v (j,0) ∨ v (j,k) = v (j,2)) := by decide +kernel

private theorem recover : ∀ j : Fin 14, ∀ k l : Fin 3,
    u (j,k) = u (j,l) → v (j,k) = v (j,l) → k = l := by decide +kernel

variable {q : Comparison I}

private theorem last_sign {s t z : Row I} (fs : Fixed q s) (ft : Fixed q t)
    (hz : q.agrees z) (h : ∀ i, (-1 ≤ z i ∧ z i ≤ 1) ∧ (s i + t i + z i - 1)%2 = 0) :
    Fixed q z := by
  obtain ⟨k,_,_⟩ := q.mixed
  have same (i) : (s (q.left k) + t (q.left k) + z (q.left i) - 1)%2 = 0 := by
    rw [fs k i,ft k i]
    exact (h _).2
  by_cases h0 : z (q.left k) = 0
  · have zero (i) : z (q.left i) = 0 := by
      have := same k
      have := same i
      have := (h (q.left i)).1
      omega
    exact fun i j => (zero i).trans (zero j).symm
  apply two hz (-1) 1
  intro i
  have := same k
  have := same i
  have := (h (q.left k)).1
  have := (h (q.left i)).1
  omega

private theorem base_fixed (hu : q.agrees u) (hv : q.agrees v)
    (ha : q.agrees a) (hb : q.agrees b) (hc : q.agrees c) :
    Fixed q a ∧ Fixed q b ∧ Fixed q c := by
  have hr : q.agrees r := by
    apply (((q.constant 2).plus (hu.scale (-1))).plus (hv.scale (-1))).congr
    intro i
    simp [r,sub_eq_add_neg]
  have odd : 2 ∣ avg q (fun i => a i + b i + c i) - 1 :=
    residue _ _ (fun i => (signs _).2.2.2)
  simp only [avg_add] at odd
  rcases (show avg q a ≠ 0 ∨ avg q b ≠ 0 ∨ avg q c ≠ 0 by omega) with h|h|h
  · have e := extreme ha (fun _ => (signs _).1) h
    have fa : Fixed q a := by rcases e with e|e <;> exact fun i j => (e i).trans (e j).symm
    have fb : Fixed q b := by
      rcases e with e|e
      · exact shifted hb hr hv (fun i => (faces _).2.1 (e i))
      · exact shifted hb hu hv (fun i => (faces _).1 (e i))
    exact ⟨fa,fb,last_sign fa fb hc (fun i => (signs i).2.2)⟩
  · have e := extreme hb (fun _ => (signs _).2.1) h
    have fb : Fixed q b := by rcases e with e|e <;> exact fun i j => (e i).trans (e j).symm
    have fc : Fixed q c := by
      rcases e with e|e
      · exact shifted hc hu hr (fun i => (faces _).2.2.2.1 (e i))
      · exact shifted hc hu hv (fun i => (faces _).2.2.1 (e i))
    exact ⟨last_sign fb fc ha (fun i => ⟨(signs i).1,by have := (signs i).2.2.2; omega⟩),fb,fc⟩
  · have e := extreme hc (fun _ => (signs _).2.2.1) h
    have fc : Fixed q c := by rcases e with e|e <;> exact fun i j => (e i).trans (e j).symm
    have fa := doubled ha hu hv (fun i => (faces _).2.2.2.2
      (by rcases e with e|e <;> have := e i <;> omega))
    exact ⟨fa,last_sign fc fa hb (fun i => ⟨(signs i).2.1,by have := (signs i).2.2.2; omega⟩),fc⟩

theorem unit : UnitConfig X := by
  intro q hq
  have hu : q.agrees u := hq 0
  have hv : q.agrees v := hq 1
  obtain ⟨fa,fb,fc⟩ := base_fixed hu hv (hq 2) (hq 3) (hq 4)
  obtain ⟨i,j,hij⟩ := q.mixed
  have same (k) : (q.left k).1 = (q.left i).1 := identify _ _ (fa k i) (fb k i) (fc k i)
  have pair (k) : q.left k = ((q.left i).1,(q.left k).2) := Prod.ext (same k) rfl
  have fu := two hu (u ((q.left i).1,0)) (u ((q.left i).1,1)) (fun k => by
    rw [pair k]
    exact (fiber _ _).1)
  have fv := two hv (v ((q.left i).1,0)) (v ((q.left i).1,2)) (fun k => by
    rw [pair k]
    exact (fiber _ _).2)
  apply hij
  apply Prod.ext (same j).symm
  have eu := fu i j
  have ev := fv i j
  rw [pair j] at eu ev
  exact recover (q.left i).1 _ _ eu ev

theorem attained : ∃ Y : Configuration (Fin 42) 3, ∃ Z : Configuration (Fin 42) 2,
    UnitConfig (fun i => Fin.append (Z i) (Y i)) ∧ ∀ i, inside (Y i) := by
  let f : Fin 42 ↪ I := (Fintype.equivFinOfCardEq card).symm.toEmbedding
  refine ⟨fun i => pos (f i),fun i => ![u (f i),v (f i)],?_,?_⟩
  · have e (i) : Fin.append ![u (f i),v (f i)] (pos (f i)) = X (f i) := by
      funext j
      fin_cases j <;> rfl
    simp only [e]
    exact unit_reindex unit f
  intro i
  obtain ⟨ha,hb,hc,hp⟩ := signs (f i)
  change inside (pos (f i))
  unfold a b c at *
  constructor
  · intro j
    fin_cases j <;> simp <;> omega
  · exact ⟨(pos (f i) 0 + pos (f i) 1 + pos (f i) 2 - 1)/2,by omega⟩

assert_kernel_only unit
assert_kernel_only attained
#print axioms Zakharov.ParityCube.unit
#print axioms Zakharov.ParityCube.attained
end Zakharov.ParityCube
