import TetraStereo.Combinatorics.GeoSliceShape
import TetraStereo.Combinatorics.GeoSliceMove

/-!
# Checking normalized half-integral middle sections

The input is a proposed integral affine change, its inverse linear part,
and one target. Targets 0 and 1 are projected strips and triangles.
Other targets index the twelve lists after subtracting two.
-/
namespace Zakharov.Slice
open Finset Ten

def target (r : ℕ) (p : Point) : Prop :=
  if r = 0 then 0 ≤ p 0 ∧ p 0 ≤ 1
  else if r = 1 then 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0+p 1 ≤ 2
  else p ∈ (models[r-2]?).getD []

instance (r : ℕ) (p : Point) : Decidable (target r p) := by
  unfold target
  split
  · infer_instance
  · split <;> infer_instance

def validate (t e k l : ℤ) (r : ℕ) (M : Move) : Bool :=
  M.ok && decide (∀ a : Fin 11, ∀ b : Fin 9, ∀ c : Fin 3,
    let x : ℤ := a.val - 3
    let y : ℤ := b.val - 3
    let z : ℤ := c.val
    region t e k l x y z → target r (M.apply ![x,y,z]))

theorem box {t e k l x y z : ℤ} (pars : params t e k l) (here : region t e k l x y z) :
    -3 ≤ x ∧ x ≤ 7 ∧ -3 ≤ y ∧ y ≤ 5 ∧ 0 ≤ z ∧ z ≤ 2 := by
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by unfold params at pars; split at pars <;> omega
  rcases ht with rfl|rfl|rfl <;>
    simp [region,params,shape] at pars here <;> omega

theorem valid_at {t e k l : ℤ} {r : ℕ} {M : Move} (check : validate t e k l r M)
    (pars : params t e k l) (p : Point) (h : region t e k l (p 0) (p 1) (p 2)) :
    target r (M.apply p) := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at check
  have := box pars h
  let a : Fin 11 := ⟨(p 0+3).toNat,by omega⟩
  let b : Fin 9 := ⟨(p 1+3).toNat,by omega⟩
  let c : Fin 3 := ⟨(p 2).toNat,by omega⟩
  have ha : (a.val:ℤ)-3 = p 0 := by unfold a; simp;omega
  have hb : (b.val:ℤ)-3 = p 1 := by unfold b; simp;omega
  have hc : (c.val:ℤ) = p 2 := by unfold c; simp;omega
  have eq : ![p 0,p 1,p 2] = p := by funext i;fin_cases i <;> rfl
  have cert := check.2 a b c
  rw [ha,hb,hc,eq] at cert
  exact cert h

def Handled (t e k l : ℤ) : Prop := ∃ r M, validate t e k l r M = true

theorem solve_region {n : ℕ} {b : Fin 3 → Row (Fin n)} (hf : Full b)
    {t e k l : ℤ} (pars : params t e k l) (done : Handled t e k l)
    (mem : ∀ i, region t e k l (b 0 i) (b 1 i) (b 2 i)) : solved b := by
  obtain ⟨r,M,valid⟩ := done
  have ok : M.ok = true := by simp only [validate,Bool.and_eq_true] at valid; exact valid.1
  apply M.pull ok
  have hin (i) := valid_at valid pars (fun j => b j i) (mem i)
  by_cases hz : r = 0
  · apply direct (M.full ok hf)
    left
    intro i
    simpa only [hz,target,if_true] using hin i
  by_cases ht : r = 1
  · apply direct (M.full ok hf)
    right
    intro i
    simpa only [target,if_neg hz,if_pos ht] using hin i
  simp only [target,if_neg hz,if_neg ht] at hin
  cases h : models[r-2]? with
  | none =>
    simp only [h,Option.getD_none,List.not_mem_nil] at hin
    have := (hf 1 0 (fun i => (hin i).elim)).1
    contradiction
  | some sites =>
    simp only [h,Option.getD_some] at hin
    refine Or.inr ⟨sites,List.mem_of_getElem? h,(fun i j => M.rows b j i),hin,?_⟩
    intro j
    exact ⟨1,0,one_ne_zero,fun k => if k = j then 1 else 0,fun i _ => by simp⟩

assert_kernel_only solve_region
end Zakharov.Slice
