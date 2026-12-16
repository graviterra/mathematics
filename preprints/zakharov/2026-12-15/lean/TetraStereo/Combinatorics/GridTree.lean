import TetraStereo.Combinatorics.GridRules
import TetraStereo.Combinatorics.GeoSliceCheck

/-! Finite search. The two extreme buckets denote entire rays.
They may reach a leaf only in a strip independent of height. -/
namespace Zakharov.Slice.Spatial.Grid
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

open Ten
def realPoint (p : Box) : Point := ![p.1,p.2.1,p.2.2]

def exactZ (p : Box) := decide (-4 < p.2.2 ∧ p.2.2 < 5)

theorem actual {i : Fin m} {p : Box} (e : cell b i = p) (h : exactZ p) :
    realPoint p = fun k => b k i := by
  subst p
  simp only [exactZ,decide_eq_true_eq,cell] at h
  funext k
  fin_cases k
  · rfl
  · rfl
  · change max (-4) (min 5 (b 2 i)) = b 2 i
    omega

def along (M : Move) (p : Box) :=
  M.t 0 + (M.a 0 0*p.1 + (M.a 0 1*p.2.1 + M.a 0 2*p.2.2))

theorem along_eq {M : Move} {i : Fin m} {p : Box} (e : cell b i = p)
    (h : M.a 0 2 = 0 ∨ exactZ p) : along M p = M.rows b 0 i := by
  rcases h with h|h
  · subst p
    simp [cell,along,Move.rows,Move.apply,Fin.sum_univ_succ,h]
  · have h' := congrFun (actual e h) 2
    change p.2.2 = b 2 i at h'
    subst p
    simp [cell] at h'
    simp [cell,along,Move.rows,Move.apply,Fin.sum_univ_succ,h']

inductive Trial where
  | strip (M : Move)
  | model (j : ℕ) (M : Move)
  | branch (p : ℕ) (drop : List ℕ) (no yes : Trial)

def Trial.check (W may must : List ℕ) : Trial → Bool
  | .strip M => M.ok && may.all fun i =>
      let p := decode i
      (decide (M.a 0 2 = 0) || exactZ p) && decide (0 ≤ along M p ∧ along M p ≤ 2)
  | .model j M => M.ok && may.all fun i =>
      exactZ (decode i) && decide (M.apply (realPoint (decode i)) ∈ (models[j]?).getD [])
  | .branch p drop no yes =>
      no.check W (may.filter (· != p)) must &&
        (drop.all (ban W (p::must)) && yes.check W (shrink may drop) (p::must))

theorem Trial.sound (t : Trial) {W may must : List ℕ} (hf : Full b) (ho : HollowImage b)
    (walls : Walls b W) (valid : Valid b may) (seen : Seen b must)
    (ok : t.check W may must) : solved b := by
  induction t generalizing may must with
  | strip M =>
    simp only [check,Bool.and_eq_true] at ok
    apply M.pull ok.1
    apply first_strip (M.full ok.1 hf) (M.hollow ok.1 ho)
    intro i
    obtain ⟨p,hp,e⟩ := valid i
    have a := List.all_eq_true.mp ok.2 _ hp
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at a
    rw [← along_eq e a.1]
    exact a.2
  | model j M =>
    simp only [check,Bool.and_eq_true] at ok
    apply M.pull ok.1
    have inside (i) : (fun l => M.rows b l i) ∈ (models[j]?).getD [] := by
      obtain ⟨p,hp,e⟩ := valid i
      have a := List.all_eq_true.mp ok.2 _ hp
      simp only [Bool.and_eq_true,decide_eq_true_eq] at a
      rw [actual e a.1] at a
      exact a.2
    cases e : models[j]? with
    | none =>
      simp only [e,Option.getD_none,List.not_mem_nil] at inside
      exact absurd (hf 1 0 (fun i => (inside i).elim)).1 one_ne_zero
    | some sites =>
      simp only [e,Option.getD_some] at inside
      refine Or.inr ⟨_,List.mem_of_getElem? e,_,inside,?_⟩
      intro l
      exact ⟨1,0,one_ne_zero,fun k => if k=l then 1 else 0,fun i _ => by simp⟩
  | branch p drop no yes ih jh =>
    simp only [check,Bool.and_eq_true] at ok
    by_cases hit : ∃ i, cell b i = decode p
    · have more : Seen b (p::must) := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|e
        · exact hit
        · exact seen _ e
      exact jh (discard ho walls more valid ok.2.1) more ok.2.2
    · refine ih ?_ seen ok.1
      intro i
      obtain ⟨q,hq,e⟩ := valid i
      have ne : q ≠ p := by rintro rfl; exact hit ⟨i,e⟩
      exact ⟨q,List.mem_filter.mpr ⟨hq,by simp [ne]⟩,e⟩

def Checked (s : List (ℤ × ℤ)) (W : List ℕ) :=
  ∀ {m : ℕ} (b : Fin 3 → Row (Fin m)), Full b → HollowImage b →
    (∀ i, (b 0 i,b 1 i) ∈ s) → Walls b W → solved b

def check (s : List (ℤ × ℤ)) (W drop : List ℕ) (t : Trial) :=
  (s.all fun p => decide (-3 ≤ p.1 ∧ -3 ≤ p.2 ∧ p.2 ≤ 6)) &&
    (drop.all (ban W []) && t.check W (shrink (values s) drop) [])

theorem checked {s W drop t} (ok : check s W drop t) : Checked s W := by
  simp only [check,Bool.and_eq_true] at ok
  intro m b hf ho inside walls
  have nil : Seen b [] := by simp [Seen]
  exact t.sound hf ho walls (discard ho walls nil (initial ok.1 inside) ok.2.1) nil ok.2.2

assert_kernel_only checked
end Zakharov.Slice.Spatial.Grid
