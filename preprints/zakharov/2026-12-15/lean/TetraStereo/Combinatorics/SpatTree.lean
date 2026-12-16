import TetraStereo.Combinatorics.SpatBand
import TetraStereo.Combinatorics.GeoSliceCheck

/-!
# Branch certificates for spatial arrays

A positive branch records an occupied site. An exclusion uses two recorded
sites and the candidate to violate a prescribed vertical band. Every leaf
maps all remaining sites to a width-two slab or to an explicit model.
-/
namespace Zakharov.Slice.Spatial
open Family Ten
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

abbrev Site3 := ℤ × ℤ × ℤ
abbrev Wall := ℤ × ℤ × ℤ

def pt (b : Fin 3 → Row (Fin m)) (i : Fin m) : Site3 :=
  (b 0 i,b 1 i,b 2 i)

def vec (p : Site3) : Point := ![p.1,p.2.1,p.2.2]

def blocks (w : Wall) (p q r : Site3) (a c d : ℤ) :=
  let t := a+c+d
  let z := a*p.2.2+c*q.2.2+d*r.2.2
  decide (0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a*p.1+c*q.1+d*r.1 = t*w.1 ∧ a*p.2.1+c*q.2.1+d*r.2.1 = t*w.2.1 ∧
    (z < t*w.2.2 ∨ t*(w.2.2+1) < z))

theorem block_false (i j l : Fin m) {w : Wall}
    (band : Band b w.1 w.2.1 w.2.2) {a c d : ℤ}
    (h : blocks w (pt b i) (pt b j) (pt b l) a c d) : False := by
  simp only [blocks,decide_eq_true_eq,pt] at h
  obtain ⟨ha,hc,hd,X,Y,miss⟩ := h
  have f := band i j l i a c d 0 ha hc hd le_rfl (by simpa using X) (by simpa using Y)
  simp only [zero_mul,add_zero] at f
  exact miss.elim (not_lt_of_ge f.1) (not_lt_of_ge f.2)

inductive ProofTree where
  | thin (M : Move)
  | fit (j : ℕ) (M : Move)
  | cut (p : Site3) (left right : ProofTree)
  | drop (w : Wall) (p q r : Site3) (a c d : ℤ) (rest : ProofTree)

def ProofTree.check (walls : List Wall) (may must : List Site3) : ProofTree → Bool
  | .thin M => M.ok && may.all fun p =>
      decide (0 ≤ M.apply (vec p) 0 ∧ M.apply (vec p) 0 ≤ 2)
  | .fit j M => M.ok && may.all fun p =>
      decide (M.apply (vec p) ∈ (models[j]?).getD [])
  | .cut p l r => l.check walls (may.filter (· != p)) must && r.check walls may (p::must)
  | .drop w p q r a c d t => decide (w ∈ walls ∧ q ∈ must ∧ r ∈ must) &&
      (blocks w p q r a c d && t.check walls (may.filter (· != p)) must)

theorem vec_pt (b : Fin 3 → Row (Fin m)) (i : Fin m) :
    vec (pt b i) = fun j => b j i := by
  funext j
  fin_cases j <;> rfl

theorem ProofTree.sound (t : ProofTree) (walls : List Wall)
    (hf : Full b) (ho : HollowImage b)
    (bands : ∀ w ∈ walls, Band b w.1 w.2.1 w.2.2)
    (may must : List Site3)
    (inside : ∀ i, pt b i ∈ may)
    (seen : ∀ p ∈ must, ∃ i, pt b i = p)
    (ok : t.check walls may must) : solved b := by
  induction t generalizing may must with
  | thin M =>
    simp only [check,Bool.and_eq_true] at ok
    apply M.pull ok.1
    apply first_strip (M.full ok.1 hf) (M.hollow ok.1 ho)
    intro i
    have h := of_decide_eq_true (List.all_eq_true.mp ok.2 _ (inside i))
    rw [vec_pt] at h
    exact h
  | fit j M =>
    simp only [check,Bool.and_eq_true] at ok
    apply M.pull ok.1
    have hin (i) : (fun k => M.rows b k i) ∈ (models[j]?).getD [] := by
      have h := of_decide_eq_true (List.all_eq_true.mp ok.2 _ (inside i))
      rw [vec_pt] at h
      exact h
    cases h : models[j]? with
    | none =>
      simp only [h,Option.getD_none,List.not_mem_nil] at hin
      have := (hf 1 0 (fun i => (hin i).elim)).1
      contradiction
    | some sites =>
      simp only [h,Option.getD_some] at hin
      refine Or.inr ⟨sites,List.mem_of_getElem? h,(fun i k => M.rows b k i),hin,?_⟩
      intro k
      exact ⟨1,0,one_ne_zero,fun l => if l = k then 1 else 0,fun i _ => by simp⟩
  | cut p l r ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    by_cases hit : ∃ i, pt b i = p
    · apply ihr _ _ inside _ ok.2
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact hit
      · exact seen q h
    · apply ihl _ _ _ seen ok.1
      intro i
      exact List.mem_filter.mpr ⟨inside i,by
        simp [show pt b i ≠ p from fun e => hit ⟨i,e⟩]⟩
  | drop w p q r a c d t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hw,hq,hr⟩,block,valid⟩ := ok
    obtain ⟨j,rfl⟩ := seen q hq
    obtain ⟨l,rfl⟩ := seen r hr
    apply ih _ _ _ seen valid
    intro i
    have ne : pt b i ≠ p := by
      intro e
      rw [← e] at block
      exact block_false i j l (bands w hw) block
    exact List.mem_filter.mpr ⟨inside i,by simp [ne]⟩

assert_kernel_only ProofTree.sound
end Zakharov.Slice.Spatial
