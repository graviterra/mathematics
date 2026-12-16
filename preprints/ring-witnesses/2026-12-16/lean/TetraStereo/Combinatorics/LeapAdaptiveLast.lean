import TetraStereo.Combinatorics.LeapAdaptiveLower
import TetraStereo.Combinatorics.LeapAdaptiveResults

/-! # An adversary on the final answer

After a zero prefix, a short-period treeSpike can stay within budget by
answering the last question truthfully. A longer period can match either
last reply, with the exceptional residue chosen after the question.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree Finset

private theorem cut (m : ℕ) {t : Tree} (h : depth t ≤ m+1) :
    ∃ a b : Tree, depth a ≤ m ∧ depth b ≤ 1 ∧
    ∀ p, 0 < p → ∀ r e z, Path (signal p (treeSpike p r)) b e z →
      Path (signal p (treeSpike p r)) t (e + hits p r a) z := by
  induction m generalizing t with
  | zero => exact ⟨leaf 0,t,le_refl _,h,fun _ _ _ _ _ v => v⟩
  | succ m ih =>
    cases t with
    | leaf i => exact ⟨leaf 0,leaf i,Nat.zero_le _,by simp [depth],fun _ _ _ _ _ v => v⟩
    | ask i u v =>
      simp only [depth] at h
      obtain ⟨a,b,ma,mb,lift⟩ := ih (t := u) (by omega)
      refine ⟨ask i a (leaf 0),b,by simp only [depth]; omega,mb,?_⟩
      intro p hp r e z path
      simpa only [hits,spike_signal hp,decide_eq_true_eq,Nat.add_assoc] using
        (Path.no (i := i) (b := v) (lift p hp r e z path))

private theorem fake_yes {q e i : ℕ} {a : Tree} (hq : 0 < q) (h : depth a ≤ q*e) :
    ∃ r < q, hits q r a + (if i % q = r then 0 else 1) ≤ e := by
  by_contra! all
  have count : ∑ r ∈ range q, (e + if i % q = r then 1 else 0) ≤
      ∑ r ∈ range q, hits q r a := by
    apply sum_le_sum
    intro r hr
    specialize all r (mem_range.mp hr)
    split <;> split at all <;> omega
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt i hq)),
    sum_const,card_range] at count
  change q * e + 1 ≤ _ at count
  exact (Nat.not_succ_le_self _) (count.trans ((hits_le hq a).trans h))

private theorem leaf_of {t : Tree} (h : depth t = 0) : ∃ p, t = leaf p := by
  cases t with
  | leaf p => exact ⟨p,rfl⟩
  | ask => simp [depth] at h

theorem last_bound {t : Tree} {e : ℕ} (ok : Reads t e)
    (fit : 5 * (e+1) ≤ 7*e + 1) : 5 * (e+1) + 1 ≤ depth t := by
  by_contra! no
  obtain ⟨a,b,da,db,lift⟩ := cut (5*e+4) (t := t) (by omega)
  have claim (p : ℕ) (hp : p ∈ [2,3,5,7]) (lp : 1 < p)
      (r : ℕ) (hr : r < p) (k z : ℕ) (path : Path (signal p (treeSpike p r)) b k z)
      (le : k + hits p r a ≤ e) : z = p := by
    have w := spike_word (p := p) lp hr
    have pr : p.Prime ∧ p ∣ 210 := by
      simp at hp
      rcases hp with rfl|rfl|rfl|rfl <;> decide
    exact ok p _ ⟨pr.1,pr.2,w⟩ _ _ (lift p (by omega) _ _ _ path) le
  obtain ⟨r,hr,cp⟩ := sparse (by decide : 0 < 5) (show depth a < 5 * (e+1) by omega)
  obtain ⟨s,hs,cq⟩ := sparse (by decide : 0 < 7) (show depth a < 7 * (e+1) by omega)
  have f := claim 5 (by simp) (by decide) r hr
  have g := claim 7 (by simp) (by decide) s hs
  cases b with
  | leaf z =>
    have x := f _ _ (.done z) (by omega)
    have y := g _ _ (.done z) (by omega)
    omega
  | ask i u v =>
    simp only [depth] at db
    obtain ⟨l,rfl⟩ := leaf_of (t := u) (by omega)
    obtain ⟨j,rfl⟩ := leaf_of (t := v) (by omega)
    by_cases pos : i % 5 = r
    · obtain ⟨w,hw,hc⟩ := fake_yes (i := i) (q := 7) (e := e) (a := a) (by decide) (by omega)
      have x := f _ _ (.yes (.done j)) (by simpa [spike_signal (p := 5) (by decide),pos] using cp)
      have y := claim 7 (by simp) (by decide) w hw _ _ (.yes (.done j))
        (by simpa [spike_signal (p := 7) (by decide),Nat.add_comm] using hc)
      omega
    · have x := f _ _ (.no (.done l)) (by simpa [spike_signal (p := 5) (by decide),pos] using cp)
      have y : l = 7 := by
        obtain ⟨w,hw,hc⟩ := sparse (by decide : 0 < 7)
          (show depth (ask i a (leaf 0)) < 7 * (e+1) by simp only [depth]; omega)
        exact claim 7 (by simp) (by decide) w hw _ _ (.no (.done l))
          (by simpa [hits,spike_signal (p := 7) (by decide),Nat.add_comm] using hc)
      omega

assert_kernel_only last_bound
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
