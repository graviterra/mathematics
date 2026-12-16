import TetraStereo.Combinatorics.PitRead
import TetraStereo.Combinatorics.PitBasis
import TetraStereo.Combinatorics.PitEscape

/-! Closure of the 19-label pyramid by the three coupled marginals.
If the bottom misses an edge, transport to model 8 instead. -/
namespace Zakharov.Family.Pit
open Ten Finset Face ModelFilter LiftZ
variable {Y : Data} {Z : Fin 19 → Site} {a b c d : I}

private theorem as_col (k : Fin 3) (p : Point) : eval (col k) p = axis k p := by
  fin_cases k <;> simp [eval,col,axis]
  ring

private theorem as_z (p : Point) : eval zrow p = p 2 := by
  simp [eval,zrow]

theorem projection (mem : ∀ i, Y i ∈ model9) (h : CutRules Y) (touch : Touch Y)
    (r : Row (Fin 19)) (gen : Generated Y (fun _ => True) r)
    (rg : ∀ i, 0 ≤ r i ∧ r i ≤ 3) (vary : ¬ ∀ i, r i = r 0) :
    ∃ q ∈ choices, ∀ i, r i = eval (shift q) (Y i) := by
  obtain ⟨q,w,x,y,z,eq⟩ := basis mem h r gen rg
  refine ⟨q,screen mem h touch w x y z ?_ ?_,eq⟩
  · intro i
    simpa only [good,decide_eq_true_eq,← eq] using rg i
  · intro bad
    exact vary fun i => by rw [eq,eq,bad]

set_option maxHeartbeats 2400000
theorem pyramid (simplex : CheckModel 19 model7) : CheckModel 19 model9 := by
  intro Y mem h Z a b c d hd ht hz hg hf hb hm
  by_cases touch : Touch Y
  case neg =>
    unfold Touch at touch
    push Not at touch
    obtain ⟨k, hk⟩ := touch
    obtain ⟨Y',m',rules,pull⟩ := escape mem h k hk
    exact simplex Y' m' rules Z a b c d hd ht hz (fun j => pull _ (hg j)) hf hb hm
  let R (j : I) (i : Fin 19) := tetraCoord Z i j
  have pos (j i) : 0 ≤ R j i := Int.natCast_nonneg _
  have total (i) : R a i + R b i + R c i = 3 := by
    have eq := ht i
    rw [Face.Chart.sum4 hd,hz] at eq
    simp only [Fin.val_zero,Nat.add_zero] at eq
    unfold R tetraCoord
    exact_mod_cast eq
  have varyA : ¬ ∀ i, R a i = R a 0 := by
    intro eq
    have hh := hf (-(R a 0)) ![1,0] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,zero_mul,add_zero]
      change -(R a 0) + R a i = 0
      rw [eq i,neg_add_cancel])
    exact one_ne_zero (hh.2 0)
  have varyB : ¬ ∀ i, R b i = R b 0 := by
    intro eq
    have hh := hf (-(R b 0)) ![0,1] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,zero_mul,zero_add]
      change -(R b 0) + R b i = 0
      rw [eq i,neg_add_cancel])
    exact one_ne_zero (hh.2 1)
  have varyC : ¬ ∀ i, R c i = R c 0 := by
    intro eq
    have hh := hf (R c 0-3) ![1,1] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul]
      change R c 0-3+(R a i+R b i)=0
      have := total i
      rw [eq i] at this
      omega)
    exact one_ne_zero (hh.2 0)
  have rg (j i) : 0 ≤ R j i ∧ R j i ≤ 3 :=
    ⟨pos j i,by unfold R tetraCoord;have := (Z i j).isLt;omega⟩
  obtain ⟨r,hr,er⟩ := projection mem h touch (R a) (hg a) (rg a) varyA
  obtain ⟨s,hs,es⟩ := projection mem h touch (R b) (hg b) (rg b) varyB
  obtain ⟨t,ht',et⟩ := projection mem h touch (R c) (hg c) (rg c) varyC
  obtain ⟨k,ok⟩ := three hr hs ht' (adds_of mem h (fun i => by rw [← er,← es,← et,total]))
  have norm (u v w : I) (e : Distinct u v w d)
      (p : ∀ i, R u i = eval (col k) (Y i)) (q : ∀ i, R v i = eval zrow (Y i)) :=
    readout mem e ht hz k (fun i => (p i).trans (as_col k _)) (fun i => (q i).trans (as_z _))
  have finishHere (u v w : I)
      (e : table Z u v w d = shadow (view Y k) ∧ (view Y k).t = 0)
      (orient : table Z a b c d ∈ (table Z u v w d).orientations) : (table Z a b c d).Listed := by
    obtain ⟨i,hi,hk⟩ := touch k
    rw [e.1] at orient
    exact Pit.listed (reduceView mem h k e.2) (hit (k:=k) i hi hk) (each mem h k).2 orient hb
  generalize shift r = rr at er ok
  generalize shift s = ss at es ok
  generalize shift t = tt at et ok
  unfold Perm at ok
  dsimp only at ok
  rcases ok with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have e := norm a b c hd er es
    apply finishHere _ _ _ e
    exact List.mem_cons_self
  · have e := norm c a b (by unfold Distinct at hd ⊢;grind) et er
    apply finishHere _ _ _ e
    simp only [Facet.orientations,List.mem_cons]
    exact Or.inr (Or.inl rfl)
  · have e := norm b c a (by unfold Distinct at hd ⊢;grind) es et
    apply finishHere _ _ _ e
    simp only [Facet.orientations,List.mem_cons]
    exact Or.inr (Or.inr (Or.inl rfl))
  · have e := norm b a c (by unfold Distinct at hd ⊢;grind) es er
    apply finishHere _ _ _ e
    simp only [Facet.orientations,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have e := norm a c b (by unfold Distinct at hd ⊢;grind) er et
    apply finishHere _ _ _ e
    simp only [Facet.orientations,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have e := norm c b a (by unfold Distinct at hd ⊢;grind) et es
    apply finishHere _ _ _ e
    simp only [Facet.orientations,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

assert_kernel_only pyramid
end Zakharov.Family.Pit
