import TetraStereo.Combinatorics.LiftZRead

/-! Every twenty-label projection of model 10 that passes the cut rules
has a single population profile, up to the six triangle orientations. -/
namespace Zakharov.Family.LiftZ
open Ten Finset Face
variable {Y : Array} {Z : Fin 20 → Site} {a b c d : I}

private theorem plus {r s t : Q} (h : CutRules Y) (mem : ∀ i, Y i ∈ model9)
    (sum : ∀ i, eval r (Y i) + eval s (Y i) + eval t (Y i) = 3) : adds r s t := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩,_⟩ := present h mem
  have x := sum i
  have y := sum j
  have z := sum k
  have w := sum l
  simp [eval,hi,hj,hk,hl] at x y z w
  simp only [adds,Bool.and_eq_true,beq_iff_eq]
  omega

private theorem as_col (k : Fin 3) (p : Point) : eval (col k) p = axis k p := by
  fin_cases k <;> simp [eval,col,axis]
  ring

private theorem as_z (p : Point) : eval zrow p = p 2 := by
  simp [eval,zrow]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem listed {f : Facet} (hf : f ∈ standard.orientations) : f.Listed := by
  refine ⟨f.code,?_,Facet.decode ?_⟩
  · have check : standard.orientations.all (fun u => inputs.flatten.contains u.code) = true := by
      decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp check f hf)
  · simp only [Facet.orientations,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Facet.Bounded <;> decide +kernel

theorem shape (h : CutRules Y) (mem : ∀ i, Y i ∈ model9)
    (hd : Distinct a b c d) (ht : ∀ i, ∑ j, (Z i j).val = 3)
    (hz : ∀ i, Z i d = 0)
    (hg : ∀ j, Generated Y (fun _ => True) (fun i => tetraCoord Z i j))
    (hf : Full ![fun i => tetraCoord Z i a, fun i => tetraCoord Z i b]) :
    table Z a b c d ∈ standard.orientations := by
  let R (j : I) (i : Fin 20) := tetraCoord Z i j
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
  obtain ⟨r,hr,er⟩ := project h mem (R a) (hg a) (rg a) varyA
  obtain ⟨s,hs,es⟩ := project h mem (R b) (hg b) (rg b) varyB
  obtain ⟨t,ht',et⟩ := project h mem (R c) (hg c) (rg c) varyC
  obtain ⟨k,ok⟩ := triple hr hs ht' (plus h mem (fun i => by rw [← er,← es,← et,total]))
  have norm (u v w : I) (e : Distinct u v w d)
      (p : ∀ i, R u i = eval (col k) (Y i)) (q : ∀ i, R v i = eval zrow (Y i)) :=
    normalize h mem e ht hz k
      (fun i => (p i).trans (as_col k _)) (fun i => (q i).trans (as_z _))
  unfold Perm at ok
  dsimp only at ok
  rcases ok with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [← norm a b c hd er es]
    exact List.mem_cons_self
  · rw [← norm c a b (by unfold Distinct at *;grind) et er]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [← norm b c a (by unfold Distinct at *;grind) es et]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [← norm b a c (by unfold Distinct at *;grind) es er]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · rw [← norm a c b (by unfold Distinct at *;grind) er et]
    simp only [Facet.orientations,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rw [← norm c b a (by unfold Distinct at *;grind) et es]
    simp only [Facet.orientations,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

assert_kernel_only listed
assert_kernel_only shape
end Zakharov.Family.LiftZ
