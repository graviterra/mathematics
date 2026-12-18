import TetraStereo.Combinatorics.LiftZAxis

/-! Reading the ten entries from a normalized projection of model 10. -/
namespace Zakharov.Family.LiftZ
open Ten Finset Face
variable {Y : Array} {Z : Fin 20 → Site} {a b c d : I}

private theorem all_indices : ∀ a b c d : I, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    ∀ j : I, j=a ∨ j=b ∨ j=c ∨ j=d := by decide +kernel

theorem count (hd : Distinct a b c d) (ht : ∀ i, ∑ j, (Z i j).val = 3)
    (hz : ∀ i, Z i d = 0) (k : Fin 3) (ha : ∀ i, tetraCoord Z i a = axis k (Y i))
    (hb : ∀ i, tetraCoord Z i b = Y i 2) (q : Site)
    (hq : (q a).val+(q b).val+(q c).val=3) (hqd : q d=0) :
    (tally Z q : ℤ) = pop Y k (q b).val (q a).val := by
  have eq (i) : Z i = q ↔ (Y i 2 = ((q b).val : ℤ) ∧ axis k (Y i) = ((q a).val : ℤ)) := by
    rw [← ha i,← hb i]
    unfold tetraCoord
    constructor
    · intro h
      simp [h]
    · rintro ⟨e,f⟩
      have su := ht i
      rw [Chart.sum4 hd,hz] at su
      have eb : Z i b = q b := Fin.ext (by omega)
      have ea : Z i a = q a := Fin.ext (by omega)
      have ec : Z i c = q c := Fin.ext (by simp only [Fin.val_zero] at su;omega)
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
      funext j
      rcases all_indices a b c d h1 h2 h3 h4 h5 h6 j with rfl|rfl|rfl|rfl
      · exact ea
      · exact eb
      · exact ec
      · rw [hz,hqd]
  simp only [pop,tally,← eq,sum_boole]

def standard : Facet := ⟨2,1,0,0,1,4,2,4,4,2⟩

set_option maxHeartbeats 1200000 in
theorem normalize (h : CutRules Y) (mem : ∀ i, Y i ∈ model9)
    (hd : Distinct a b c d) (ht : ∀ i, ∑ j, (Z i j).val = 3)
    (hz : ∀ i, Z i d = 0) (k : Fin 3) (ha : ∀ i, tetraCoord Z i a = axis k (Y i))
    (hb : ∀ i, tetraCoord Z i b = Y i 2) : table Z a b c d = standard := by
  obtain ⟨⟨g0,g1,g⟩,m0,m1,m2,u0⟩ := profiles h mem k
  have z0 (z u : ℤ) (far : 2<z ∨ 4<2*z+u) : pop Y k z u = 0 := by
    have dom : model9.all (fun p => decide (∀ j : Fin 3, p 2 ≤ 2 ∧ p 2 + axis j p ≤ 4 - p 2)) := by
      decide +kernel
    have none (i) : (if (Y i) 2 = z ∧ axis k (Y i) = u then (1:ℤ) else 0) = 0 := by
      have le := of_decide_eq_true (List.all_eq_true.mp dom _ (mem i)) k
      apply if_neg
      intro hp
      rcases far with f|f
      · omega
      · omega
    simp [pop,none]
  have four : pop Y k 0 4 = 0 := by
    have none (i) : (if (Y i) 2 = 0 ∧ axis k (Y i) = 4 then (1:ℤ) else 0) = 0 := by
      have le := (Z i a).isLt
      rw [← ha]
      unfold tetraCoord
      exact if_neg (by omega)
    simp [pop,none]
  have ground := g.resolve_right (fun bad => by omega)
  have cnt := count hd ht hz k ha hb
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  have e0 := cnt (vertex a) (by simp [vertex,h1.symm,h2.symm]) (by simp [vertex,h3.symm])
  have e1 := cnt (along a b) (by simp [along,h1.symm,h2.symm,h4.symm]) (by simp [along,h3.symm,h5.symm])
  have e2 := cnt (along b a) (by simp [along,h1,h2.symm,h4.symm]) (by simp [along,h3.symm,h5.symm])
  have e3 := cnt (vertex b) (by simp [vertex,h1,h4.symm]) (by simp [vertex,h5.symm])
  have e4 := cnt (along a c) (by simp [along,h1.symm,h4,h2.symm]) (by simp [along,h3.symm,h6.symm])
  have e5 := cnt (Family.center d) (by simp [Family.center,h3,h5,h6]) (by simp [Family.center])
  have e6 := cnt (along b c) (by simp [along,h1,h2,h4.symm]) (by simp [along,h5.symm,h6.symm])
  have e7 := cnt (along c a) (by simp [along,h2,h4,h1.symm]) (by simp [along,h6.symm,h3.symm])
  have e8 := cnt (along c b) (by simp [along,h2,h1,h4]) (by simp [along,h6.symm,h5.symm])
  have e9 := cnt (vertex c) (by simp [vertex,h2,h4]) (by simp [vertex,h6.symm])
  norm_num [vertex,along,Family.center,h1,h1.symm,h2,h2.symm,h3,h4,h5,h6] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have e := z0 3 0 (by decide)
  have f := z0 2 1 (by decide)
  unfold table standard
  congr 1 <;> omega

assert_kernel_only normalize
end Zakharov.Family.LiftZ
