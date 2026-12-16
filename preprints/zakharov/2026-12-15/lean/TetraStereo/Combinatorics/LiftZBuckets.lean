import TetraStereo.Combinatorics.LiftZCenters

/-! Counting on the weighted support gives the same table as counting labels. -/
namespace Zakharov.Family.LiftZ.Eight
open Ten Finset Face
variable {n : ℕ} {Y : Configuration (Fin n) 3} {a b c d : I} {q s : Q} {r t : Row (Fin n)}

private theorem add (us : List (Point × Q))
    (hr : Matches Y us q r) (ht : Matches Y us s t) (x y : ℤ) :
    bucket (us.map fun k => (wt Y k.1,k.2)) q s x y =
      ∑ i, if r i = x ∧ t i = y then (us.map fun k => hit k.1 (Y i)).sum else 0 := by
  induction us with
  | nil => simp [bucket]
  | cons u us ih =>
    have tailEq := ih (fun p h => hr p (List.mem_cons_of_mem _ h))
      (fun p h => ht p (List.mem_cons_of_mem _ h))
    have step (i) :
        (if dot u.2 q = x ∧ dot u.2 s = y then hit u.1 (Y i) else 0) =
        if r i = x ∧ t i = y then hit u.1 (Y i) else 0 := by
      by_cases e : Y i = u.1
      · rw [hr u List.mem_cons_self i e,ht u List.mem_cons_self i e]
      · simp [hit,e]
    unfold bucket at tailEq ⊢
    simp only [List.map_cons,List.sum_cons,tailEq]
    rw [show (if dot u.2 q = x ∧ dot u.2 s = y then wt Y u.1 else 0) =
         ∑ i, (if r i = x ∧ t i = y then hit u.1 (Y i) else 0) from by
           simp only [← step]
           by_cases e : dot u.2 q = x ∧ dot u.2 s = y <;> simp [e,wt]]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      by_cases e : r i = x ∧ t i = y <;> simp [e]

private theorem countBucket {Z : Fin n → Site} {e f g l : I}
    (hd : Distinct a b c d) (mem : ∀ i, Y i ∈ model7)
    (he : Distinct e f g l) (hz : ∀ i, Z i l = 0) (tot : ∀ i, ∑ j, (Z i j).val = 3)
    (hr : Matches Y (atoms a b c d) q (fun i => tetraCoord Z i e))
    (ht : Matches Y (atoms a b c d) s (fun i => tetraCoord Z i f))
    (p : Site) (hp : (p e).val + (p f).val + (p g).val = 3) (pl : p l = 0) :
    tally Z p = bucket (freq Y a b c d) q s (p e).val (p f).val := by
  have eq (i) : Z i=p ↔ tetraCoord Z i e = ((p e).val:ℤ) ∧ tetraCoord Z i f = ((p f).val:ℤ) := by
    unfold tetraCoord
    constructor
    · intro hh
      simp [hh]
    rintro ⟨h1,h2⟩
    have si := tot i
    rw [Chart.sum4 he,hz] at si
    have eqe : Z i e=p e := Fin.ext (by omega)
    have eqf : Z i f=p f := Fin.ext (by omega)
    have eqg : Z i g=p g := Fin.ext (by simp only [Fin.val_zero] at si;omega)
    funext k
    have cover : ∀ a b c d : I, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
        ∀ j : I, j=a ∨ j=b ∨ j=c ∨ j=d := by decide +kernel
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := he
    rcases cover e f g l a1 a2 a3 a4 a5 a6 k with rfl|rfl|rfl|rfl
    · exact eqe
    · exact eqf
    · exact eqg
    · rw [hz,pl]
  unfold freq
  rw [add _ hr ht]
  simp only [fun i => one hd (mem i),← eq,sum_boole,tally,Nat.cast_id]

set_option maxHeartbeats 1800000 in
theorem table_eq {Z : Fin n → Site} {a b c d : I} {e f g l : I}
    (hd : Distinct a b c d) (mem : ∀ i, Y i ∈ model7)
    (he : Distinct e f g l) (hz : ∀ i, Z i l = 0) (tot : ∀ i, ∑ j, (Z i j).val = 3)
    (hr : Matches Y (atoms a b c d) q (fun i => tetraCoord Z i e))
    (ht : Matches Y (atoms a b c d) s (fun i => tetraCoord Z i f)) :
    table Z e f g l = chart (freq Y a b c d) q s := by
  have cnt := countBucket hd mem he hz tot hr ht
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := he
  have e0 := cnt (vertex e) (by simp [vertex,h1.symm,h2.symm]) (by simp [vertex,h3.symm])
  have e1 := cnt (along e f) (by simp [along,h1.symm,h2.symm,h4.symm]) (by simp [along,h3.symm,h5.symm])
  have e2 := cnt (along f e) (by simp [along,h1,h2.symm,h4.symm]) (by simp [along,h3.symm,h5.symm])
  have e3 := cnt (vertex f) (by simp [vertex,h1,h4.symm]) (by simp [vertex,h5.symm])
  have e4 := cnt (along e g) (by simp [along,h1.symm,h4,h2.symm]) (by simp [along,h3.symm,h6.symm])
  have e5 := cnt (Family.center l) (by simp [Family.center,h3,h5,h6]) (by simp [Family.center])
  have e6 := cnt (along f g) (by simp [along,h1,h2,h4.symm]) (by simp [along,h5.symm,h6.symm])
  have e7 := cnt (along g e) (by simp [along,h2,h4,h1.symm]) (by simp [along,h6.symm,h3.symm])
  have e8 := cnt (along g f) (by simp [along,h2,h1,h4]) (by simp [along,h6.symm,h5.symm])
  have e9 := cnt (vertex g) (by simp [vertex,h2,h4]) (by simp [vertex,h6.symm])
  norm_num [vertex,along,Family.center,h1,h1.symm,h2,h2.symm,h3,h4,h5,h6] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  unfold table chart
  congr 1

assert_kernel_only table_eq
end Zakharov.Family.LiftZ.Eight
