import TetraStereo.Combinatorics.GeoActualFilterCount

/-!
# Occupancy of the cube model at mass twenty

Each of its eight corners lies on three of the selected lines
and each of the six interior midpoints lies on two. Equality in
the incidence bound forces all six midpoints to have weight two.
The two tetrahedra of corners then each have every pair sum two.
-/
namespace Zakharov.Family.ModelFilter.Cube
open Ten Finset Cover

abbrev Array20 := Configuration (Fin 20) 3
def w (Y : Array20) (k : ℕ) := ∑ i, ind model2 (Y i) k
variable {Y : Array20}

theorem equation20 (mem : ∀ i, Y i ∈ model2) (l : Form) (v : Point → ℤ)
    (eq : matchRow model2 l v) : dot (w Y) l = ∑ i, v (Y i) := by
  have e : dot (w Y) l = ∑ i, dot (ind model2 (Y i)) l := by
    clear eq
    induction l with
    | nil => simp [dot]
    | cons p l ih =>
      obtain ⟨a,k⟩ := p
      simp only [dot,sum_add_distrib,ih,w,mul_sum]
  rw [e]
  exact sum_congr rfl fun i _ =>
    of_decide_eq_true (List.all_eq_true.mp eq _ (mem i))

theorem sum20 (mem : ∀ i, Y i ∈ model2) (l : Form)
    (eq : matchRow model2 l (fun _ => 1)) : dot (w Y) l = 20 := by
  simpa using equation20 mem l _ eq

theorem capacity20 (mem : ∀ i, Y i ∈ model2) (h : CutRules Y) (t : Ticket)
    (k : ℤ) (l : Form) (ht : t.good) (price : (FourCover.cap t : ℤ) = k)
    (eq : matchRow model2 l (fun p => if t.hit p then 1 else 0)) :
    dot (w Y) l ≤ k := by
  rw [equation20 mem _ _ eq,← price,Finset.sum_boole]
  exact_mod_cast h.1 t ht

theorem corner {a b c d : ℤ} (ab : a+b ≤ 2) (ac : a+c ≤ 2) (ad : a+d ≤ 2)
    (bc : b+c ≤ 2) (bd : b+d ≤ 2) (cd : c+d ≤ 2) :
    a+b+c+d ≤ 4 ∧ (a+b+c+d=4 → a=1 ∧ b=1 ∧ c=1 ∧ d=1) := by omega

theorem force {a b c d e f g h i j k l m n : ℤ}
    (total : a+b+c+d+e+f+g+h+i+j+k+l+m+n=20)
    (hc : c ≤ 2) (hf : f ≤ 2) (hg : g ≤ 2) (hh : h ≤ 2) (hi : i ≤ 2) (hl : l ≤ 2)
    (u1 : a+c+e ≤ 4) (u2 : a+f+k ≤ 4) (u3 : a+g+m ≤ 4)
    (u4 : b+c+d ≤ 4) (u5 : b+f+j ≤ 4) (u6 : b+h+n ≤ 4)
    (u7 : d+g+j ≤ 4) (u8 : d+i+n ≤ 4) (u9 : e+h+k ≤ 4)
    (u10 : e+i+m ≤ 4) (u11 : j+l+n ≤ 4) (u12 : k+l+m ≤ 4) :
    a=1 ∧ b=1 ∧ c=2 ∧ d=1 ∧ e=1 ∧ f=2 ∧ g=2 ∧ h=2 ∧ i=2 ∧
    j=1 ∧ k=1 ∧ l=2 ∧ m=1 ∧ n=1 := by
  have sum : 12 ≤ c+f+g+h+i+l := by
    linear_combination u1+u2+u3+u4+u5+u6+u7+u8+u9+u10+u11+u12 - 3*total
  have c2 : c=2 := by omega
  have f2 : f=2 := by omega
  have g2 : g=2 := by omega
  have h2 : h=2 := by omega
  have i2 : i=2 := by omega
  have l2 : l=2 := by omega
  have t := corner (a:=a) (b:=e) (c:=k) (d:=m) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have s := corner (a:=b) (b:=d) (c:=j) (d:=n) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨e1,e2,e3,e4⟩ := t.2 (by omega)
  obtain ⟨e1,e2,e3,e4⟩ := s.2 (by omega)
  omega

theorem occupied {k : ℕ} (pos : 0 < w Y k) : ∃ i, Y i = model2[k]?.getD 0 := by
  by_contra! bad
  simp [w,ind,bad] at pos

assert_kernel_only force
end Zakharov.Family.ModelFilter.Cube
