import TetraStereo.Combinatorics.LiftZRest

/-! Recover all projected populations from a histogram on model sites. -/
namespace Zakharov.Family.SpatialLift
open ModelFilter Ten Face Finset
variable {Y : Data} {s : Sites} {Z : Fin 19 → Site} {a b c d : I}

def population (Y : Data) (p : Point) : ℤ := ∑ i, if Y i = p then 1 else 0
def hist (Y : Data) (s : Sites) := s.map (population Y)
def value (s : Sites) (x : List ℤ) (f : Point → ℤ) :=
  ((s.zip x).map (fun z => z.2 * f z.1)).sum

theorem hit {p : Point} (pos : 0 < population Y p) : ∃ i, Y i = p := by
  by_contra! h
  simp [population,h] at pos

theorem has_mass (i : Fin 19) : 0 < population Y (Y i) :=
  sum_pos' (fun j _ => by split <;> decide) ⟨i,mem_univ _,by simp⟩

theorem pairs (Y : Data) (s : Sites) :
    s.zip (hist Y s) = s.map (fun p => (p,population Y p)) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    change (p,population Y p)::s.zip (hist Y s) = _
    rw [ih]
    rfl

theorem value_correct (mem : ∀ i, Y i ∈ s) (nd : s.Nodup) (f : Point → ℤ) :
    value s (hist Y s) f = ∑ i, f (Y i) := by
  unfold value
  rw [pairs,List.map_map,← List.sum_toFinset _ nd]
  simp only [Function.comp_apply,population,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mem i]

abbrev Form4 := LiftZ.Q
abbrev Evaluate := Form4 → Point → ℤ

def projected (s : Sites) (x : List ℤ) (F : Evaluate) (r t : Form4) (u v : ℤ) :=
  value s x (fun p => if F r p = u ∧ F t p = v then 1 else 0)

def code (s : Sites) (x : List ℤ) (F : Evaluate) (r t : Form4) :=
  let n := projected s x F r t
  n 3 0+5*(n 2 1+5*(n 1 2+5*(n 0 3+5*(n 2 0+5*(n 1 1+5*(n 0 2+5*(n 1 0+5*(n 0 1+5*n 0 0))))))))

private theorem indices : ∀ a b c d : I, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    ∀ j : I, j=a ∨ j=b ∨ j=c ∨ j=d := by decide +kernel

private theorem count (mem : ∀ i, Y i ∈ s) (nd : s.Nodup)
    (hd : Distinct a b c d) (ht : ∀ i, ∑ j, (Z i j).val = 3)
    (hz : ∀ i, Z i d = 0) {F : Evaluate} {r t : Form4}
    (ha : ∀ i, tetraCoord Z i a = F r (Y i))
    (hb : ∀ i, tetraCoord Z i b = F t (Y i)) (q : Site)
    (hq : (q a).val+(q b).val+(q c).val=3) (hqd : q d=0) :
    (tally Z q : ℤ) = projected s (hist Y s) F r t (q a).val (q b).val := by
  have eq (i) : Z i = q ↔ (F r (Y i) = ((q a).val : ℤ) ∧ F t (Y i) = ((q b).val : ℤ)) := by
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
      rcases indices a b c d h1 h2 h3 h4 h5 h6 j with rfl|rfl|rfl|rfl
      · exact ea
      · exact eb
      · exact ec
      · rw [hz,hqd]
  unfold projected
  rw [value_correct mem nd]
  simp only [tally,← eq,sum_boole]

set_option maxHeartbeats 1000000 in
theorem code_correct (mem : ∀ i, Y i ∈ s) (nd : s.Nodup)
    (hd : Distinct a b c d) (ht : ∀ i, ∑ j, (Z i j).val = 3)
    (hz : ∀ i, Z i d = 0) {F : Evaluate} {r t : Form4}
    (ha : ∀ i, tetraCoord Z i a = F r (Y i))
    (hb : ∀ i, tetraCoord Z i b = F t (Y i)) :
    ((table Z a b c d).code:ℤ) = code s (hist Y s) F r t := by
  have cnt := count mem nd hd ht hz ha hb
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
  unfold table Facet.code code
  push_cast
  omega

assert_kernel_only code_correct
end Zakharov.Family.SpatialLift
