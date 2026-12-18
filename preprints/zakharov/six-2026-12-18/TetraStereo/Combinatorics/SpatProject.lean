import TetraStereo.Combinatorics.SpatWeights

/-!
# Certified projection test for one mass-19 histogram

An affine coordinate is determined by four observed values. Test all
256 scalar choices, then require the three surviving rows to sum to
three at each of the four interpolation sites.
-/
namespace Zakharov.Family.SpatialLift
open ModelFilter Ten Face Finset
variable {Y : Data} {s : Sites} {Z : Fin 19 → Site} {a b c d : I}

def rows4 : List Form4 :=
  (List.range 4).flatMap fun (i : ℕ) => (List.range 4).flatMap fun (j : ℕ) =>
    (List.range 4).flatMap fun (k : ℕ) => (List.range 4).map fun (l : ℕ) =>
      ((i:ℤ),(j:ℤ),(k:ℤ),(l:ℤ))

def passes (s : Sites) (x : List ℤ) (F : Evaluate) (r : Form4) :=
  !(r.1 == r.2.1 && r.1 == r.2.2.1 && r.1 == r.2.2.2) &&
  (s.zip x).all (fun p => decide (p.2 ≤ 0 ∨ 0 ≤ F r p.1 ∧ F r p.1 ≤ 3))

def eligible (s : Sites) (x : List ℤ) (F : Evaluate) := rows4.filter (passes s x F)

def checking (s : Sites) (x : List ℤ) (F : Evaluate) (C : List ℕ) :=
  let L := eligible s x F
  L.all fun r => L.all fun t => !(L.any fun u => LiftZ.adds r t u) ||
    C.contains (code s x F r t).toNat

def values (R : Row (Fin 19)) (i j k l : Fin 19) : Form4 := (R i,R j,R k,R l)

def Basis (Y : Data) (F : Evaluate) (i j k l : Fin 19) :=
  ∀ R : Row (Fin 19), Generated Y (fun _ => True) R →
    ∀ n, R n = F (values R i j k l) (Y n)

theorem trial {F : Evaluate} {i j k l : Fin 19} (bs : Basis Y F i j k l)
    (R : Row (Fin 19)) (g : Generated Y (fun _ => True) R)
    (rg : ∀ n, 0 ≤ R n ∧ R n ≤ 3) (vary : ¬ ∀ n, R n = R 0) :
    values R i j k l ∈ eligible s (hist Y s) F := by
  have inrow (n) : (R n).toNat ∈ List.range 4 := List.mem_range.mpr (by have := rg n; omega)
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,inrow i,List.mem_flatMap.mpr ⟨_,inrow j,
    List.mem_flatMap.mpr ⟨_,inrow k,List.mem_map.mpr ⟨_,inrow l,?_⟩⟩⟩⟩,?_⟩
  · simp only [values,Int.toNat_of_nonneg (rg _).1]
  have v : R i = R j → R i = R k → R i ≠ R l := by
    intro e f h
    apply vary
    intro n
    have c (m) : R m = R i := by
      rw [bs R g m]
      -- The four equal values determine the same affine constant.
      let S : Row (Fin 19) := fun _ => R i
      have gs : Generated Y (fun _ => True) S :=
        ⟨1,R i,one_ne_zero,fun _ => 0,fun _ _ => by simp [S]⟩
      have he : values R i j k l = values S i j k l := by simp [values,S,← e,← f,← h]
      rw [he,← bs S gs m]
    exact (c n).trans (c 0).symm
  have good : (!(R i == R j && R i == R k && R i == R l)) = true := by
    simpa only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,and_imp,
      beq_iff_eq,beq_eq_false_iff_ne] using v
  simp only [passes,values,good,Bool.true_and,pairs]
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  apply decide_eq_true
  by_cases e : population Y q ≤ 0
  · exact .inl e
  obtain ⟨n,rfl⟩ := hit (not_le.mp e)
  right
  change 0 ≤ F (values R i j k l) (Y n) ∧ F (values R i j k l) (Y n) ≤ 3
  rw [← bs R g]
  exact rg _

theorem verified {F : Evaluate} {i j k l : Fin 19} {C : List ℕ}
    (mem : ∀ i, Y i ∈ s) (nd : s.Nodup) (bs : Basis Y F i j k l)
    (ok : checking s (hist Y s) F C)
    (list : C.all (fun c => inputs.flatten.contains c))
    (hd : Distinct a b c d) (ht : ∀ i, ∑ j, (Z i j).val = 3) (hz : ∀ i, Z i d = 0)
    (hg : ∀ j, Generated Y (fun _ => True) (fun i => tetraCoord Z i j))
    (hf : Full ![fun i => tetraCoord Z i a, fun i => tetraCoord Z i b])
    (bd : (table Z a b c d).Bounded) : (table Z a b c d).Listed := by
  let R (j : I) (i : Fin 19) := tetraCoord Z i j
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
    ⟨Int.natCast_nonneg _,by unfold R tetraCoord;have := (Z i j).isLt;omega⟩
  let L := eligible s (hist Y s) F
  have ha := trial (s:=s) bs (R a) (hg a) (rg a) varyA
  have hb := trial (s:=s) bs (R b) (hg b) (rg b) varyB
  have hc := trial (s:=s) bs (R c) (hg c) (rg c) varyC
  have present : (L.any fun u => LiftZ.adds (values (R a) i j k l) (values (R b) i j k l) u) =
      true := by
    apply List.any_eq_true.mpr
    exact ⟨_,hc,by simp [LiftZ.adds,values,total]⟩
  have accepted := List.all_eq_true.mp (List.all_eq_true.mp ok _ ha) _ hb
  have correct := code_correct mem nd hd ht hz (bs (R a) (hg a)) (bs (R b) (hg b))
  unfold L at present
  simp only [present,Bool.not_true,Bool.false_or,← correct,Int.toNat_natCast] at accepted
  refine ⟨_,?_,Facet.decode bd⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp list _ (List.contains_iff_mem.mp accepted))

assert_kernel_only verified
end Zakharov.Family.SpatialLift
