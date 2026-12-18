import TetraStereo.Combinatorics.GeoActualCubeAxis
import TetraStereo.Combinatorics.GeoActualFilterReduced

/-!
# Only models 8 and 10 can still contribute a twenty-label shadow

Model 3 at mass twenty forces all cube corners and the midpoints of
three independent diagonals from the origin. At each of three
nonconstant projected coordinates the antipodal sum is at least two.
The sums add to six. Equality excludes one as an initial value on
each axis, but three even initial values cannot add to three.
-/
namespace Zakharov.Family
open Finset Face Ten

namespace ModelFilter
open Cube

private theorem parity {a b c x y z : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (u : a+b+c=3) (v : x+y+z=3)
    (p : 2 ≤ a+x ∧ (a+x=2 → a≠1)) (q : 2 ≤ b+y ∧ (b+y=2 → b≠1))
    (r : 2 ≤ c+z ∧ (c+z=2 → c≠1)) : False := by omega

theorem no3 {Y : Array20} (h : CutRules Y) (mem : ∀ i, Y i ∈ model2)
    {Z : Fin 20 → Site} {a b c d : I} (hd : Distinct a b c d)
    (ht : ∀ i, ∑ j, (Z i j).val = 3) (hz : ∀ i, Z i d = 0)
    (hg : ∀ j, Generated Y (fun _ => True) (fun i => tetraCoord Z i j))
    (hf : Full ![fun i => tetraCoord Z i a, fun i => tetraCoord Z i b]) :
    False := by
  choose s hs using present h mem
  let R (j : I) (i : Fin 20) := tetraCoord Z i j
  have pos (j i) : 0 ≤ R j i := Int.natCast_nonneg _
  have total (i) : R a i + R b i + R c i = 3 := by
    have eq := ht i
    rw [Face.Chart.sum4 hd,hz] at eq
    simp only [Fin.val_zero,Nat.add_zero] at eq
    unfold R tetraCoord
    exact_mod_cast eq
  have varyA : ¬ ∀ i, R a i = R a (s 0) := by
    intro eq
    have hh := hf (-(R a (s 0))) ![1,0] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,zero_mul,add_zero]
      change -(R a (s 0)) + R a i = 0
      rw [eq i,neg_add_cancel])
    exact one_ne_zero (hh.2 0)
  have varyB : ¬ ∀ i, R b i = R b (s 0) := by
    intro eq
    have hh := hf (-(R b (s 0))) ![0,1] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,zero_mul,zero_add]
      change -(R b (s 0)) + R b i = 0
      rw [eq i,neg_add_cancel])
    exact one_ne_zero (hh.2 1)
  have varyC : ¬ ∀ i, R c i = R c (s 0) := by
    intro eq
    have hh := hf (R c (s 0)-3) ![1,1] (by
      intro i
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul]
      change R c (s 0)-3+(R a i+R b i)=0
      have := total i
      rw [eq i] at this
      omega)
    exact one_ne_zero (hh.2 0)
  exact parity (pos _ _) (pos _ _) (pos _ _) (pos _ _) (pos _ _) (pos _ _)
    (total (s 0)) (total (s 13)) (axis s hs (R a) (hg a) (pos a) varyA)
    (axis s hs (R b) (hg b) (pos b) varyB) (axis s hs (R c) (hg c) (pos c) varyC)

def survivors (m : ℕ) : List Sites :=
  if m = 20 then [model7,model9] else remaining m

assert_kernel_only no3
end ModelFilter

def FinalShadow (t : Face.Facet) :=
  t.Bounded ∧ ∃ m : ℕ, 19 ≤ m ∧ m ≤ 20 ∧ t.mass = m ∧
    ∃ sites ∈ ModelFilter.survivors m, ∃ Y : Configuration (Fin m) 3, (∀ i, Y i ∈ sites) ∧
    CutRules Y ∧ ∃ Z : Fin m → Site, ∃ a b c d, Distinct a b c d ∧
      (∀ i, ∑ j, (Z i j).val = 3) ∧ (∀ i, Z i d = 0) ∧
      (∀ j, Generated Y (fun _ => True) (fun i => tetraCoord Z i j)) ∧
      Full ![fun i => tetraCoord Z i a, fun i => tetraCoord Z i b] ∧ t = table Z a b c d

theorem ReducedShadow.final_filter {t : Face.Facet} (h : ReducedShadow t) : FinalShadow t := by
  obtain ⟨ht,m,lo,hi,eq,s,hs,Y,mem,rules,Z,a,b,c,d,hd,tot,hz,gen,full,tab⟩ := h
  refine ⟨ht,m,lo,hi,eq,s,?_,Y,mem,rules,Z,a,b,c,d,hd,tot,hz,gen,full,tab⟩
  by_cases e : m = 20
  · clear eq
    subst m
    change s ∈ [model2,model7,model9] at hs
    rcases List.mem_cons.mp hs with rfl|ok
    · exact (ModelFilter.no3 rules mem hd tot hz gen full).elim
    exact ok
  · simpa [ModelFilter.survivors,e] using hs

theorem Shadow.final_filter {t : Face.Facet} (h : Shadow t) : FinalShadow t :=
  h.reduced.final_filter

theorem Shadow.listed_of_final {t : Face.Facet} (h : Shadow t)
    (tables : ∀ r, FinalShadow r → r.Listed) : t.Listed :=
  tables t h.final_filter

assert_kernel_only Shadow.final_filter
assert_kernel_only Shadow.listed_of_final
end Zakharov.Family
