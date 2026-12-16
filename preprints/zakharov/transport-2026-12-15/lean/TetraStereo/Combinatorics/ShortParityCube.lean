import TetraStereo.Combinatorics.ShortParityCubeCounts

/-!
# Exact upper bound for lifts of the odd three-cube

A point in the last three coordinates lies at a cube vertex or at a
face center. The two other coordinates are unrestricted integers.
The two inscribed parity tetrahedra share all six edge midpoints.
-/
namespace Zakharov.ParityCube
open Finset Cover Ten
open scoped Classical

def inside (p : Ten.Point) : Prop :=
  (∀ j, (p j).natAbs ≤ 1) ∧ Odd (p 0 + p 1 + p 2)

def v0 : Ten.Point := ![1,1,1]
def v1 : Ten.Point := ![1,-1,-1]
def v2 : Ten.Point := ![-1,1,-1]
def v3 : Ten.Point := ![-1,-1,1]
def ex : Ten.Point := ![1,0,0]
def ey : Ten.Point := ![0,1,0]
def ez : Ten.Point := ![0,0,1]

def sites : List Ten.Point := [v0,v1,v2,v3,-v0,-v1,-v2,-v3,ex,ey,ez,-ez,-ey,-ex]

private theorem nodup : sites.Nodup := by decide

theorem mem_sites (p : Ten.Point) (hp : inside p) : p ∈ sites := by
  have aux (a b c : ℤ) (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1) (hc : c.natAbs ≤ 1)
      (he : Odd (a+b+c)) : ![a,b,c] ∈ sites := by
    have ha' : -1 ≤ a ∧ a ≤ 1 := by omega
    have hb' : -1 ≤ b ∧ b ≤ 1 := by omega
    have hc' : -1 ≤ c ∧ c ≤ 1 := by omega
    obtain ⟨k,hk⟩ := he
    obtain ⟨al,au⟩ := ha'
    obtain ⟨bl,bu⟩ := hb'
    obtain ⟨cl,cu⟩ := hc'
    interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide
  have eq : ![p 0,p 1,p 2] = p := by funext j; fin_cases j <;> rfl
  exact eq ▸ aux (p 0) (p 1) (p 2) (hp.1 0) (hp.1 1) (hp.1 2) hp.2

variable {n : ℕ} {Y : Configuration (Fin n) 3} {Z : Configuration (Fin n) 2}

private theorem total (hy : ∀ i, inside (Y i)) :
    (sites.map (pop Y)).sum = n := by
  rw [← List.sum_toFinset _ nodup]
  have h (p : Ten.Point) : pop Y p = ∑ i, if Y i = p then 1 else (0 : ℕ) := by
    simp [pop]
  simp_rw [h]
  rw [sum_comm]
  have mem (i) : Y i ∈ sites.toFinset := List.mem_toFinset.mpr (mem_sites _ (hy i))
  simp [mem,eq_comm]

theorem bound (hu : UnitConfig (fun i => Fin.append (Z i) (Y i)))
    (hy : ∀ i, inside (Y i)) :
    n ≤ 42 ∧ (n = 42 → ∀ p, inside p → pop Y p = 3) := by
  obtain ⟨ab,ae⟩ := tetrahedron (point hu v0) (point hu v1) (point hu v2) (point hu v3)
    (line hu v0 ex v1 (by decide) (by decide)) (line hu v0 ey v2 (by decide) (by decide))
    (line hu v0 ez v3 (by decide) (by decide)) (line hu v1 (-ez) v2 (by decide) (by decide))
    (line hu v1 (-ey) v3 (by decide) (by decide)) (line hu v2 (-ex) v3 (by decide) (by decide))
  obtain ⟨bb,be⟩ := tetrahedron (point hu (-v0)) (point hu (-v1)) (point hu (-v2)) (point hu (-v3))
    (line hu (-v0) (-ex) (-v1) (by decide) (by decide))
    (line hu (-v0) (-ey) (-v2) (by decide) (by decide))
    (line hu (-v0) (-ez) (-v3) (by decide) (by decide))
    (line hu (-v1) ez (-v2) (by decide) (by decide))
    (line hu (-v1) ey (-v3) (by decide) (by decide))
    (line hu (-v2) ex (-v3) (by decide) (by decide))
  have ht := total hy
  simp only [sites,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ht
  constructor
  · omega
  intro hn p hp
  specialize ae (by omega)
  specialize be (by omega)
  have hm := mem_sites p hp
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

assert_kernel_only bound
#print axioms Zakharov.ParityCube.bound
end Zakharov.ParityCube
