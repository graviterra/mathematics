import TetraStereo.Combinatorics.GeoFinite
import TetraStereo.Combinatorics.GeoTinyHeight
import TetraStereo.Combinatorics.GeoTinyArea
import TetraStereo.Combinatorics.GeoTinyMask

/-!
# Bounded configurations for the spatial test

The remaining test uses distinct sites in one of four explicit horizontal
charts, with at most twelve levels and at most eight levels over any one site.
-/
namespace Zakharov.Slice
open Family Finset Ten
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

theorem shaped (hf : Full b) (ho : HollowImage b)
    (count : 8 < (univ.image (fun i l => b l i)).card) :
    solved b ∨ ∃ M : Move, M.ok ∧ ∃ k : Kind, k ≠ .strip ∧
      ∀ i, accept k (M.rows b 0 i) (M.rows b 1 i) := by
  obtain ⟨M,inv,full,hollow,_⟩ := tall_section hf ho count
  obtain ⟨N,ok,z,k,hk⟩ := half_plane _ full hollow
  let T := M.stack N.lift
  have okT : T.ok := M.stack_ok _ inv (N.lift_ok ok)
  have inside (i) : accept k (T.rows b 0 i) (T.rows b 1 i) := by
    have eq := N.lift_eq z (M.apply (fun j => b j i))
    simp only [T,Move.rows,Move.stack_apply,eq.1,eq.2]
    exact hk i
  by_cases e : k = .strip
  · subst k
    exact Or.inl (T.pull okT (first_strip (T.full okT hf) (T.hollow okT ho) inside))
  · exact Or.inr ⟨T,okT,k,e,inside⟩


def Short (b : Fin 3 → Row (Fin m)) :=
  (∃ k : Kind, k ≠ .strip ∧ ∀ i, accept k (b 0 i) (b 1 i)) ∧
    (∀ i, 0 ≤ b 2 i ∧ b 2 i ≤ 11) ∧ Fibers b

theorem normalize_short (hf : Full b) (ho : HollowImage b)
    (k : Kind) (ne : k ≠ .strip) (mem : ∀ i, accept k (b 0 i) (b 1 i)) :
    solved b ∨ ∃ M : Move, M.ok ∧ Short (M.rows b) := by
  rcases tiny_mask k ne mem with ⟨M,ok,h⟩|⟨o,i,j,a,c,d,u,v,pos,_,ha,hc,hd,s,x,y,balance⟩
  · exact Or.inl (M.pull ok (first_strip (M.full ok hf) (M.hollow ok ho) h))
  have center : InteriorTriangle b o i j u v := ⟨a,c,d,ha,hc,hd,s,x,y,balance⟩
  obtain ⟨M,ok,fixXY,low⟩ := short_shear ho (tiny_diameter k ne mem) center pos
  have x' (r) := (fixXY r).1
  have y' (r) := (fixXY r).2
  refine Or.inr ⟨M,ok,⟨k,ne,fun r => by rw [x',y']; exact mem r⟩,low,?_⟩
  have center' : InteriorTriangle (M.rows b) o i j u v := by
    simpa only [InteriorTriangle,minor,delta,x',y'] using center
  have pos' : 0 < minor (M.rows b) o i j := by simpa only [minor,delta,x',y'] using pos
  exact short_column (M.hollow ok ho) center' pos'

def ShortTest :=
  ∀ {r : ℕ}, 9 ≤ r → r ≤ 128 → ∀ c : Fin 3 → Row (Fin r),
    Function.Injective (fun i l => c l i) → Short c → Full c → HollowImage c →
    ¬ Narrow c → ¬ ThreeLayers c → solved c

theorem short_test (test : ShortTest) (hf : Full b) (ho : HollowImage b)
    (count : 8 < siteCount b) (inside : Short b) : solved b := by
  obtain ⟨r,c,I,eq,sur,fc,hc,inj,pull,card⟩ := box_sites hf ho
  apply pull
  by_cases s : Narrow c ∨ ThreeLayers c
  · exact cover_three_layers fc hc s
  obtain ⟨⟨k,ne,mem⟩,small,f⟩ := inside
  have fit (i) : accept k (c 0 i) (c 1 i) := by
    obtain ⟨j,rfl⟩ := sur i
    rw [eq,eq]
    exact mem j
  have low (i) : 0 ≤ c 2 i ∧ c 2 i ≤ 11 := by
    obtain ⟨j,rfl⟩ := sur i
    rw [eq]
    exact small j
  have thin : Fibers c := by
    intro i j
    obtain ⟨a,rfl⟩ := sur i
    obtain ⟨d,rfl⟩ := sur j
    simp only [eq]
    exact f a d
  exact test (by unfold siteCount at count; omega)
    (short_card thin (tiny_card k ne fit) inj) c inj ⟨⟨k,ne,fit⟩,low,thin⟩ fc hc
    (fun e => s (.inl e)) (fun e => s (.inr e))

theorem short_cover (test : ShortTest) (hf : Full b) (ho : HollowImage b)
    (count : 8 < siteCount b) : solved b := by
  rcases shaped hf ho count with sol|⟨M,ok,k,ne,mem⟩
  · exact sol
  apply M.pull ok
  have hf' := M.full ok hf
  have ho' := M.hollow ok ho
  rcases normalize_short hf' ho' k ne mem with sol|⟨N,inv,inside⟩
  · exact sol
  exact N.pull inv (short_test test (N.full inv hf') (N.hollow inv ho')
    (by rw [N.siteCount_eq inv,M.siteCount_eq ok]; exact count) inside)

assert_kernel_only shaped
assert_kernel_only normalize_short
assert_kernel_only short_test
assert_kernel_only short_cover
end Zakharov.Slice
