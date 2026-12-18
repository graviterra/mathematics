import TetraStereo.Combinatorics.GridReject

/-! Packed exclusion certificates. The proof checks each indicated convex
combination. The generator chooses both the pivots and the combinations. -/
namespace Zakharov.Slice.Spatial.Grid
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

def decode (n : ℕ) : Box :=
  (((n / 100 : ℕ) : ℤ)-3,((n / 10 % 10 : ℕ) : ℤ)-3,((n%10 : ℕ) : ℤ)-4)

def values (s : List (ℤ × ℤ)) : List ℕ :=
  s.flatMap fun p => (List.range 10).map fun z =>
    100*(p.1+3).toNat + 10*(p.2+3).toNat + z

def Valid (b : Fin 3 → Row (Fin m)) (may : List ℕ) :=
  ∀ i, ∃ t ∈ may, cell b i = decode t

def Seen (b : Fin 3 → Row (Fin m)) (must : List ℕ) :=
  ∀ p ∈ must, Sample b (decode p) false

def Walls (b : Fin 3 → Row (Fin m)) (W : List ℕ) :=
  ∀ w ∈ W, Wall b (decode w)

theorem initial {s : List (ℤ × ℤ)} (bound : s.all fun p =>
    decide (-3 ≤ p.1 ∧ -3 ≤ p.2 ∧ p.2 ≤ 6))
    (inside : ∀ i, (b 0 i,b 1 i) ∈ s) : Valid b (values s) := by
  intro i
  obtain ⟨hx,hy,hz⟩ := of_decide_eq_true (List.all_eq_true.mp bound _ (inside i))
  let z := ((cell b i).2.2+4).toNat
  refine ⟨_,List.mem_flatMap.mpr ⟨_,inside i,List.mem_map.mpr
    ⟨z,List.mem_range.mpr (by unfold z cell;dsimp;omega),rfl⟩⟩,?_⟩
  simp only [decode,cell,z,Prod.mk.injEq]
  constructor
  · omega
  constructor <;> omega

def allowed (W must : List ℕ) (n : ℕ) (f : Bool) : Bool :=
  if f then W.contains n else must.contains n

theorem sample_of_allowed {W must : List ℕ} (walls : Walls b W) (seen : Seen b must)
    {n : ℕ} {f : Bool} (ok : allowed W must n f) : Sample b (decode n) f := by
  cases f
  · exact seen n (by simpa [allowed] using ok)
  · exact walls n (by simpa [allowed] using ok)

def ban (W must : List ℕ) (n : ℕ) : Bool :=
  let i := n%1000
  let j := n/1000%1000
  let k := n/1000000%1000
  let w := n/1000000000%1000
  let f := decide (n/1000000000000%2 = 1)
  let g := decide (n/2000000000000%2 = 1)
  let a := n/4000000000000%100
  let c := n/400000000000000%100
  let d := n/40000000000000000
  (W.contains w && allowed W must j f && allowed W must k g) &&
    rejects (decode w) (decode i) (decode j) (decode k) a c d f g

def shrink (may drop : List ℕ) := may.filter fun i => !(drop.any fun n => n%1000 == i)

theorem discard (ho : HollowImage b) {W may must drop : List ℕ}
    (walls : Walls b W) (seen : Seen b must) (valid : Valid b may)
    (ok : drop.all (ban W must)) : Valid b (shrink may drop) := by
  intro i
  obtain ⟨p,hp,e⟩ := valid i
  refine ⟨p,List.mem_filter.mpr ⟨hp,?_⟩,e⟩
  by_contra bad
  have existsBad : drop.any (fun n => n%1000 == p) = true := by simpa using bad
  obtain ⟨n,hn,hp'⟩ := List.any_eq_true.mp existsBad
  rw [← beq_iff_eq.mp hp'] at e
  have test := List.all_eq_true.mp ok n hn
  simp only [ban,Bool.and_eq_true,List.contains_iff_mem] at test
  exact reject_sound ho (walls _ test.1.1.1) (show Sample b _ false from ⟨i,e⟩)
    (sample_of_allowed walls seen test.1.1.2) (sample_of_allowed walls seen test.1.2) test.2

assert_kernel_only initial
assert_kernel_only discard
end Zakharov.Slice.Spatial.Grid
