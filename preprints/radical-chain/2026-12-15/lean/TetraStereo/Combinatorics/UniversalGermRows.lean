import TetraStereo.Combinatorics.UniversalPatchStrict

/-! # Affine changes of squared thresholds

The coefficient and normal of each spherical halfspace are fixed.
The radicand is allowed to vary affinely with a common parameter.
The finite candidate list can then be formed before choosing that parameter.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Germ
open HexagonCage.Runtime

structure Moving where
  a : Q
  s : ℚ
  base : ℚ
  rate : ℚ

def Moving.get (x : ℚ) (r : Moving) : Row :=
  ⟨r.a,r.s,r.base + r.rate*x⟩

def fixed (r : Row) : Moving := ⟨r.a,r.s,r.rad,0⟩

@[simp] theorem get_fixed (x : ℚ) (r : Row) : Moving.get x (fixed r) = r := by
  simp [Moving.get,fixed]

def aux (r : Moving) := fixed (side (Moving.get 0 r))

@[simp] theorem get_aux (x : ℚ) (r : Moving) :
    Moving.get x (aux r) = side (Moving.get x r) := by
  rw [aux,get_fixed]
  rfl

abbrev Job := (Moving × Moving) × ℚ

def sample (x : ℚ) (j : Job) : Trial :=
  ((Moving.get x j.1.1,Moving.get x j.1.2),j.2)

def groups (L : List Moving) : List (Moving × Moving) :=
  (fixed eX, fixed eY) :: L.flatMap fun r => (aux r :: L).map (r,·)

def jobs (L : List Moving) : List Job := (groups L).product [1,-1]

theorem map_groups (x : ℚ) (L : List Moving) :
    (groups L).map (fun p => (Moving.get x p.1,Moving.get x p.2)) =
      pairs (L.map (Moving.get x)) := by
  simp [groups,pairs,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem map_jobs (x : ℚ) (L : List Moving) :
    (jobs L).map (sample x) = trials (L.map (Moving.get x)) := by
  rw [trials,← map_groups]
  simp [jobs,List.product,List.map_flatMap,List.flatMap_map,sample]

theorem groups_length (L : List Moving) : (groups L).length = count L.length := by
  have h := congrArg List.length (map_groups 0 L)
  simpa only [List.length_map,size,count] using h

theorem jobs_length (L : List Moving) : (jobs L).length = count L.length * 2 := by
  exact (List.length_product (groups L) ([1,-1] : List ℚ)).trans (by rw [groups_length]; rfl)

/-- An open or nonpositive margin gets the same positive increment in
normalized squared units, before multiplying by each ray's squared norm. -/
def movingRows (z : Strict.Input) : List Moving :=
  let k := z.frame.axis
  let R := z.axial * dot k k
  ⟨k,-1,R,0⟩ :: ⟨-k,-1,R,0⟩ :: (List.finRange 4).map fun i =>
    let a := z.frame.rays i
    let g := dot a a
    if z.strict = false ∧ 0 < z.margin then ⟨a,1,z.margin*g,0⟩
    else ⟨a,1,max 0 z.margin*g,g⟩

def rows (xs : List Strict.Input) := xs.flatMap movingRows

theorem six (z : Strict.Input) : (movingRows z).length = 6 := by simp [movingRows]

theorem rows_length (xs : List Strict.Input) : (rows xs).length = xs.length*6 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (movingRows x ++ rows xs).length = _
    rw [List.length_append,six,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem materialize (z : Strict.Input) (x : ℚ) :
    (movingRows z).map (Moving.get x) = (z.closed x).rows := by
  by_cases h : z.strict = false ∧ 0 < z.margin
  · simp [movingRows,Moving.get,Strict.Input.closed,Reading.rows,h,Function.comp_def]
  simp [movingRows,Moving.get,Strict.Input.closed,Reading.rows,h,Function.comp_def,add_mul,
    mul_comm x]

theorem map_rows (xs : List Strict.Input) (x : ℚ) :
    (rows xs).map (Moving.get x) = (Strict.strengthen xs x).flatMap Reading.rows := by
  simp [rows,List.map_flatMap,Strict.strengthen,List.flatMap_map,materialize]

theorem ready_stable (xs : List Strict.Input) {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    (Strict.strengthen xs x).all Reading.ok = (Strict.strengthen xs y).all Reading.ok := by
  have h (z : Strict.Input) : (z.closed x).ok = (z.closed y).ok := by
    by_cases k : z.strict = false ∧ 0 < z.margin
    · simp [Strict.Input.closed,k]
    simp [Strict.Input.closed,k,Reading.ok,add_pos_of_nonneg_of_pos (le_max_left 0 z.margin) hx,
      add_pos_of_nonneg_of_pos (le_max_left 0 z.margin) hy]
  simp [Strict.strengthen,List.all_map,Function.comp_def,h]

assert_kernel_only map_jobs
assert_kernel_only jobs_length
assert_kernel_only map_rows
assert_kernel_only ready_stable
end TetraStereo.Combinatorics.Universal.Patch.Germ
