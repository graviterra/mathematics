import TetraStereo.Combinatorics.UniversalMolFinishAdmission

/-!
# Materializing the chemistry annotations of a parsed graph

This is the default empty candidate-cycle call. The two default-bond passes,
three stereo filters, resonance moves, donors, acceptors and pairwise
tautomer move list are materialized. The filters share one indexed atom
list. The result's molecular graph and resonance bond accessor are closures.
Constructing a closure is local, invoking it would be a separate charge.
Certification including the valence test is a subsequent operation.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
open OneCenter HexagonCage.Runtime

private abbrev Sites := List (ℕ × AtomSpec)

/-- Each filter below uses a fixed local test and emits zero or one record. -/
private def filterM {A B : Type} (xs : List A) (f : A → Option B) : Meter (List B) :=
  ⟨xs.filterMap f, cells xs (fun _ => 1)⟩

private def indexedM (m : RawMolecule) : Meter Sites :=
  ⟨enumerate m.atoms,cells m.atoms (fun _ => 1)⟩

private theorem index_length (xs : List AtomSpec) (i : ℕ) :
    (enumerateFrom i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [enumerateFrom,ih]

def resonanceM (m : RawMolecule) : Meter ResonanceNormalization :=
  (normalizeM m).next fun g =>
    let moves : Meter (List ResonanceMove) := filterM g.bonds fun b =>
      if b.kind = .aromatic then
        some { kind := .aromaticKekuleCollapse,atoms := [b.source,b.target] }
      else none
    moves.localOp fun ms =>
      { source := m, normalized := g, moves := ms
        bondSemantics := fun u v =>
          match g.bonds.find? fun b => b.connects u v with
          | none => none
          | some b =>
            if b.kind = .aromatic then some .aromaticDelocalized
            else some (.localized b.kind.order) }

theorem resonanceM_out (m : RawMolecule) :
    (resonanceM m).out = resonanceNormalize m := rfl

private theorem normalized_sizes (m : RawMolecule) :
    (normalizeM m).out.atoms = m.atoms ∧
    (normalizeM m).out.bonds.length = m.bonds.length := by
  simp [normalizeM_out,RawMolecule.normalizeUnspecifiedBonds]

theorem resonanceM_steps (m : RawMolecule) (n : ℕ) (ha : m.atoms.length ≤ n)
    (hb : m.bonds.length ≤ n) :
    (resonanceM m).steps ≤ 2*n^2 + 6*n + 5 := by
  have h := normalizeM_steps m n ha hb
  simp only [resonanceM,Meter.next,Meter.localOp,filterM,cells_const,(normalized_sizes m).2]
  calc
    _ ≤ loop n (2*n+3) + 1 + (loop n 1 + 1) + 1 := by gcongr
    _ = _ := by unfold loop; ring

private def stereoM (m : RawMolecule) (xs : Sites) : Meter StereobondSemantics :=
  let dirs : Meter (List StereobondAnnotation) := filterM m.bonds fun b =>
    match b.kind.directional? with
    | some true => some ⟨b.source,b.target,.up⟩
    | some false => some ⟨b.source,b.target,.down⟩
    | none => none
  let hands := filterM xs fun a =>
    match a.2.tetrahedral? with
    | none => none
    | some t => some (a.1,t)
  let axes := filterM m.bonds fun b =>
    if b.kind = .double then some (b.source,b.target,DoubleBondStereo.unspecified)
    else none
  dirs.both (hands.both axes Prod.mk) fun ds rest => ⟨ds,rest.1,rest.2⟩

private theorem stereoM_steps (m : RawMolecule) (xs : Sites) (n : ℕ) (ha : xs.length ≤ n)
    (hb : m.bonds.length ≤ n) : (stereoM m xs).steps ≤ 6*n+5 := by
  simp only [stereoM,filterM,Meter.both,cells_const,loop]
  omega

private def transfersM (ds acc : List ℕ) : Meter (List TautomerMove) :=
  concatMap ds fun d => filterM acc fun a =>
    if d = a then none else some ⟨.mobileHydrogenTransfer,d,a⟩

private theorem transfersM_out (ds acc : List ℕ) :
    (transfersM ds acc).out = tautomerMoves ds acc := by
  simp only [transfersM,concatMap,filterM,tautomerMoves,listBind]
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.flatMap_cons,List.foldr_cons,ih]

private theorem transfersM_steps (ds acc : List ℕ) (n : ℕ) (hd : ds.length ≤ n)
    (hc : acc.length ≤ n) :
    (transfersM ds acc).steps ≤ 3*n^2 + 2*n + 1 := by
  calc
    _ ≤ loop n (loop n 1 + n) := by
      apply cells_le hd
      intro d _
      simp only [filterM,cells_const]
      exact Nat.add_le_add (loop_mono hc le_rfl) ((List.length_filterMap_le _ _).trans hc)
    _ = _ := by unfold loop; ring

private def donorM (xs : Sites) :=
  filterM xs fun a => if a.2.mobileHydrogenDonor then some a.1 else none

private def acceptorM (xs : Sites) :=
  filterM xs fun a => if a.2.mobileHydrogenAcceptor then some a.1 else none

private def tautomerM (m : RawMolecule) (xs : Sites) : Meter TautomerNormalization :=
  ((donorM xs).both (acceptorM xs) Prod.mk).next fun da =>
    (transfersM da.1 da.2).localOp fun ts => ⟨m,da.1,da.2,ts⟩

private theorem tautomerM_out (m : RawMolecule) :
    (tautomerM m (enumerate m.atoms)).out = tautomerNormalize m := by
  simp only [tautomerM,Meter.next,Meter.localOp,Meter.both,transfersM_out]
  rfl

private theorem tautomerM_steps (m : RawMolecule) (xs : Sites) (n : ℕ) (ha : xs.length ≤ n) :
    (tautomerM m xs).steps ≤ 3*n^2 + 6*n + 6 := by
  have hd : (donorM xs).out.length ≤ n := (List.length_filterMap_le _ _).trans ha
  have hc : (acceptorM xs).out.length ≤ n := (List.length_filterMap_le _ _).trans ha
  have w := transfersM_steps _ _ n hd hc
  simp only [tautomerM,Meter.next,Meter.localOp,Meter.both]
  have d : (donorM xs).steps = loop xs.length 1 := cells_const xs 1
  have a : (acceptorM xs).steps = loop xs.length 1 := cells_const xs 1
  rw [d,a,loop]
  omega

def bundleM (m : RawMolecule) : Meter ChemistryNormalizationResult :=
  (normalizeM m).next fun g =>
    (indexedM g).next fun xs =>
      (resonanceM g).both ((stereoM g xs).both (tautomerM g xs) Prod.mk) fun r st =>
        { parsed := g, graph := g.toMoleculeGraph, valenceOK := g.ValenceOK,
          aromaticCycles := [], resonance := r, stereobonds := st.1, tautomer := st.2 }

theorem bundleM_out (m : RawMolecule) : (bundleM m).out = normalizeRawMolecule m := by
  simp only [bundleM,indexedM,Meter.next,Meter.both,resonanceM_out,tautomerM_out]
  rfl

def bundleCost (n : ℕ) := 7*n^2 + 24*n + 23

theorem bundleM_steps (m : RawMolecule) (n : ℕ) (ha : m.atoms.length ≤ n)
    (hb : m.bonds.length ≤ n) :
    (bundleM m).steps ≤ bundleCost n := by
  have h := normalizeM_steps m n ha hb
  let g := (normalizeM m).out
  have a : g.atoms.length ≤ n := ha
  have b : g.bonds.length ≤ n := (normalized_sizes m).2.le.trans hb
  have l : (indexedM g).out.length ≤ n := (index_length _ 0).le.trans a
  have e : (indexedM g).steps ≤ loop n 1 := (cells_const g.atoms 1).le.trans (loop_mono a le_rfl)
  have r := resonanceM_steps g n a b
  have s := stereoM_steps g _ n l b
  have t := tautomerM_steps g _ n l
  simp only [bundleM,Meter.next,Meter.both]
  calc
    _ ≤ loop n (2*n+3) + 1 + (loop n 1 + (2*n^2 + 6*n + 5 +
          (6*n+5 + (3*n^2 + 6*n + 6) + 1) + 1) + 1) + 1 := by
      exact Nat.add_le_add_right (Nat.add_le_add h (Nat.add_le_add_right
        (Nat.add_le_add e (Nat.add_le_add_right (Nat.add_le_add r
          (Nat.add_le_add_right (Nat.add_le_add s t) _)) _)) _)) _
    _ = _ := by unfold loop bundleCost; ring

private theorem output_lower {A B : Type} (xs : List A) (f : A → Meter (List B))
    (hf : ∀ x, 2 * (f x).out.length ≤ (f x).steps) :
    3 * (concatMap xs f).out.length ≤ (concatMap xs f).steps := by
  simp only [concatMap,cells]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := hf x
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    omega

private theorem transfersM_lower (ds acc : List ℕ) :
    3 * (transfersM ds acc).out.length ≤ (transfersM ds acc).steps := by
  apply output_lower
  intro d
  simp only [filterM,cells_const,loop]
  exact le_trans (Nat.mul_le_mul_left _ (List.length_filterMap_le _ _)) (by omega)

/-- Each emitted move requires one acceptor visit, one local test and
one copy into the concatenated result in this eager implementation. -/
theorem bundleM_lower_three (m : RawMolecule) :
    3 * (normalizeRawMolecule m).tautomer.moves.length ≤ (bundleM m).steps := by
  rw [← bundleM_out]
  have h := transfersM_lower (donorM (indexedM (normalizeM m).out).out).out
    (acceptorM (indexedM (normalizeM m).out).out).out
  simp only [bundleM,Meter.next,Meter.both,tautomerM,Meter.localOp]
  omega

theorem bundleM_lower (m : RawMolecule) :
    (normalizeRawMolecule m).tautomer.moves.length ≤ (bundleM m).steps := by
  have := bundleM_lower_three m
  omega

assert_kernel_only bundleM_lower_three
assert_kernel_only bundleM_lower
assert_kernel_only resonanceM_out
assert_kernel_only resonanceM_steps
assert_kernel_only bundleM_out
assert_kernel_only bundleM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
