import TetraStereo.Combinatorics.UniversalMolWorkExpandRows
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Eager arithmetic RAM for one hydrogen expansion step

All tables are lists. Reading or replacing entry i costs i+1, even on
an early end. Atom metadata and the default valence table (at most three
entries for any element) are fixed templates. Atom count is read by a
full list traversal. The two index ranges, local maps, prefix copies,
incidence scans, predecessor fallback and bond splice are charged here
or at their caller. The splice searches stop at first match but pay for
an eager fallback. Both searches run if provenance is absent.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Hydrogen
open OneCenter OneCenter.RawMolecule HexagonCage.Runtime

private def hitM (afterHit : Bool) (p : RawBond → Bool) (extra : List RawBond) :
    List RawBond → Meter (Option (List RawBond))
  | [] => unitOp none
  | b :: bs =>
    (unitOp (p b)).next fun hit =>
      if hit then
        if afterHit then
          (HexagonCage.Runtime.append (unitOp extra) (unitOp bs)).localOp (fun r => some (b :: r))
        else
          (HexagonCage.Runtime.append (unitOp extra) (unitOp (b :: bs))).localOp some
      else (hitM afterHit p extra bs).localOp fun r => r.map (b :: ·)

private theorem hit_out (a : Bool) (p : RawBond → Bool) (es bs : List RawBond) :
    (hitM a p es bs).out =
      if a then insertAfterFirst p es bs else insertBeforeFirst p es bs := by
  induction bs with
  | nil => cases a <;> rfl
  | cons b bs ih =>
    cases a <;> cases h : p b <;>
      simp [hitM,Meter.next,Meter.localOp,unitOp,HexagonCage.Runtime.append,h,
        insertAfterFirst,insertBeforeFirst,ih]

private theorem hit_steps (a : Bool) (p : RawBond → Bool) (es bs : List RawBond) :
    (hitM a p es bs).steps ≤ 3 * bs.length + es.length + 4 := by
  induction bs with
  | nil => simp [hitM,unitOp]
  | cons b bs ih =>
    simp only [hitM,Meter.next,unitOp,List.length_cons]
    split
    · split <;> simp only [Meter.localOp,HexagonCage.Runtime.append] <;> omega
    · simp only [Meter.localOp]; omega

private def spliceM (pred : Option (Option ℕ)) (bs : List RawBond) (i : ℕ) (es : List RawBond) :=
  (unitOp es.isEmpty).next fun empty =>
    if empty then unitOp bs
    else
      let last := HexagonCage.Runtime.append (unitOp bs) (unitOp es)
      match pred with
      | none =>
        (hitM true (fun b => b.target == i) es bs).both
          ((hitM false (fun b => b.source == i) es bs).both last Option.getD) Option.getD
      | some none =>
        (hitM false (fun b => b.source == i || b.target == i) es bs).both last Option.getD
      | some (some parent) =>
        (hitM true (fun b => b.source == parent && b.target == i) es bs).both last Option.getD

private theorem splice_out (pred : Option (Option ℕ)) (bs : List RawBond) (i : ℕ)
    (es : List RawBond) :
    (spliceM pred bs i es).out = spliceHydrogenBondsWithPredecessor pred bs i es := by
  rcases pred with _ | (_ | parent) <;> cases h : es.isEmpty <;>
    simp [spliceM,h,Meter.next,Meter.both,unitOp,HexagonCage.Runtime.append,hit_out,
      spliceHydrogenBondsWithPredecessor,spliceHydrogenBonds]
  cases insertAfterFirst (fun b => b.target == i) es bs <;>
    cases insertBeforeFirst (fun b => b.source == i) es bs <;> rfl

private theorem splice_steps (pred : Option (Option ℕ)) (bs : List RawBond) (i : ℕ)
    (es : List RawBond) :
    (spliceM pred bs i es).steps ≤ 7 * bs.length + 2 * es.length + 15 := by
  simp only [spliceM,Meter.next,unitOp]
  split
  · simp only; omega
  have h₁ := hit_steps true (fun b => b.target == i) es bs
  have h₂ := hit_steps false (fun b => b.source == i) es bs
  have h₃ := hit_steps false (fun b => b.source == i || b.target == i) es bs
  rcases pred with _ | (_ | parent)
  · simp only [Meter.both,HexagonCage.Runtime.append]; omega
  · simp only [Meter.both,HexagonCage.Runtime.append]; omega
  have h₄ := hit_steps true (fun b => b.source == parent && b.target == i) es bs
  simp only [Meter.both,HexagonCage.Runtime.append]; omega

private def countM (m : RawMolecule) (i : ℕ) : Meter ℕ :=
  (Meter.mk (m.atomAt? i) (i+1)).both
    (Meter.mk (m.incidentBondOrderSum i) (cells m.bonds (fun _ => 1))) fun spec used =>
      match spec with
      | none => 0
      | some a =>
        match a.explicitHydrogens? with
        | some k => k
        | none =>
          match (defaultValences a).find? fun v => used ≤ v with
          | some v => v - used
          | none => 0

private theorem count_out (m : RawMolecule) (i : ℕ) :
    (countM m i).out = m.hydrogenCountAt i := rfl

private def predM (m : RawMolecule) (i : ℕ) :=
  (Meter.mk m.introductionPredecessors[i]? (i+1)).both
    (forAny m.bonds fun b => unitOp (b.target == i)) fun p fallback =>
      (p,match p with | some x => x.isSome | none => fallback)

private theorem pred_out (m : RawMolecule) (i : ℕ) :
    (predM m i).out = (m.introductionPredecessors[i]?,m.hydrogenHasPreceding i) := rfl

private def ordersM (orders : List (List ℕ)) (i : ℕ) (prev : Bool) (ids : List ℕ) :=
  let row := (Meter.mk (orders.getD i []) (i+1)).next fun old =>
    -- Charge one copy of the new block, even if the old row is empty.
    Meter.mk (insertHydrogenInOrder old prev ids) (ids.length+1)
  let updated := row.next fun r => Meter.mk (orders.set i r) (i+1)
  HexagonCage.Runtime.append updated (emit ids fun _ => unitOp [i])

private theorem orders_steps (orders : List (List ℕ)) (i : ℕ) (prev : Bool) (ids : List ℕ) :
    (ordersM orders i prev ids).steps =
      2*i + 3*ids.length + orders.length + 7 := by
  simp only [ordersM,HexagonCage.Runtime.append,Meter.next,emit,unitOp,cells_const,
    List.length_set,loop]
  omega

private def idsM (s : HydrogenExpansionState) (k : ℕ) :=
  (Meter.mk s.1.length (s.1.length + 1)).next fun base =>
    (Meter.mk (List.range k) (loop k 1)).next fun offsets =>
      emit offsets fun j => unitOp (base + j)

private def growM (m : RawMolecule) (s : HydrogenExpansionState) (i k : ℕ) :=
  (idsM s k).next fun ids =>
    (predM m i).next fun pr =>
      let atoms := HexagonCage.Runtime.append (unitOp s.1)
        (Meter.mk (List.replicate k (AtomSpec.aliphatic Element.H)) (loop k 1))
      let es := (emit ids fun j => unitOp (⟨i,j,.single⟩ : RawBond)).next
        (spliceM pr.1 s.2.1 i)
      atoms.both (es.both (ordersM s.2.2 i pr.2 ids) Prod.mk) Prod.mk

def stepM (m : RawMolecule) (s : HydrogenExpansionState) (i : ℕ) :=
  (countM m i).next fun k => if k == 0 then unitOp s else growM m s i k

theorem step_out (m : RawMolecule) (s : HydrogenExpansionState) (i : ℕ) :
    (stepM m s i).out = withExplicitHydrogensStep m s i := by
  simp only [stepM, count_out, withExplicitHydrogensStep, Meter.next]
  split
  · rfl
  simp only [growM,Meter.next,Meter.both,pred_out,splice_out]
  rfl

private theorem grow_steps (m : RawMolecule) (s : HydrogenExpansionState) (i k : ℕ) :
    (growM m s i k).steps ≤
    2*s.1.length + 7*s.2.1.length + s.2.2.length + 3*i + 2*m.bonds.length + 13*k + 40 := by
  have hs := splice_steps m.introductionPredecessors[i]? s.2.1 i
    (((List.range k).map (s.1.length + ·)).map fun j => (⟨i,j,.single⟩ : RawBond))
  simp only [List.length_map,List.length_range] at hs
  simp only [growM,Meter.next,Meter.both,idsM,HexagonCage.Runtime.append,orders_steps,
    predM,forAny,emit,unitOp,cells_const,loop,List.length_range,List.length_map]
  omega

theorem step_steps (m : RawMolecule) (s : HydrogenExpansionState) (i : ℕ) :
    (stepM m s i).steps ≤
    2*s.1.length + 7*s.2.1.length + s.2.2.length + 4*i + 4*m.bonds.length +
      13*m.hydrogenCountAt i + 44 := by
  have h := grow_steps m s i (m.hydrogenCountAt i)
  have eq : (countM m i).steps = i + 2*m.bonds.length + 3 := by
    simp only [countM,Meter.both,cells_const,loop]; omega
  simp only [stepM,Meter.next,count_out,eq]
  split
  · simp only [unitOp]; omega
  omega

assert_kernel_only step_out
assert_kernel_only step_steps

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Hydrogen
