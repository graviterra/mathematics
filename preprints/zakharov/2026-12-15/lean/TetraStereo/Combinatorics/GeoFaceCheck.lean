import TetraStereo.Combinatorics.GeoFaceFast
import TetraStereo.Combinatorics.GeoFaceData
import TetraStereo.Combinatorics.Facets

namespace Zakharov.Face
open Prepared

def preparation (r : Prepared.Row) :=
  let edge := fun e => fastSmall e r.apex ||| large r.mass r.apex e
  covers r.graph (2*(43-r.mass-r.apex)) (edge (sideAB r.key))
    (edge (sideBC r.key)) (edge (sideCA r.key))

def population (k : ℕ) := ((List.range 10).map (digit k)).sum

def keys (rs : List Prepared.Row) := (rs.map (·.key)).eraseDups

def layout (rs : List Prepared.Row) :=
  (keys rs).all fun k =>
    (List.range 5).all fun a =>
      rs.any fun r => r.key == k && r.mass == population k && r.apex == a

def batch (rs : List Prepared.Row) := layout rs && rs.all preparation

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
theorem ok0 : batch part0 = true := by decide +kernel
theorem ok1 : batch part1 = true := by decide +kernel
theorem ok2 : batch part2 = true := by decide +kernel
theorem ok3 : batch part3 = true := by decide +kernel
theorem ok4 : batch part4 = true := by decide +kernel
theorem ok5 : batch part5 = true := by decide +kernel
theorem ok6 : batch part6 = true := by decide +kernel
theorem ok7 : batch part7 = true := by decide +kernel
theorem ok8 : batch part8 = true := by decide +kernel
theorem ok9 : batch part9 = true := by decide +kernel
end Zakharov.Face
