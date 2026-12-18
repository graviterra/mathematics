import TetraStereo.Combinatorics.GeoFace

/-! Oriented ten-site facets and access to the lift table. -/
namespace Zakharov.Face
open Prepared

structure Facet where
  A : ℕ
  AB : ℕ
  BA : ℕ
  B : ℕ
  AC : ℕ
  O : ℕ
  BC : ℕ
  CA : ℕ
  CB : ℕ
  C : ℕ

namespace Facet
def read (k : ℕ) : Facet :=
  ⟨digit k 0, digit k 1, digit k 2, digit k 3, digit k 4, digit k 5, digit k 6,
   digit k 7, digit k 8, digit k 9⟩

def code (f : Facet) :=
  f.A+5*(f.AB+5*(f.BA+5*(f.B+5*(f.AC+5*(f.O+5*(f.BC+5*(f.CA+5*(f.CB+5*f.C))))))))

def edge (f : Facet) : Side := ⟨f.A,f.AB,f.BA,f.B⟩
def x (f : Facet) := 5*f.AC+f.CA
def y (f : Facet) := 5*f.BC+f.CB
def mass (f : Facet) := f.A+f.AB+f.BA+f.B+f.AC+f.O+f.BC+f.CA+f.CB+f.C

def tests (f : Facet) : Bool :=
  long f.A f.AB f.BA f.B && long f.A f.AC f.CA f.C && long f.B f.BC f.CB f.C &&
  center f.AB f.CB f.O && center f.BA f.CA f.O && center f.AC f.BC f.O

def rotate (f : Facet) : Facet :=
  ⟨f.B,f.BC,f.CB,f.C,f.BA,f.O,f.CA,f.AB,f.AC,f.A⟩

def flip (f : Facet) : Facet :=
  ⟨f.B,f.BA,f.AB,f.A,f.BC,f.O,f.AC,f.CB,f.CA,f.C⟩

def orientations (f : Facet) :=
  [f, f.rotate, f.rotate.rotate, f.flip, f.flip.rotate, f.flip.rotate.rotate]

def mask (f : Facet) :=
  if f.mass == 19 then word19 (f.edge.key f.C) else word20 (f.edge.key f.C)

def checked (rs : List Prepared.Row) (f : Facet) : Bool :=
  !f.tests || (
    (f.mass == 19 || f.mass == 20) &&
    f.mask.testBit (pos f.x f.y f.O) &&
    f.orientations.any (fun g => (keys rs).contains g.code))

end Facet

def verifyInput (b : List Prepared.Row × List ℕ) : Bool :=
  b.2.all (fun k => (Facet.read k).checked b.1)

end Zakharov.Face
