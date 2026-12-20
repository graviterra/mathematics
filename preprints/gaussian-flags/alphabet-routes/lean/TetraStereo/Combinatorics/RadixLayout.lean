import TetraStereo.Combinatorics.RadixAgreement
import TetraStereo.Combinatorics.AlphabetPlacementCodes

/-! # Unpadded placements on arbitrary mixed finite alphabets

Use one reference alphabet per block. Every requested copy uses the
actual product of its individual binary carriers, without extra bits.
The same layout works for all words in the common set and all readings.
-/
namespace Graviterra.Radix
open Filter Topology Fintype Equiv AlphabetPlacement SignedOrbit
open scoped Classical
noncomputable section
variable {c : Clock} {d : ℕ} {q : Fin d → ℕ}

section
variable {A : Fin d → Type} [∀ i, Fintype (A i)]
  (v : ∀ i, Option (Fin (q i)) → View c (A i)) (k : ℕ)

abbrev left (i : Fin d) := (v i none).bits k
abbrev right (j : Index q) := (v j.1 (some j.2)).bits k

def wire (j : Index q) : left v k j.1 ≃ right v k j :=
  (v j.1 none).route (v j.1 (some j.2)) k 1

def layout (hd : 0 < d) (hq : ∀ i, 0 < q i) :
    Layout q (left v k) (right v k) (wire v k) :=
  (realize hd hq (A := left v k) (B := right v k) (fun i => c.width k (card (A i)))
    (fun i => (v i none).size k) (wire v k)).some

theorem copy (P : Layout q (left v k) (right v k) (wire v k))
    (j : Index q) (x : World) (w : c.Words (A j.1) k)
    (hw : w ∈ View.common (v j.1) k)
    (hx : P.left j.1 (restrict (P.src j.1) x) = (v j.1 none).encode k w) :
    P.right j (restrict (P.dst j) ((P.g j).val x)) = (v j.1 (some j.2)).encode k w := by
  rw [P.apply_word,hx]
  exact View.commute (v j.1) hw none (some j.2) 1

end

def factors (c : Clock) (f : Format) : View c f.space :=
  letI : ∀ i, Nonempty (Fin (f.radix i)) := fun i => ⟨⟨0,f.pos i⟩⟩
  c.product (fun i => Fin (f.radix i))

def presentations (c : Clock) (D : Diagram q) (i : Fin d) (j : Option (Fin (q i))) :
    View c (D.format i none).space :=
  (factors c (D.format i j)).pull (D.moveAll i j)

theorem reads (D : Diagram q) (i : Fin d) (j : Option (Fin (q i))) (k : ℕ)
    (w : c.Words (D.format i none).space k) (l : Fin (D.format i j).arity) :
    ((presentations c D i j).encode k w) l =
      c.send (Fin ((D.format i j).radix l)) k (fun a => D.moveAll i j (w a) l) := rfl

theorem valid_fraction (c : Clock) (D : Diagram q) (i : Fin d) (j : Option (Fin (q i))) :
    Tendsto (fun k => ((View.common (presentations c D i) k).card : ℝ) /
      card ((presentations c D i j).bits k)) atTop (𝓝 1) := by
  letI : Nonempty (D.format i none).space := ⟨fun l => ⟨0,(D.format i none).pos l⟩⟩
  exact View.fraction _ j

#print axioms layout
#print axioms copy
#print axioms presentations
#print axioms reads
#print axioms valid_fraction
end
end Graviterra.Radix
