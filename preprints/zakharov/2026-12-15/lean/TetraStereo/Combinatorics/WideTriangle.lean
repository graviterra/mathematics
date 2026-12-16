import TetraStereo.Combinatorics.WideGain
import TetraStereo.Combinatorics.WideEdges
import TetraStereo.Combinatorics.GeoPlane

/-! # A three-patch reduction for any doubled triangle image -/
namespace Zakharov.Family
open Plane
open scoped Classical
variable {d n : ℕ}

def Gain (f : Family d n) (b : Fin 2 → Row (Fin n)) (I : Support (Fin n)) :=
  ∃ r, f.data I r ∧ ¬ Generated (fun i l => b l i) I r

theorem triangle_cover (f : Family d n) (b : Fin 2 → Row (Fin n))
    {x y : Row (Fin n)} (fr : Frame (b 0) (b 1) x y) (h : Triangle x y)
    (hm : Midpoints x y) :
    ∃ S : Fin 3 → Support (Fin n), (∀ j, f.Gain b (S j)) ∧
      ∀ w : Comparison (Fin n), (∀ l, w.agrees (b l)) → ∃ j, w.On (S j) := by
  let A := fun i => y i = 0
  let B := fun i => x i = 0
  let C := fun i => x i + y i = 2
  obtain ⟨i,ix,iy⟩ := h.2.1
  obtain ⟨j,jx,jy⟩ := h.2.2.1
  obtain ⟨t,tx,ty⟩ := h.2.2.2
  have form (l : Fin 2) : Form x y (b l) := by
    fin_cases l
    · exact fr.xform
    · exact fr.yform
  have a (ha : Mid x y 1 0) : f.Gain b A := by
    obtain ⟨u,ux,uy⟩ := ha
    apply f.gain_line b A x _ ⟨i,u,j,iy,uy,jy,by omega,by omega⟩
    intro l
    obtain ⟨p,q,c,hf⟩ := form l
    exact ⟨p,c,fun z hz => by rw [hf,show y z = 0 from hz]; ring⟩
  have b' (hb : Mid x y 0 1) : f.Gain b B := by
    obtain ⟨u,ux,uy⟩ := hb
    apply f.gain_line b B y _ ⟨i,u,t,ix,ux,tx,by omega,by omega⟩
    intro l
    obtain ⟨p,q,c,hf⟩ := form l
    exact ⟨q,c,fun z hz => by rw [hf,show x z = 0 from hz]; ring⟩
  have c (hc : Mid x y 1 1) : f.Gain b C := by
    obtain ⟨u,ux,uy⟩ := hc
    apply f.gain_line b C x _
      ⟨t,u,j,by unfold C; omega,by unfold C; omega,by unfold C; omega,by omega,by omega⟩
    intro l
    obtain ⟨p,q,c,hf⟩ := form l
    refine ⟨p-q,c+2*q,fun z hz => ?_⟩
    unfold C at hz
    rw [hf,show y z = 2-x z by omega]
    ring
  have one : ∃ I, f.Gain b I := hm.1.elim (fun h => ⟨_,a h⟩) (fun h => ⟨_,b' h⟩)
  obtain ⟨I,hI⟩ := one
  let replace (U : Support (Fin n)) := if f.Gain b U then U else I
  have good (U : Support (Fin n)) : f.Gain b (replace U) := by
    unfold replace
    split
    · assumption
    · exact hI
  refine ⟨![replace A,replace B,replace C],?_,?_⟩
  · intro l
    fin_cases l
    · exact good _
    · exact good _
    · exact good _
  intro w hw
  have hx := fr.uform.agrees (hw 0) (hw 1)
  have hy := fr.vform.agrees (hw 0) (hw 1)
  rcases full_edge h hm hx hy with ⟨ha,he⟩|⟨hb,he⟩|⟨hc,he⟩
  · refine ⟨0,?_⟩
    change w.On (replace A)
    rwa [show replace A = A by exact if_pos (a ha)]
  · refine ⟨1,?_⟩
    change w.On (replace B)
    rwa [show replace B = B by exact if_pos (b' hb)]
  · refine ⟨2,?_⟩
    change w.On (replace C)
    rwa [show replace C = C by exact if_pos (c hc)]

assert_kernel_only triangle_cover
end Zakharov.Family
