import TetraStereo.Combinatorics.PitRules

/-! The seven counts below the apex suffice for a lookup in the original
face table. Each proposed index is checked by the kernel. -/
namespace Zakharov.Family.Pit
open Face Track
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 8000

def shadow (x : Track) : Facet :=
  ⟨x.d.toNat,x.g.toNat,0,0,x.c.toNat,x.f.toNat,x.h.toNat,x.b.toNat,x.e.toNat,x.a.toNat⟩

def upper : Fin 8 → LiftZ.Q :=
  ![(4,4,1,1),(4,4,1,2),(4,4,0,2),(4,3,1,2),(4,2,2,2),(3,4,1,2),(3,3,2,2),(2,4,2,2)]

def item (j : Fin 8) (a : Fin 4) (b c : Fin 5) : Track :=
  let (e,f,g,h) := upper j
  let A : ℤ := a.val+1
  ⟨A,b.val,c.val,19-A-b.val-c.val-e-f-g-h,0,e,f,g,h⟩

theorem chosen (x : Track) (hx : x.Good) (pos : 0 < x.a) :
    ∃ j a b c, x = item j a b c := by
  obtain ⟨tz,tot,lo,hi,tip,_,bn,cn,_,gn,ap,bp,cp,ep,fp,gp,_,_,_,_,_,rigid,_⟩ := hx
  unfold Track.mass at tot
  have pick : ∃ j, upper j = (x.e,x.f,x.g,x.h) := by
    by_cases eq : x.mid = 9
    · obtain ⟨e,f,g⟩ := rigid eq
      by_cases hh : x.h = 1
      · exact ⟨0,by rw [e,f,g,hh]; rfl⟩
      · have ht : x.h = 2 := by omega
        exact ⟨1,by rw [e,f,g,ht]; rfl⟩
    · have ht : x.h = 2 ∧ x.mid = 8 := by omega
      change x.h = 2 ∧ x.e+x.f+x.g = 8 at ht
      have u : x.e = 4 ∨ x.e = 3 ∨ x.e = 2 := by omega
      rcases u with u|u|u
      · have v : x.f = 4 ∨ x.f = 3 ∨ x.f = 2 := by omega
        rcases v with v|v|v
        · exact ⟨2,by rw [u,v,show x.g=0 by omega,ht.1]; rfl⟩
        · exact ⟨3,by rw [u,v,show x.g=1 by omega,ht.1]; rfl⟩
        · exact ⟨4,by rw [u,v,show x.g=2 by omega,ht.1]; rfl⟩
      · have v : x.f = 4 ∨ x.f = 3 := by omega
        rcases v with v|v
        · exact ⟨5,by rw [u,v,show x.g=1 by omega,ht.1]; rfl⟩
        · exact ⟨6,by rw [u,v,show x.g=2 by omega,ht.1]; rfl⟩
      · exact ⟨7,by rw [u,show x.f=4 by omega,show x.g=2 by omega,ht.1]; rfl⟩
  obtain ⟨j,hj⟩ := pick
  rcases x with ⟨A,B,C,D,T,E,F,G,H⟩
  change A+B+C+D+T+(E+F+G)+H = 19 at tot
  change 0 < A at pos
  change A ≤ 4 at ap
  change 0 ≤ B at bn
  change 0 ≤ C at cn
  change B ≤ 4 at bp
  change C ≤ 4 at cp
  change T = 0 at tz
  change upper j = (E,F,G,H) at hj
  refine ⟨j,⟨(A-1).toNat,by omega⟩,⟨B.toNat,by omega⟩,⟨C.toNat,by omega⟩,?_⟩
  unfold item
  rw [hj]
  clear * - tot tz pos bn cn
  have va : ((A-1).toNat : ℤ)+1=A := by omega
  have vb : (B.toNat : ℤ)=B := Int.toNat_of_nonneg bn
  have vc : (C.toNat : ℤ)=C := Int.toNat_of_nonneg cn
  have vd : D = 19-A-B-C-E-F-G-H := by omega
  simp only [va,vb,vc,vd,tz]

assert_kernel_only chosen
end Zakharov.Family.Pit
