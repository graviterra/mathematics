import TetraStereo.Combinatorics.GeoActualFilterCount

/-!
# Two obstructions at nineteen labels

The letters a through n denote the fourteen weights in the order
of the supplied site lists. In model 2 all but one of the ten slots
in an eight-site plane must be used. The omitted slot cannot give
both required congruences. In model 9 the first moment in another
plane is forced to be one modulo three.
-/
namespace Zakharov.Family.ModelFilter

private theorem slack {c f g h j l A B C D E F P : ℤ}
    (hc : c ≤ 2) (hf : f ≤ 2) (hg : g ≤ 2) (hh : h ≤ 2) (hj : j ≤ 2) (hl : l ≤ 2)
    (ha : A ≤ 4) (hb : B ≤ 4) (hi : C ≤ 4) (hn : D ≤ 4) (hk : E ≤ 4) (hm : F ≤ 4)
    (hp : P ≤ 9)
    (eq : c+2*f+g+2*h+j+l+A+B+C+D+E+F+2*P=57) :
    P=9 ∧ f=2 ∧ h=2 ∧ 11≤A+E+g+c ∧ 11≤B+C+g+c ∧
    11≤C+D+l+j ∧ 11≤E+F+l+j := by
  omega

private theorem missing {a d g i k l m n : ℤ}
    (ha : a ≤ 1) (hd : d ≤ 1) (hg : g ≤ 2) (hi : i ≤ 1)
    (hk : k ≤ 1) (hl : l ≤ 2) (hm : m ≤ 1) (hn : n ≤ 1)
    (nine : a+d+g+i+k+l+m+n=9)
    (mx : 3 ∣ g+2*i+2*k+3*l+4*m+4*n) (my : 3 ∣ -a+k+l+m+2*n) :
    False := by
  have x : g+2*i+2*k+3*l+4*m+4*n = 18 := by omega
  omega

theorem two {a b c d e f g h i j k l m n : ℤ}
    (total : a+b+c+d+e+f+g+h+i+j+k+l+m+n=19)
    (hc : c ≤ 2) (hf : f ≤ 2) (hg : g ≤ 2) (hh : h ≤ 2) (hj : j ≤ 2) (hl : l ≤ 2)
    (r14 : a+c+e ≤ 4) (r17 : b+c+d ≤ 4) (r18 : b+f+i ≤ 4)
    (r19 : b+j+n ≤ 4) (r22 : e+h+k ≤ 4) (r23 : e+j+m ≤ 4)
    (r30 : a+d+g+i+k+l+m+n ≤ 9)
    (r15 : a+g+k ≤ 4) (r20 : d+g+i ≤ 4) (r24 : i+l+n ≤ 4) (r25 : k+l+m ≤ 4)
    (mx : a+d+g+i+k+l+m+n = 9 → 3 ∣ g+2*i+2*k+3*l+4*m+4*n)
    (my : a+d+g+i+k+l+m+n = 9 → 3 ∣ -a+k+l+m+2*n) :
    False := by
  obtain ⟨nine,f2,h2,h1,h3,h4,h5⟩ :=
    slack hc hf hg hh hj hl r14 r17 r18 r19 r22 r23 r30 (by linear_combination 3 * total)
  have ce : 3 ≤ c+e := by omega
  have cb : 3 ≤ c+b := by omega
  have jb : 3 ≤ j+b := by omega
  have je : 3 ≤ j+e := by omega
  exact missing (by omega) (by omega) hg (by omega) (by omega) hl (by omega)
    (by omega) nine (mx nine) (my nine)

theorem nine {a b c d e f g h i j k l m n : ℤ}
    (total : a+b+c+d+e+f+g+h+i+j+k+l+m+n=19)
    (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hc : c ≤ 2) (he : e ≤ 2) (hl : l ≤ 2) (hm : m ≤ 2)
    (r16 : b+d+f+g ≤ 4) (r18 : h+i+j+k ≤ 4)
    (r19 : a+b+c+h+i+j+k+n ≤ 9)
    (r20 : a+b+d+f+g+h+l+n ≤ 9)
    (mx : a+b+c+h+i+j+k+n=9 → 3 ∣ b+c+2*h+2*i+2*j+2*k+3*n) :
    False := by
  have eq : a+b+c+h+i+j+k+n = 9 := by omega
  have div := mx eq
  omega

assert_kernel_only two
assert_kernel_only nine
end Zakharov.Family.ModelFilter
