import TetraStereo.Combinatorics.UniversalGermPoly
import TetraStereo.Combinatorics.UniversalPatchSign

/-! # A common positive interval for exact radical comparisons

Each rational sign test is constant just to the right of zero. A sign
combination inherits the smallest endpoint of its inputs. Tracking both
sign bits throughout preserves exact cancellations, even if one of the
comparison polynomials vanishes identically. The result is stability of
the Boolean tests themselves, with no assumptions on the radicands.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Germ

private structure Window where
  width : ℚ
  test : ℚ → Sign.Tag
  pos : 0 < width
  same : ∀ {x y : ℚ}, 0 < x → 0 < y → x ≤ width → y ≤ width → test x = test y

private def atom (p : P) : Window where
  width := gap p
  test x := Sign.rat (ev x p)
  pos := gap_pos p
  same := stable p

private def binary (f : Sign.Tag → Sign.Tag → Sign.Tag) (a b : Window) : Window where
  width := min a.width b.width
  test x := f (a.test x) (b.test x)
  pos := lt_min a.pos b.pos
  same := by
    intro x y hx hy u v
    rw [le_min_iff] at u v
    rw [a.same hx hy u.1 v.1, b.same hx hy u.2 v.2]

private def combine (a b d : Window) : Window where
  width := min a.width (min b.width d.width)
  test x := Sign.combine (a.test x) (b.test x) (d.test x)
  pos := lt_min a.pos (lt_min b.pos d.pos)
  same := by
    intro x y hx hy u v
    simp only [le_min_iff] at u v
    rw [a.same hx hy u.1 v.1, b.same hx hy u.2.1 v.2.1, d.same hx hy u.2.2 v.2.2]

private def term (a A : P) : Window :=
  binary (fun u v => Sign.prod u v.root) (atom a) (atom A)

private def lin (p q X : P) : Window :=
  combine (atom p) (term q X) (atom (sub (sq p) (mul (sq q) X)))

private def first (a A b B : P) : Window :=
  combine (term a A) (term b B) (atom (sub (mul (sq a) A) (mul (sq b) B)))

private theorem term_test (a A : P) (x : ℚ) :
    (term a A).test x = Sign.term (ev x a) (ev x A) := rfl

private theorem lin_test (p q X : P) (x : ℚ) :
    (lin p q X).test x = Sign.lin (ev x p) (ev x q) (ev x X) := by
  simp only [lin,combine,atom,term_test,ev_sub,ev_sq,ev_mul,Sign.lin]

private theorem first_test (a A b B : P) (x : ℚ) :
    (first a A b B).test x = Sign.first (ev x a) (ev x A) (ev x b) (ev x B) := by
  simp only [first,combine,atom,term_test,ev_sub,ev_sq,ev_mul,Sign.first]

private def crossTest (u s : Window) (p q X J L K : P) : Window :=
  combine (lin L K X)
    (binary (fun v w => Sign.prod (Sign.prod (Sign.rat 2) v) w) s u)
    (lin (sub (add (sq L) (mul (sq K) X)) (mul (mul (const 4) J) p))
      (sub (mul (mul (const 2) L) K) (mul (mul (const 4) J) q)) X)

private theorem cross_test (u s : Window) (p q X J L K : P) (x : ℚ) :
    (crossTest u s p q X J L K).test x =
    Sign.cross (u.test x) (s.test x) (ev x p) (ev x q) (ev x X) (ev x J) (ev x L) (ev x K) := by
  simp only [crossTest,combine,binary,lin_test,ev_sub,ev_add,ev_mul,ev_sq,ev_const,Sign.cross]

private def calcTest (u s : Window) (p q X J c E F : P) : Window :=
  combine (combine u s (lin (sub p J) q X))
    (binary (fun v w => Sign.prod v w.root) (atom c) (lin E F X))
    (crossTest u s p q X J (sub (add p J) (mul (sq c) E)) (sub q (mul (sq c) F)))

private theorem calc_test (u s : Window) (p q X J c E F : P) (x : ℚ) :
    (calcTest u s p q X J c E F).test x =
    Sign.calculate (u.test x) (s.test x) (ev x p) (ev x q) (ev x X) (ev x J)
      (ev x c) (ev x E) (ev x F) := by
  simp only [calcTest,combine,binary,atom,lin_test,cross_test,ev_sub,ev_add,ev_mul,ev_sq,
    Sign.calculate]

private def readTest (a A b B c E F d D : P) : Window :=
  calcTest (first a A b B) (term d D) (add (mul (sq a) A) (mul (sq b) B))
    (mul (mul (const 2) a) b) (mul A B) (mul (sq d) D) c E F

private theorem read_test (a A b B c E F d D : P) (x : ℚ) :
    ((readTest a A b B c E F d D).test x).up =
    Sign.nonneg (ev x a) (ev x A) (ev x b) (ev x B) (ev x c)
      (ev x E) (ev x F) (ev x d) (ev x D) := by
  simp only [readTest,calc_test,first_test,term_test,ev_add,ev_mul,ev_sq,ev_const,Sign.nonneg]

def validGap (A B E F : P) : ℚ := (lin E F (mul A B)).width

def readGap (a A b B c E F d D : P) : ℚ := (readTest a A b B c E F d D).width

theorem validGap_pos (A B E F : P) : 0 < validGap A B E F :=
  (lin E F (mul A B)).pos

theorem readGap_pos (a A b B c E F d D : P) : 0 < readGap a A b B c E F d D :=
  (readTest a A b B c E F d D).pos

theorem valid_stable (A B E F : P) {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (u : x ≤ validGap A B E F) (v : y ≤ validGap A B E F) :
    Sign.valid (ev x A) (ev x B) (ev x E) (ev x F) =
    Sign.valid (ev y A) (ev y B) (ev y E) (ev y F) := by
  have same := (lin E F (mul A B)).same hx hy u v
  rw [lin_test,lin_test,ev_mul,ev_mul] at same
  exact congrArg Sign.Tag.up same

theorem read_stable (a A b B c E F d D : P) {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (u : x ≤ readGap a A b B c E F d D) (v : y ≤ readGap a A b B c E F d D) :
    Sign.nonneg (ev x a) (ev x A) (ev x b) (ev x B) (ev x c)
      (ev x E) (ev x F) (ev x d) (ev x D) =
    Sign.nonneg (ev y a) (ev y A) (ev y b) (ev y B) (ev y c)
      (ev y E) (ev y F) (ev y d) (ev y D) := by
  rw [← read_test,← read_test]
  exact congrArg Sign.Tag.up ((readTest a A b B c E F d D).same hx hy u v)

assert_kernel_only validGap_pos
assert_kernel_only readGap_pos
assert_kernel_only valid_stable
assert_kernel_only read_stable
end TetraStereo.Combinatorics.Universal.Patch.Germ
