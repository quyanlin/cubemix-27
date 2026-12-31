import Cube.Walk
import Mathlib.Algebra.Module.End
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Identities of operators for two, three, four and six faces

The calculations take place in the noncommutative algebra of real endomorphisms.
No commutation of adjacent faces is used.
-/
namespace Rubik
noncomputable section

abbrev Op (V : Type) [AddCommGroup V] [Module ℝ V] := Module.End ℝ V
abbrev Family (V : Type) [AddCommGroup V] [Module ℝ V] := Face → Op V

def t : ℝ := 9165 / 10000
def alpha : ℝ := (1 + 3*t) / 4
def rho : ℝ := (4*t - 1) / 3
def r : ℝ := 91635 / 100000
def w : ℝ := (1 + 3 * (901/1000)) / 4

theorem constants :
    0 < r ∧ r < t ∧ t < 11/12 ∧ 0 < alpha ∧ alpha < 15/16 ∧
    rho = 1333/1500 ∧ rho < 8/9 ∧ w = 3703/4000 := by
  norm_num [t,alpha,rho,r,w]

structure Pair where
  pos : Face
  neg : Face

def rl : Pair := ⟨0,1⟩
def ud : Pair := ⟨2,3⟩
def fb : Pair := ⟨4,5⟩

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def rotAvg (u : Op V) : Op V := (1/4 : ℝ) • (1 + u + u*u + u*(u*u))
def proj (U : Family V) : Family V := fun i => rotAvg (U i)
def mid (a b : Op V) : Op V := (1/2 : ℝ) • (a + b)
def diff (a b : Op V) : Op V := (1/2 : ℝ) • (a - b)
def axis (A : Family V) (i : Pair) := mid (A i.pos) (A i.neg)
def two (A : Family V) (f g : Face) := mid (A f) (A g)
def triple (A : Family V) (i : Pair) (f : Face) := mid (axis A i) (A f)
def four (A : Family V) (i j : Pair) := mid (axis A i) (axis A j)
def mean3 (x y z : Op V) := (1/3 : ℝ) • (x + y + z)
def six (A : Family V) := mean3 (axis A rl) (axis A ud) (axis A fb)
def unlazy (a : Op V) := (1/3 : ℝ) • ((4 : ℝ) • a - 1)
def step (U : Family V) := unlazy (six (proj U))

def defect (b : ℝ) (S : Op V) : Op V := b • S - S*S
def correction (x y : Op V) := (1/8 : ℝ) • ((x - x*x) + (y - y*y))
def test4 (A : Family V) (i j : Pair) :=
  defect alpha (four A i j) - correction (axis A i) (axis A j)

theorem rotAbsorb {u : Op V} (hu : u*(u*(u*u)) = 1) : u * rotAvg u = rotAvg u := by
  unfold rotAvg
  simp only [mul_smul_comm, mul_add, mul_one, hu]
  module

theorem rotIdem {u : Op V} (hu : u*(u*(u*u)) = 1) : rotAvg u * rotAvg u = rotAvg u := by
  have h := rotAbsorb hu
  conv => lhs; lhs; unfold rotAvg
  simp only [smul_mul_assoc, add_mul, one_mul, mul_assoc, h]
  module

theorem rotComm {u v : Op V} (hc : Commute u v) : Commute (rotAvg u) (rotAvg v) := by
  have c : Commute u (rotAvg v) := by
    exact ((((Commute.one_right u).add_right hc).add_right (hc.mul_right hc)).add_right
      (hc.mul_right (hc.mul_right hc))).smul_right _
  exact ((((Commute.one_left _).add_left c).add_left (c.mul_left c)).add_left
    (c.mul_left (c.mul_left c))).smul_left _

theorem from_step (U : Family V) :
    six (proj U) = (1/4 : ℝ) • (1 + (3 : ℝ) • step U) := by
  unfold step unlazy
  module

theorem two_to_three (A : Family V) (i : Pair) (f : Face) :
    triple A i f = mid (two A i.pos f) (two A i.neg f) := by
  unfold triple axis two mid
  module

theorem axis_variance {a b : Op V} (ha : a*a = a) (hb : b*b = b) :
    diff a b * diff a b = mid a b - mid a b * mid a b := by
  unfold mid diff
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, ha, hb]
  module

private theorem three_to_pair (x a b : Op V) (ha : a*a = a) (hb : b*b = b) :
    mid (defect alpha (mid x a)) (defect alpha (mid x b)) =
      defect alpha (mid x (mid a b)) - (1/4 : ℝ) • (mid a b - mid a b * mid a b) := by
  unfold mid defect
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, ha, hb]
  module

theorem three_to_four (A : Family V) (ha : ∀ i, A i * A i = A i) (i j : Pair) :
    test4 A i j =
      mid (mid (defect alpha (triple A i j.pos)) (defect alpha (triple A i j.neg)))
          (mid (defect alpha (triple A j i.pos)) (defect alpha (triple A j i.neg))) := by
  unfold test4 four triple axis
  rw [three_to_pair _ _ _ (ha _) (ha _), three_to_pair _ _ _ (ha _) (ha _)]
  rw [show mid (mid (A j.pos) (A j.neg)) (mid (A i.pos) (A i.neg)) =
          mid (mid (A i.pos) (A i.neg)) (mid (A j.pos) (A j.neg)) by
        exact congrArg ((1/2 : ℝ) • ·) (add_comm _ _)]
  unfold correction
  conv => rhs; unfold mid
  unfold mid
  module

private def pairTest (x y : Op V) := defect alpha (mid x y) - correction x y

private theorem total_test (x y z : Op V) :
    mean3 (pairTest x y) (pairTest x z) (pairTest y z) =
      (3/4 : ℝ) • defect t (mean3 x y z) := by
  unfold mean3 pairTest defect correction mid alpha
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  module

theorem four_to_six (A : Family V) :
    mean3 (test4 A rl ud) (test4 A rl fb) (test4 A ud fb) =
      (3/4 : ℝ) • defect t (six A) :=
  total_test (axis A rl) (axis A ud) (axis A fb)

theorem from_step_eigen (U : Family V) (x : V) (l : ℝ)
    (h : step U x = l • x) :
    six (proj U) x = ((1 + 3*l)/4) • x := by
  rw [from_step]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, h]
  module

theorem unlazy_eigen (A : Op V) (x : V) (s : ℝ) (h : A x = s • x) :
    unlazy A x = ((4*s-1)/3) • x := by
  simp only [unlazy, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, h]
  module

theorem defect_eigen (A : Op V) (x : V) (a s : ℝ) (h : A x = s • x) :
    defect a A x = (s*(a-s)) • x := by
  simp only [defect, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, h, map_smul]
  module

end
end Rubik
