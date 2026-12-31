import Cube.Geometry
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The group of reachable configurations, with moves acting on the left
-/
namespace Rubik

def quarter (f : Face) : Equiv.Perm Slot where
  toFun := turn f
  invFun := fun p => turn f (turn f (turn f p))
  left_inv := order_four f
  right_inv := order_four f

def moves : Subgroup (Equiv.Perm Slot) := Subgroup.closure (Set.range quarter)
abbrev G := ↥moves

def q (f : Face) : G := ⟨quarter f, Subgroup.subset_closure (Set.mem_range_self f)⟩

theorem q_four (f : Face) : q f * (q f * (q f * q f)) = 1 := by
  apply Subtype.ext
  exact Equiv.ext (order_four f)

theorem q_opposite (f : Face) : q f * q (opp f) = q (opp f) * q f := by
  apply Subtype.ext
  exact Equiv.ext (opposite_commute f)

theorem q_inverse (f : Face) : (q f)⁻¹ = q f * (q f * q f) :=
  inv_eq_of_mul_eq_one_right (q_four f)

theorem generated (p : G → Prop)
    (base : p 1) (gen : ∀ f, p (q f))
    (prod : ∀ x y, p x → p y → p (x * y))
    (invs : ∀ x, p x → p x⁻¹) (x : G) : p x := by
  rcases x with ⟨x,hx⟩
  apply Subgroup.closure_induction (k := Set.range quarter)
    (p := fun g h => p ⟨g,h⟩) _ base _ _ hx
  · rintro _ ⟨f,rfl⟩
    exact gen f
  · intro a b ha hb pa pb
    exact prod ⟨a,ha⟩ ⟨b,hb⟩ pa pb
  · intro a ha pa
    exact invs ⟨a,ha⟩ pa

/-- No formula for the cardinality of the cube group is needed. -/
noncomputable instance cubeFintype : Fintype G := by
  letI : Finite G := Finite.of_injective (fun x : G => (x.val : Slot → Slot))
    (fun {_ _} h => Subtype.ext (Equiv.ext (congrFun h)))
  exact Fintype.ofFinite _

noncomputable section

def score (x : G) : ℝ := (edgeScore (x.val home) : ℝ)

def total (b : Face → ℝ) : ℝ := b 0 + b 1 + b 2 + b 3 + b 4 + b 5

/-- The transitions coming from the three nonidentity rotations of a face. -/
def faceSum (f : Face) (u : G → ℝ) (x : G) : ℝ :=
  u (q f * x) + u (q f * (q f * x)) + u (q f * (q f * (q f * x)))

/-- The half-turn walk. Consecutive repeated faces are allowed. -/
def walk (u : G → ℝ) (x : G) : ℝ := total (fun f => faceSum f u x) / 18

theorem score_one : score 1 = 1 := by
  change (edgeScore home : ℝ) = 1
  rw [nonzero_score, Int.cast_one]

theorem score_faces (f : Face) (x : G) :
    faceSum f score x = ((three edgeScore f (x.val home)) : ℝ) := by
  simp only [three, Int.cast_add]
  rfl

theorem score_eigen (x : G) : walk score x = (8/9) * score x := by
  have h := congrArg (Int.cast : Int → ℝ)
    (score_sum (x.val home).1 (x.val home).2.1 (x.val home).2.2)
  change (eighteen edgeScore (x.val home) : ℝ) =
      ((16 * edgeScore (x.val home) : Int) : ℝ) at h
  simp only [walk, total, score_faces]
  simp only [eighteen, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h
  rw [h]
  unfold score
  ring

theorem score_nonzero : score ≠ 0 := by
  intro h
  have h1 := score_one
  rw [h] at h1
  exact zero_ne_one h1

theorem score_witness : ∃ u : G → ℝ, u ≠ 0 ∧ walk u = (8/9 : ℝ) • u :=
  ⟨score, score_nonzero, funext score_eigen⟩

/-- The only functions unchanged by all six quarter turns are constant. -/
theorem constant_of_invariant (u : G → ℝ)
    (h : ∀ (f : Face) (x : G), u (q f * x) = u x) :
    ∀ x : G, u x = u 1 := by
  have k (a : G) : ∀ x, u (a * x) = u x := by
    refine generated (fun g => ∀ x, u (g * x) = u x) ?_ h ?_ ?_ a
    · simp
    · intro a b ha hb x
      rw [mul_assoc, ha, hb]
    · intro a ha x
      simpa using (ha (a⁻¹ * x)).symm
  intro x
  simpa using k x 1

end
end Rubik
