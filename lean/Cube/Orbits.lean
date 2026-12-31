import Cube.Grid

/-!
# Reconstructing a run from column representatives

A different isometry may be used in each column. It must commute with
the filtered operator and transport the indicated subspace. There is
no requirement that a rounding procedure itself commute with isometries.
-/
namespace Rubik
noncomputable section

variable {V I J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : Op V} {Q : V → Prop}

structure Orbits (A : Op V) (Q : V → Prop) (I J : Type) where
  owner : I → J
  transport : I → Op V
  iso : ∀ i x, ‖transport i x‖ = ‖x‖
  commute : ∀ i, Matches (transport i) A A
  keep : ∀ i x, Q x → Q (transport i x)

namespace Orbits
variable (O : Orbits A Q I J)

def expand : (J → V) →ₗ[ℝ] (I → V) where
  toFun u i := O.transport i (u (O.owner i))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

theorem entry (u : J → V) (i : I) :
    O.expand u i = O.transport i (u (O.owner i)) := rfl

theorem expand_columns (u : J → V) :
    O.expand (columns A u) = columns A (O.expand u) := by
  funext i
  exact O.commute i _

theorem expand_affine (b : ℝ) (u : J → V) :
    O.expand (columns (affineOp b A) u) = columns (affineOp b A) (O.expand u) := by
  funext i
  exact (((O.commute i).smul _).add ((Matches.one _).smul _)).smul _ (u (O.owner i))

theorem expand_step (b : ℝ) (u : ℕ → J → V) (n : ℕ) :
    O.expand (chebStep (affineOp b A) u n) =
      chebStep (affineOp b A) (fun i => O.expand (u i)) n := by
  cases n <;> simp only [chebStep,map_sub,map_smul,expand_affine]

variable [Fintype I] [Fintype J] [DecidableEq J]

def size (j : J) := (Finset.univ.filter fun i => O.owner i = j).card

def weighted (u : J → V) := ∑ j, (O.size j:ℝ) * ‖u j‖^2

theorem energy_eq (u : J → V) : energy (O.expand u) = O.weighted u := by
  rw [energy,weighted,← Finset.sum_fiberwise Finset.univ O.owner]
  apply Finset.sum_congr rfl
  intro j _
  rw [← nsmul_eq_mul, size,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  rw [entry,O.iso,(Finset.mem_filter.mp hi).2]

def Error (E : ℝ) (u : J → V) : Prop :=
  ∃ e, O.weighted e ≤ E^2 ∧ ∀ j, Q (u j-e j)

theorem residual {E : ℝ} {u : J → V} (h : O.Error E u) :
    Residual Q E (O.expand u) := by
  obtain ⟨e,he,k⟩ := h
  refine ⟨O.expand e,(O.energy_eq e).trans_le he,?_⟩
  intro i
  rw [entry,entry,← map_sub]
  exact O.keep i _ (k _)

/-- Inputs for representative columns alone. -/
structure Data (O : Orbits A Q I J) (input : J → V) (a : ℝ) where
  b : ℝ
  m : ℕ
  f : ℕ
  hb : 0 < b
  ha : b < a
  E : ℝ
  F : ℝ
  hE : 0 ≤ E
  hF : 0 ≤ F
  iter : ℕ → J → V
  finish : ℕ → J → V
  start : O.Error E (iter 0-input)
  step : ∀ i < m, O.Error E (chebStep (affineOp b A) iter i)
  link : finish 0 = iter m
  powers : ∀ j < f, O.Error E (finish (j+1) - columns A (finish j))
  last : O.weighted (finish f) ≤ F^2

variable {O} {u : J → V} {a : ℝ}

def Data.full (D : O.Data u a) : Run A Q (O.expand u) a where
  b := D.b
  m := D.m
  f := D.f
  hb := D.hb
  ha := D.ha
  E := D.E
  F := D.F
  hE := D.hE
  hF := D.hF
  iter n := O.expand (D.iter n)
  finish n := O.expand (D.finish n)
  start := by rw [← map_sub]; exact O.residual D.start
  recurrence i hi := by rw [← expand_step]; exact O.residual (D.step i hi)
  link := congrArg O.expand D.link
  powers j hj := by rw [← expand_columns,← map_sub]; exact O.residual (D.powers j hj)
  last := (O.energy_eq _).trans_le D.last

end Orbits
end
end Rubik
