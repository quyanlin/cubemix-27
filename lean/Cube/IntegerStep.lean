import Cube.Grid

/-!
# Scalar arithmetic of the integer recurrences

The code uses Euclidean division after adding half the denominator for
power-of-two shifts. Other divisions round the magnitude, then restore
the sign. These statements apply to integers, conditional on the absence
of machine overflow. The argument for a full run is in Grid and Filter.
-/
namespace Rubik.Grid

def shift (n d : ℤ) : ℤ := (n+d/2)/d
def signed (n d : ℤ) : ℤ := if n < 0 then -shift (-n) d else shift n d

theorem shift_error (n : ℤ) {d : ℤ} (hd : 0 < d) :
    |2*(d * shift n d-n)| ≤ d := by
  have e := Int.ediv_add_emod (n+d/2) d
  have h₁ := Int.emod_nonneg (n+d/2) hd.ne'
  have h₂ := Int.emod_lt_of_pos (n+d/2) hd
  rw [abs_le,shift]
  constructor <;> omega

theorem signed_error (n : ℤ) {d : ℤ} (hd : 0 < d) :
    |2*(d * signed n d-n)| ≤ d := by
  unfold signed
  split
  · rw [show (2:ℤ)*(d * -shift (-n) d - n) = -(2*(d*shift (-n) d- -n)) by ring,abs_neg]
    exact shift_error _ hd
  · exact shift_error _ hd

theorem scaled_error {n d k : ℤ} (hd : 0 < d) {B : ℝ} (hB : 0 < B)
    (hk : k = signed n d ∨ k = shift n d) :
    |(k:ℝ)/B - (n:ℝ)/d/B| ≤ (1/B)/2 := by
  have e : |2*(d*k-n)| ≤ d := by
    rcases hk with rfl|rfl
    · exact signed_error _ hd
    · exact shift_error _ hd
  have h : |(2:ℝ)*((d:ℝ)*k-n)| ≤ d := by exact_mod_cast e
  have he := half_unit (by exact_mod_cast hd : 0 < (d:ℝ)) h
  rw [← sub_div,abs_div,abs_of_pos hB,div_right_comm (1:ℝ)]
  exact div_le_div_of_nonneg_right he hB.le

noncomputable section

/-- A row of the affine transform. The weighted raw sum is divided by
12 for three and four faces and by 18 for all six faces. -/
def formula (b divisor sum old : ℝ) :=
  (2*(sum/divisor)+(1/3-b)*old)/(1/3+b)

theorem affine_eval (b x : ℝ) : formula b 1 x 1 = affine b x := by
  unfold formula affine
  ring

theorem actual_rows (s x : ℝ) :
    formula (999/1099) 12 s x = (1099*s+2*(1099-3*999)*x)/(2*(3*999+1099)) ∧
    formula (31/35) 12 s x = (35*s-116*x)/256 ∧
    formula (249/277) 12 s x = (277*s-940*x)/2048 ∧
    formula (996/1108) 12 s x = (1108*s+2*(1108-3*996)*x)/8192 ∧
    formula (7/8) 18 s x = (8*s-39*x)/87 := by
  unfold formula
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem operator_row {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : Op V) (r : V →ₗ[ℝ] ℝ) (x : V) (b divisor s : ℝ) (h : r (A x) = s/divisor) :
    r (affineOp b A x) = formula b divisor s (r x) := by
  simp only [affineOp,LinearMap.smul_apply,LinearMap.add_apply,Module.End.one_apply,
    map_add,map_smul,smul_eq_mul,h,formula]
  ring

end
end Rubik.Grid
