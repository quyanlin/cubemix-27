import Cube.Filter

/-!
# Passing from grid errors to a bound on a run

One real coordinate costs half a unit. One pair in the basis 1,ω costs
at most one unit in the usual Euclidean norm. All norms in Run are over ℝ.
-/
namespace Rubik.Grid
noncomputable section

def eisen (x y : ℝ) := x^2-x*y+y^2

theorem coordinates (x y : ℝ) :
    (x-y/2)^2 + (Real.sqrt 3*y/2)^2 = eisen x y := by
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold eisen
  ring

theorem phase (x y : ℝ) : eisen (-y) (x-y) = eisen x y := by
  unfold eisen
  ring

theorem phase_three (x y : ℝ) :
    let rot := fun p : ℝ × ℝ => (-p.2, p.1-p.2)
    rot (rot (rot (x,y))) = (x,y) ∧
    (x,y)+rot (x,y)+rot (rot (x,y)) = 0 := by
  dsimp
  constructor <;> ext <;> simp <;> ring

theorem half_unit {n d q : ℝ} (hd : 0 < d) (h : |2*(d*q-n)| ≤ d) :
    |q - n/d| ≤ 1/2 := by
  rw [abs_le] at h ⊢
  constructor
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ hd]
    linarith
  · rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add,le_div_iff₀ hd]
    linarith

theorem real_entry {x u : ℝ} (hu : 0 ≤ u) (hx : |x| ≤ u/2) :
    x^2 ≤ (u/2)^2 := by
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr hx

theorem pair_entry {x y u : ℝ} (hu : 0 ≤ u) (hx : |x| ≤ u/2) (hy : |y| ≤ u/2) :
    eisen x y ≤ u^2 := by
  unfold eisen
  nlinarith [real_entry hu hx,real_entry hu hy,sq_nonneg (x+y),sq_nonneg u]

variable {I J V : Type} [Fintype I] [Fintype J] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem cells (a : J → V) (cost : J → I → ℝ) (d : ℝ)
    (id : ∀ j, ‖a j‖^2 = ∑ i, cost j i) (h : ∀ j i, cost j i ≤ d^2) :
    energy a ≤ Fintype.card J * (Fintype.card I:ℝ) * d^2 := by
  simp only [energy,id]
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h j i))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using t

omit [InnerProductSpace ℝ V] in
theorem pair_error {Q : V → Prop} {E u : ℝ} {a : J → V}
    (e : J → V) (x y : J → I → ℝ) (hu : 0 ≤ u)
    (hx : ∀ j i, |x j i| ≤ u/2) (hy : ∀ j i, |y j i| ≤ u/2)
    (id : ∀ j, ‖e j‖^2 = ∑ i, eisen (x j i) (y j i))
    (keep : ∀ j, Q (a j-e j))
    (budget : Fintype.card J * (Fintype.card I:ℝ) * u^2 ≤ E^2) :
    Residual Q E a :=
  ⟨e,(cells e _ _ id (fun j i => pair_entry hu (hx j i) (hy j i))).trans budget,keep⟩

theorem real_error {Q : Vec I → Prop} {E u : ℝ} {a : J → Vec I}
    (e : J → Vec I) (hu : 0 ≤ u) (hx : ∀ j i, |e j i| ≤ u/2)
    (keep : ∀ j, Q (a j-e j))
    (budget : Fintype.card J * (Fintype.card I:ℝ) * (u/2)^2 ≤ E^2) :
    Residual Q E a := by
  have id (j : J) : ‖e j‖^2 = ∑ i, (e j i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  exact ⟨e,(cells e _ _ id (fun j i => real_entry hu (hx j i))).trans budget,keep⟩

theorem logged_norm {F B ss : ℝ} (a : J → V)
    (bpos : 0 < B) (log : ∑ j, ‖B • a j‖^2 = ss) (root : ss ≤ (B*F)^2) :
    energy a ≤ F^2 := by
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos bpos,mul_pow,← Finset.mul_sum] at log
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos bpos)
  rw [energy,log,← mul_pow]
  exact root

end
end Rubik.Grid
