import Cube.Regular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From the nonconstant spectrum to total variation

Upper bound by contraction on the mean-zero subspace, lower bound by the
bounded edge observable. Neither bound needs a numerical value of |G|.
-/
namespace Rubik
noncomputable section
open Filter Topology RealInnerProductSpace
open scoped InnerProductSpace

def N : ℝ := Fintype.card G
theorem N_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
theorem N_ne : N ≠ 0 := N_pos.ne'

def uniform := (1/N) • ones G
def law (n : ℕ) : CubeSpace := (P^n) (delta 1)
def p (n : ℕ) (x : G) : ℝ := law n x
def d (n : ℕ) : ℝ := (1/2) * ∑ x : G, |p n x - 1/N|
def fluct (n : ℕ) := law n - uniform
def centered : Submodule ℝ CubeSpace := LinearMap.ker (innerₗ CubeSpace (ones G))

theorem mem_centered (x : CubeSpace) : x ∈ centered ↔ ⟪ones G,x⟫ = 0 := Iff.rfl

theorem centered_pres : Pres centered P := by
  intro x hx
  rw [mem_centered,← P_sym _ _,P_const]
  exact hx

theorem fixed_centered {x : CubeSpace} (hx : x ∈ centered) (he : P x = x) :
    x = 0 := by
  rw [mem_centered,P_fixed x he,real_inner_smul_right,ones_sq] at hx
  have hc := (mul_eq_zero.mp hx).resolve_right N_ne
  rw [P_fixed x he,hc,zero_smul]

theorem law_zero : law 0 = delta 1 := by rw [law,pow_zero,Module.End.one_apply]
theorem law_succ (n : ℕ) : law (n+1) = P (law n) := by
  rw [law,pow_succ',Module.End.mul_apply]; rfl

theorem sum_p (n : ℕ) : ∑ x, p n x = 1 := by
  change ∑ x, law n x = 1
  rw [← ones_inner]
  induction n with
  | zero => rw [law_zero,inner_delta']; rfl
  | succ n ih => rw [law_succ,← P_sym _ _,P_const,ih]

theorem p_nonneg (n : ℕ) (x : G) : 0 ≤ p n x := by
  classical
  induction n generalizing x with
  | zero =>
    rw [p,law_zero,delta_val]
    split <;> norm_num
  | succ n ih =>
    rw [p,law_succ,P_apply,walk]
    have k (f : Face) : 0 ≤ faceSum f (fun y => law n y) x :=
      add_nonneg (add_nonneg (ih _) (ih _)) (ih _)
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (k 0) (k 1)) (k 2)) (k 3)) (k 4)) (k 5)) (by norm_num)

theorem uniform_val (x : G) : uniform x = 1/N := by
  simp only [uniform, PiLp.smul_apply,ones,vec_apply,smul_eq_mul,mul_one]

theorem fluct_val (n : ℕ) (x : G) : fluct n x = p n x - 1/N := by
  rw [fluct, PiLp.sub_apply, uniform_val]; rfl

theorem fluct_centered (n : ℕ) : fluct n ∈ centered := by
  rw [mem_centered,fluct,inner_sub_right,uniform,real_inner_smul_right,ones_sq,ones_inner]
  change ∑ x, p n x - (1/N)*N = 0
  rw [sum_p,div_mul_cancel₀ _ N_ne,sub_self]

theorem fluct_succ (n : ℕ) : fluct (n+1) = P (fluct n) := by
  rw [fluct,law_succ,fluct,map_sub,uniform,map_smul,P_const]

theorem d_eq (n : ℕ) : d n = (1/2) * ∑ x, |fluct n x| := by
  simp only [d,fluct_val]

theorem d_nonneg (n : ℕ) : 0 ≤ d n :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem step_contraction (h : NoGap turns) {x : CubeSpace} (hx : x ∈ centered) :
    ‖P x‖ ≤ (8/9)*‖x‖ := by
  have hs : PosOn centered (((8/9:ℝ)^2) • (1:Op CubeSpace) - P*P) := by
    refine diagonal_pos P_sym centered_pres ?_
    intro y hy hn l he
    have ne : l ≠ 1 := by
      rintro rfl
      rw [one_smul] at he
      exact hn (fixed_centered hy he)
    have hb := P_radius h hn he ne
    refine ⟨(8/9:ℝ)^2-l^2,?_,?_⟩
    · rw [sub_nonneg,← sq_abs l]
      exact (sq_le_sq₀ (abs_nonneg l) (by norm_num)).mpr hb
    · simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
        Module.End.mul_apply,he,map_smul]
      module
  have k := hs x hx
  rw [form_sub,form_smul,form_one,form_sq P_sym,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,sub_nonneg,← mul_pow] at k
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp k

theorem fluct_bound (h : NoGap turns) (n : ℕ) :
    ‖fluct n‖ ≤ (8/9)^n * ‖fluct 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fluct_succ,pow_succ',mul_assoc]
    exact (step_contraction h (fluct_centered n)).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

def tvConstant := 1 + (1/2)*N*‖fluct 0‖
theorem tvConstant_pos : 0 < tvConstant :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg (by norm_num) N_pos.le) (norm_nonneg _))

theorem d_upper (h : NoGap turns) (n : ℕ) :
    d n ≤ tvConstant * (8/9)^n := by
  rw [d_eq]
  have h1 : ∑ x, |fluct n x| ≤ ∑ _ : G, ‖fluct n‖ := by
    apply Finset.sum_le_sum
    intro x _
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at h1
  calc
    _ ≤ 1/2 * (N * ‖fluct n‖) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 1/2 * (N * ((8/9)^n * ‖fluct 0‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fluct_bound h n) N_pos.le)
        (by norm_num)
    _ ≤ _ := by
      unfold tvConstant
      linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8/9) n]

theorem score_le (x : G) : |score x| ≤ 1 := by
  have h : (edgeScore (x.val home)).natAbs ≤ 1 :=
    score_bound (x.val home).1 (x.val home).2.1 (x.val home).2.2
  rw [score, ← Int.cast_abs, ← Int.cast_natAbs]
  exact_mod_cast h

theorem score_centered : ⟪ones G,vec score⟫ = 0 := by
  have e := P_sym (ones G) (vec score)
  rw [P_const,P_score,real_inner_smul_right] at e
  linarith

theorem score_moment (n : ℕ) : ⟪fluct n,vec score⟫ = (8/9)^n := by
  induction n with
  | zero =>
    rw [fluct,law_zero,inner_sub_left,inner_delta,uniform,real_inner_smul_left,
      score_centered,vec_apply,score_one]
    ring
  | succ n ih =>
    rw [fluct_succ,P_sym _ _,P_score,real_inner_smul_right,ih,pow_succ']

theorem d_lower (n : ℕ) : (1/2)*(8/9)^n ≤ d n := by
  rw [d_eq,← score_moment,inner_vec]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  refine (le_abs_self _).trans ?_
  rw [abs_mul,vec_apply]
  simpa using mul_le_mul_of_nonneg_left (score_le x) (abs_nonneg (fluct n x))

def rootTV (n : ℕ) := (d n) ^ (1 / (n : ℝ))

theorem geom_root {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (c*b^n) ^ (1 / (n:ℝ))) atTop (𝓝 b) := by
  have h1 : Tendsto (fun n : ℕ => Real.log c * (1 / (n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.log c)
  have h2 := (Real.tendsto_exp_nhds_zero_nhds_one.comp h1).mul_const b
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := (Nat.cast_pos.mpr hn : 0 < (n:ℝ)).ne'
  rw [Real.mul_rpow hc.le (pow_nonneg hb.le n),← Real.rpow_natCast_mul hb.le,
    mul_one_div_cancel he,Real.rpow_one,Real.rpow_def_of_pos hc]
  rfl

theorem decay (h : NoGap turns) : Tendsto rootTV atTop (𝓝 (8/9)) := by
  have hb : (0:ℝ) < 8/9 := by norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (geom_root (by norm_num : (0:ℝ)<1/2) hb) (geom_root tvConstant_pos hb)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (pow_nonneg hb.le n))
      (d_lower n) (by positivity)
  · exact Real.rpow_le_rpow (d_nonneg n) (d_upper h n) (by positivity)

def gap : ℝ := 1 - limUnder atTop rootTV

theorem gap_of_exclusion (h : NoGap turns) : gap = 1/9 := by
  rw [gap, (decay h).limUnder_eq]
  norm_num

end
end Rubik
