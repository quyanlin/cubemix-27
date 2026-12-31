import Cube.Chebyshev

/-!
# From a rounded run to a rigorous column bound

Columns are propagated together. The input assumptions only concern finite
vectors, the actual generator matrices and the permitted subtraction space.
No spectral estimate occurs in the definition of a run.
-/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype J]

def energy (u : J → V) : ℝ := ∑ i, ‖u i‖^2

def probe (x : V) : (J → V) →ₗ[ℝ] Vec J where
  toFun u := vec fun j => ⟪x,u j⟫
  map_add' := by
    intro u v
    ext j
    simp only [vec_apply,Pi.add_apply,PiLp.add_apply,inner_add_right]
  map_smul' := by
    intro c u
    ext j
    simp only [vec_apply,Pi.smul_apply,PiLp.smul_apply,real_inner_smul_right,
      RingHom.id_apply,smul_eq_mul]

theorem probe_eq (x : V) (u : J → V) (j : J) : probe x u j = ⟪x,u j⟫ := rfl

theorem probe_sq (x : V) (u : J → V) : ‖probe x u‖^2 = ∑ j, ⟪x,u j⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_vec]
  simp only [probe_eq,sq]

theorem probe_le (x : V) (u : J → V) {t' : ℝ} (ht : 0 ≤ t') (h : energy u ≤ t'^2) :
    ‖probe x u‖ ≤ t' * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp
  rw [probe_sq,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [energy,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← sq_abs,← Real.norm_eq_abs,← mul_pow,mul_comm ‖u i‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (norm_inner_le_norm _ _)

/-- Each residual consists of a vector the run is allowed to discard,
and a bounded rounding error. -/
def Residual (Q : V → Prop) (ε : ℝ) (u : J → V) : Prop :=
  ∃ e : J → V, energy e ≤ ε^2 ∧ ∀ j, Q (u j-e j)

theorem Residual.estimate {Q : V → Prop} {ε : ℝ} {u : J → V} {x : V}
    (h : Residual Q ε u) (hn : 0 ≤ ε) (hx : ∀ z, Q z → ⟪x,z⟫ = 0) :
    ‖probe x u‖ ≤ ε * ‖x‖ := by
  obtain ⟨e,he,k⟩ := h
  have eq : probe x u = probe x e := by
    apply PiLp.ext
    intro j
    exact sub_eq_zero.mp (by rw [probe_eq,probe_eq,← inner_sub_right,hx _ (k j)])
  rw [eq]
  exact probe_le _ _ hn he

def columns (A : Op V) (u : J → V) (j : J) : V := A (u j)

def affineOp (b : ℝ) (A : Op V) :=
  (1/3+b)⁻¹ • ((2:ℝ) • A + (1/3-b) • (1:Op V))

def chebStep (B : Op V) (v : ℕ → J → V) : ℕ → J → V
  | 0 => v 1 - columns B (v 0)
  | n+1 => v (n+2) - ((2:ℝ) • columns B (v (n+1)) - v n)

theorem probe_columns {A : Op V} {x : V} {y : ℝ}
    (h : A.IsSymmetric) (e : A x = y • x) (u : J → V) :
    probe x (columns A u) = y • probe x u := by
  apply PiLp.ext
  intro i
  rw [probe_eq,columns,← h x _,e,real_inner_smul_left,PiLp.smul_apply,smul_eq_mul,probe_eq]

theorem affine_sym {A : Op V} (h : A.IsSymmetric) (b : ℝ) :
    (affineOp b A).IsSymmetric :=
  sym_smul ((sym_smul h _).add (sym_smul sym_one _)) _

theorem affine_eig {A : Op V} {x : V} {y : ℝ} (e : A x = y • x) (b : ℝ) :
    affineOp b A x = affine b y • x := by
  simp only [affineOp,LinearMap.smul_apply,LinearMap.add_apply,Module.End.one_apply,e,affine]
  module

theorem probe_cheb {A : Op V} {x : V} {y : ℝ}
    (h : A.IsSymmetric) (e : A x = y • x) (v : ℕ → J → V) (n : ℕ) :
    probe x (chebStep A v n) = chebResidual y (fun i => probe x (v i)) n := by
  cases n <;> simp only [chebStep,chebResidual,map_sub,map_smul,probe_columns h e,mul_smul]

structure Run (A : Op V) (Q : V → Prop) (input : J → V) (a : ℝ) where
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
  start : Residual Q E (iter 0 - input)
  recurrence : ∀ i < m, Residual Q E (chebStep (affineOp b A) iter i)
  link : finish 0 = iter m
  powers : ∀ j < f, Residual Q E (finish (j+1) - columns A (finish j))
  last : energy (finish f) ≤ F^2

namespace Run

variable {A : Op V} {Q : V → Prop} {input : J → V} {a : ℝ}
    (D : Run A Q input a)

def bound := D.F / gain a D.b D.m D.f + allowance a D.b D.m D.f * D.E

theorem bound_nonneg : 0 ≤ D.bound := by
  have po : 0 ≤ post a D.b D.m D.f :=
    Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gain_pos D.hb D.ha _ _).le
  exact add_nonneg (div_nonneg D.hF (gain_pos D.hb D.ha _ _).le)
    (mul_nonneg (add_nonneg (show 0 ≤ tri D.m by unfold tri; positivity) po) D.hE)

theorem estimate {x : V} {y : ℝ} (h : A.IsSymmetric) (e : A x = y • x)
    (hy : a ≤ y) (hx : ∀ z, Q z → ⟪x,z⟫ = 0) :
    ‖probe x input‖ ≤ D.bound * ‖x‖ := by
  let u := fun i => probe x (D.iter i)
  let v := fun j => probe x (D.finish j)
  let z := affine D.b y
  let err := D.E * ‖x‖
  have hz : 1 ≤ z := (affine_order D.hb (D.ha.trans_le hy) le_rfl).1
  have init : ‖u 0 - probe x input‖ ≤ err := by
    dsimp only [u]
    rw [← map_sub]
    exact D.start.estimate D.hE hx
  have kk (i : ℕ) (hi : i < D.m) : ‖chebResidual z u i‖ ≤ err := by
    rw [← probe_cheb (affine_sym h D.b) (affine_eig e D.b) D.iter i]
    exact (D.recurrence i hi).estimate D.hE hx
  have pp (j : ℕ) (hj : j < D.f) : ‖v (j+1)-y • v j‖ ≤ err := by
    dsimp only [v]
    rw [← probe_columns h e,← map_sub]
    exact (D.powers j hj).estimate D.hE hx
  let w := normalized (gain y D.b D.m) v
  have first : ‖w 0 - probe x input‖ ≤ tri D.m * err := by
    have he : w 0 = normalized (cheb z) u D.m := by
      simp only [w,normalized,gain,pow_zero,one_mul,v,D.link,u,z]
    rw [he]
    exact cheb_drift hz init kk
  have second : ‖w D.f-w 0‖ ≤ post a D.b D.m D.f * err :=
    post_drift D.hb D.ha hy pp
  have both : ‖w D.f - probe x input‖ ≤ allowance a D.b D.m D.f * err := by
    rw [allowance,add_comm,add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (w 0) _).trans (add_le_add second first)
  have last' : ‖w D.f‖ ≤ D.F / gain a D.b D.m D.f * ‖x‖ := by
    have hg := gain_pos D.hb D.ha D.m D.f
    rw [show w D.f = normalized (gain y D.b D.m) v D.f by rfl,
      normed_scale _ _ _ (gain_pos D.hb (D.ha.trans_le hy) _ _),
      div_eq_mul_inv,mul_comm D.F,mul_assoc]
    exact mul_le_mul (inv_anti₀ hg (gain_le D.hb D.ha hy _ _)) (probe_le x _ D.hF D.last)
      (norm_nonneg _) (inv_nonneg.mpr hg.le)
  apply le_trans (norm_le_norm_add_norm_sub (w D.f) (probe x input))
  rw [bound,add_mul,mul_assoc (allowance _ _ _ _)]
  exact add_le_add last' both

theorem estimate_sq {x : V} {y : ℝ} (h : A.IsSymmetric) (e : A x = y • x)
    (hy : a ≤ y) (hx : ∀ z, Q z → ⟪x,z⟫ = 0) :
    ∑ j, ⟪x,input j⟫^2 ≤ D.bound^2 * ‖x‖^2 := by
  rw [← probe_sq,← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg D.bound_nonneg (norm_nonneg _))).mpr
    (D.estimate h e hy hx)

theorem excludes {b : ONB J V} (D : Run A Q b a) (h : A.IsSymmetric)
    (k : D.bound^2 < 1) {x : V} {y : ℝ} (e : A x = y • x) (hy : a ≤ y)
    (hx : ∀ z, Q z → ⟪x,z⟫ = 0) : x = 0 := by
  have he := D.estimate_sq h e hy hx
  have p : ∑ j, ⟪x,b j⟫^2 = ‖x‖^2 := by
    rw [← parseval b x]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
  rw [p] at he
  by_contra hn
  exact (not_le_of_gt (mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr hn)) k)) he

end Run
end
end Rubik
