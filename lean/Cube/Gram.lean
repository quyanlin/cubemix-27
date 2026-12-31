import Cube.TwoGroup

/-!
# Real Gram kernels and residuals

For complex actions the real scalar product means the real part of the
Hermitian inner product. We use one extra mode for the constants, with
trial eigenvalue 1 and zero residual.
-/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {H V : Type} [Group H] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def mix (R : H →* Op V) (b : H → ℝ) : Op V := ∑ g, b g • R g

theorem form_mix (R : H →* Op V) (b : H → ℝ) (x : V) :
    form (mix R b) x = ∑ g, b g * form (R g) x := by
  simp only [form,mix,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,real_inner_smul_left]

theorem mix_delta (b : H → ℝ) (g h : H) :
    mix (regular H) b (delta g) h = b (h*g⁻¹) := by
  classical
  rw [← inner_delta' h (mix (regular H) b (delta g)),mix,LinearMap.sum_apply,sum_inner]
  simp only [LinearMap.smul_apply,real_inner_smul_left,regular_delta,inner_delta',
    delta_val,← mul_inv_eq_iff_eq_mul, mul_ite,mul_zero,mul_one]
  rw [Fintype.sum_ite_eq]

theorem mix_hs (b : H → ℝ) :
    hs2 (canon H) (mix (regular H) b) = (Fintype.card H:ℝ) * ∑ g, b g ^ 2 := by
  have h (g : H) : ‖mix (regular H) b (canon H g)‖^2 = ∑ i, b i ^ 2 := by
    rw [canon_eq,← real_inner_self_eq_norm_sq,inner_vec]
    simp only [mix_delta,← sq]
    exact Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun i => b i ^ 2)
  simp only [hs2,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- All modes may have different dimensions. -/
structure Mode (H : Type) [Group H] where
  dim : ℕ
  σ : H →* Op (Vec (Fin dim))
  iso : orthRep σ
  ξ : Vec (Fin dim)
  γ : ℝ
  γpos : 0 < γ
  s : ℝ
  above : r < s

namespace Mode
variable (m : Mode H)

def scale := m.γ / (Fintype.card H : ℝ)
theorem scale_pos : 0 < m.scale := div_pos m.γpos (Nat.cast_pos.mpr Fintype.card_pos)

def coeff (g : H) := m.scale * ⟪m.σ g m.ξ,m.ξ⟫
def gram := mix (regular H) m.coeff

def project : Vec H →ₗ[ℝ] Vec (Fin m.dim) :=
  (canon H).toBasis.constr ℝ fun g => m.σ g⁻¹ m.ξ

theorem project_canon (g : H) : m.project (canon H g) = m.σ g⁻¹ m.ξ :=
  (canon H).toBasis.constr_basis ℝ _ g

theorem project_delta (g : H) : m.project (delta g) = m.σ g⁻¹ m.ξ := by
  rw [← canon_eq,project_canon]

theorem entry (g h : H) :
    ⟪m.gram (canon H g),canon H h⟫ = m.scale * ⟪m.project (canon H g),m.project (canon H h)⟫ := by
  rw [project_canon,project_canon,canon_eq,canon_eq,inner_delta',gram,mix_delta,
    coeff,map_mul,Module.End.mul_apply,m.iso.adj]

theorem gram_eq (x y : Vec H) :
    ⟪m.gram x,y⟫ = m.scale * ⟪m.project x,m.project y⟫ := by
  have aux (g : H) : ⟪m.gram (canon H g),y⟫ =
      m.scale * ⟪m.project (canon H g),m.project y⟫ := by
    rw [← (canon H).sum_repr' y]
    simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [entry]
    ring
  rw [← (canon H).sum_repr' x]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [aux]
  ring

theorem gram_form (x : Vec H) : form m.gram x = m.scale * ‖m.project x‖^2 := by
  rw [form, gram_eq,real_inner_self_eq_norm_sq]

theorem pos : Positive m.gram := by
  intro x
  rw [gram_form]
  exact mul_nonneg m.scale_pos.le (sq_nonneg _)

theorem tr {I : Type} [Fintype I] (b : ONB I (Vec H)) :
    trB b m.gram = m.γ * ‖m.ξ‖^2 := by
  rw [trace_change b (canon H)]
  simp only [trB,gram_form,project_canon,m.iso.isom,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,scale]
  field_simp [(Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card H:ℝ)).ne']

theorem project_translate (g h : H) :
    m.project (regular H g (delta h)) = m.σ h⁻¹ (m.σ g⁻¹ m.ξ) := by
  rw [regular_delta,project_delta,mul_inv_rev,map_mul,Module.End.mul_apply]

theorem project_avg (g h : H) (hg : g*(g*(g*g)) = 1) :
    m.project (rotAvg (regular H g) (delta h)) = m.σ h⁻¹ (rotAvg (m.σ g) m.ξ) := by
  have ha : g⁻¹ = g*(g*g) := inv_eq_of_mul_eq_one_right hg
  have hb : (g*g)⁻¹ = g*g := inv_eq_of_mul_eq_one_right (by rw [mul_assoc]; exact hg)
  have hc : (g*(g*g))⁻¹ = g := by rw [← ha,inv_inv]
  unfold rotAvg
  rw [← map_mul (regular H),← map_mul (regular H)]
  simp only [LinearMap.smul_apply,LinearMap.add_apply,Module.End.one_apply,
    map_add,map_smul,project_delta,project_translate,hb,hc,ha]
  simp only [map_mul,Module.End.mul_apply]
  module

theorem project_paired (k : Generators H) (g : H) :
    m.project (paired k (regular H) (delta g)) = m.σ g⁻¹ (paired k m.σ m.ξ) := by
  simp only [paired,twoStep,unlazy,mid,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,Module.End.one_apply,map_smul,map_sub,map_add,project_delta,
    project_avg m _ _ k.a4,project_avg m _ _ k.b4]

def resid (k : Generators H) := paired k m.σ m.ξ - m.s • m.ξ
def error (k : Generators H) := m.γ * ‖m.resid k‖^2 / (m.s-r)^2

theorem weighted_residual (k : Generators H) :
    let b := eigB (pairSym k)
    let l := eigL (pairSym k)
    ∑ i, (l i - m.s)^2 * form m.gram (b i) = m.γ * ‖m.resid k‖^2 := by
  intro b l
  let T := m.project.comp (paired k (regular H) - m.s • (1:Op (Vec H)))
  have e (i : Idx (Vec H)) : T (b i) = (l i-m.s) • m.project (b i) := by
    change m.project ((paired k (regular H) - m.s • (1:Op (Vec H))) (eigB (pairSym k) i)) = _
    rw [LinearMap.sub_apply,eigEq,LinearMap.smul_apply,Module.End.one_apply,← sub_smul,map_smul]
  have ee (g : H) : T (canon H g) = m.σ g⁻¹ (m.resid k) := by
    dsimp only [T, LinearMap.comp_apply]
    rw [canon_eq,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_sub, map_smul,project_delta,project_paired,resid,map_sub,map_smul]
  calc
    _ = m.scale * hs2 b T := by
      rw [hs2,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [gram_form,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
    _ = _ := by
      rw [hs_change b (canon H)]
      simp only [hs2,ee,m.iso.isom,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,scale]
      field_simp [(Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card H:ℝ)).ne']
      ring

def leakage {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Op V} (h : P.IsSymmetric) (A : Op V) :=
  ∑ i, if r ≤ eigL h i then 0 else form A (eigB h i)

theorem leakage_le (k : Generators H) : leakage (pairSym k) m.gram ≤ m.error k := by
  rw [error,le_div_iff₀ (pow_pos (sub_pos.mpr m.above) 2),← weighted_residual m k]
  rw [leakage,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := m.pos (eigB (pairSym k) i)
  split
  · rw [zero_mul]
    exact mul_nonneg (sq_nonneg _) h
  · next he =>
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ h
    rw [← neg_sq (eigL (pairSym k) i - m.s),neg_sub]
    exact (sq_le_sq₀ (sub_nonneg.mpr m.above.le)
      (by linarith [m.above,lt_of_not_ge he])).mpr (by linarith [lt_of_not_ge he])

end Mode
end
end Rubik
