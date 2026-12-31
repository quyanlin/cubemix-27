import Cube.Regular

/-! # Traces, Hilbert--Schmidt estimates, and counting by orthonormal families -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {I J : Type} [Fintype I] [Fintype J]

abbrev ONB (I V : Type) [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  OrthonormalBasis I ℝ V
abbrev Idx (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Fin (Module.finrank ℝ V)

def trB (b : ONB I V) (A : Op V) : ℝ := ∑ i, form A (b i)
def hs2 (b : ONB I V) (A : V →ₗ[ℝ] W) : ℝ := ∑ i, ‖A (b i)‖^2

theorem onb_self (b : ONB I V) (i : I) : ⟪b i,b i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]

theorem parseval (b : ONB I V) (x : V) :
    ∑ i, ⟪b i,x⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner x x]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq,real_inner_comm x]

theorem parseval_norm (b : ONB I V) (x : V) :
    ∑ i, ‖⟪b i,x⟫‖^2 = ‖x‖^2 := by
  simp only [Real.norm_eq_abs,sq_abs,parseval]

theorem trace_change (b : ONB I V) (c : ONB J V) (A : Op V) :
    trB b A = trB c A := by
  unfold trB form
  calc
    _ = ∑ i, ∑ j, ⟪c j,b i⟫ * ⟪A (c j),b i⟫ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [congrArg A (c.sum_repr' (b i)).symm,map_sum,sum_inner]
      simp only [map_smul,real_inner_smul_left]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← b.sum_inner_mul_inner (A (c j)) (c j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm,real_inner_comm (b i) (c j)]

theorem hs_change (b : ONB I V) (c : ONB J V) (A : V →ₗ[ℝ] W) :
    hs2 b A = hs2 c A := by
  have aux {K L : Type} [Fintype K] [Fintype L] (p : ONB K V) (q : ONB L V) :
      hs2 p A = ∑ i, ∑ j, ⟪q j,p i⟫ * ⟪A (q j),A (p i)⟫ := by
    unfold hs2
    apply Finset.sum_congr rfl
    intro i _
    rw [← real_inner_self_eq_norm_sq]
    conv => lhs; arg 1; rw [congrArg A (q.sum_repr' (p i)).symm]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  rw [aux b c, aux c b, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (b i),real_inner_comm (A (b i))]

theorem hs_apply (b : ONB I V) (T : V →ₗ[ℝ] W) (x : V) :
    ‖T x‖^2 ≤ hs2 b T * ‖x‖^2 := by
  have h : ‖T x‖ ≤ ∑ i, ‖T (b i)‖ * ‖⟪b i,x⟫‖ := by
    rw [congrArg T (b.sum_repr' x).symm,map_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [map_smul,norm_smul,mul_comm]
  refine ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h).trans ?_
  rw [← parseval_norm b x]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem hs_form (b : ONB I V) (T : Op V) {ε : ℝ} (he : 0 ≤ ε)
    (h : hs2 b T ≤ ε^2) (x : V) : form T x ≤ ε * ⟪x,x⟫ := by
  have k : ‖T x‖ ≤ ε * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
    rw [mul_pow]
    exact (hs_apply b T x).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [form, real_inner_self_eq_norm_sq, sq, ← mul_assoc]
  exact (le_abs_self _).trans <|
    (show |⟪T x,x⟫| ≤ ‖T x‖*‖x‖ by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right k (norm_nonneg _))

theorem diag_sum (b : ONB I V) (A : Op V) (l : I → ℝ)
    (h : ∀ i, A (b i) = l i • b i) (x : V) :
    form A x = ∑ i, l i * ⟪b i,x⟫^2 := by
  rw [form,congrArg A (b.sum_repr' x).symm,map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,h,real_inner_smul_left,real_inner_smul_left]
  ring

theorem eig_orth {A : Op V} (ha : A.IsSymmetric) {x y : V} {l m : ℝ}
    (hx : A x = l • x) (hy : A y = m • y) (hm : l ≠ m) : ⟪x,y⟫ = 0 := by
  have k := ha x y
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right] at k
  exact (mul_eq_zero.mp (by rw [sub_mul,k,sub_self] : (l-m)*⟪x,y⟫ = 0)).resolve_left
    (sub_ne_zero.mpr hm)

variable [FiniteDimensional ℝ V]

def eigB {A : Op V} (h : A.IsSymmetric) : ONB (Idx V) V := h.eigenvectorBasis rfl
def eigL {A : Op V} (h : A.IsSymmetric) : Idx V → ℝ := h.eigenvalues rfl
theorem eigEq {A : Op V} (h : A.IsSymmetric) (i : Idx V) :
    A (eigB h i) = eigL h i • eigB h i := h.apply_eigenvectorBasis rfl i

/-- Bessel's inequality bounds the contribution of any orthonormal family,
without a choice of how to complete it to a basis. -/
theorem partial_trace {A : Op V} (h : A.IsSymmetric) (hp : Positive A)
    (b : ONB I V) {v : J → V} (hv : Orthonormal ℝ v) :
    ∑ j, form A (v j) ≤ trB b A := by
  rw [trace_change b (eigB h)]
  simp_rw [diag_sum (eigB h) A (eigL h) (eigEq h)]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have p := hp (eigB h i)
  rw [form_eig (eigEq h i),onb_self,mul_one] at p
  rw [form_eig (eigEq h i),onb_self,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ p
  have k := hv.sum_inner_products_le (s:=Finset.univ) (eigB h i)
  rw [(eigB h).orthonormal.norm_eq_one,one_pow] at k
  simp only [Real.norm_eq_abs,sq_abs] at k
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
    rw [real_inner_comm (v j) (eigB h i)])) k

theorem count_trace {A : Op V} (h : A.IsSymmetric) (hp : Positive A)
    (b : ONB I V) {v : J → V} (hv : Orthonormal ℝ v)
    (hd : ∀ j, 1 ≤ form A (v j)) : (Fintype.card J : ℝ) ≤ trB b A := by
  apply le_trans _ (partial_trace h hp b hv)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hd i))

def canon (I : Type) [Fintype I] := EuclideanSpace.basisFun I ℝ

theorem canon_eq (i : I) : canon I i = delta i := by
  classical
  exact EuclideanSpace.basisFun_apply I ℝ i

end
end Rubik
