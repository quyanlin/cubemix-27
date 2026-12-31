import Cube.Hermite

/-! # Turning exact closed-walk moments into trace bounds -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace
open Polynomial

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B : Op V} {I : Type} [Fintype I]

theorem op_pow_eig {x : V} {l : ℝ} (he : A x = l • x) (n : ℕ) :
    (A^n) x = l^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih,map_smul,he,smul_smul,pow_succ]

def polyOp (p : ℝ[X]) (A : Op V) : Op V :=
  ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • A^n

theorem poly_eig (p : ℝ[X]) {x : V} {l : ℝ} (he : A x = l • x) :
    polyOp p A x = p.eval l • x := by
  simp only [polyOp,Polynomial.eval_eq_sum_range,LinearMap.sum_apply,
    LinearMap.smul_apply,op_pow_eig he,Finset.sum_smul,smul_smul]

theorem poly_sym (p : ℝ[X]) (h : A.IsSymmetric) : (polyOp p A).IsSymmetric := by
  intro x y
  simp only [polyOp,LinearMap.sum_apply,sum_inner,inner_sum,LinearMap.smul_apply,
    real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro n _
  rw [h.pow n x y]

theorem sym_cong {T : Op V} (h : T.IsSymmetric) (k : A.IsSymmetric) :
    (congOp T A).IsSymmetric := by
  intro x y
  exact (h _ _).trans ((k (T x) (T y)).trans (h x (A (T y))))

theorem poly_pos [FiniteDimensional ℝ V] (p : ℝ[X]) (h : A.IsSymmetric)
    (k : ∀ l : ℝ, 0 ≤ p.eval l) : Positive (polyOp p A) := by
  have t' : PosOn ⊤ (polyOp p A) :=
    diagonal_pos (Z:=⊤) h (fun _ _ => Submodule.mem_top) fun _ _ _ l he =>
      ⟨_,k l,poly_eig p he⟩
  exact fun x => t' x Submodule.mem_top

def applyMoments (p : ℝ[X]) (μ : ℕ → ℝ) :=
  ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * μ n

theorem trace_moments (b : ONB I V) (p : ℝ[X]) (A B : Op V) :
    trB b (congOp A (polyOp p B)) =
      applyMoments p (fun n => trB b (congOp A (B^n))) := by
  simp only [trB,congOp,form,polyOp,LinearMap.sum_apply,LinearMap.smul_apply,
    Module.End.mul_apply,map_sum,map_smul,sum_inner,real_inner_smul_left,
    applyMoments,Finset.mul_sum]
  rw [Finset.sum_comm]

def returnOp (a b : Op V) : Op V := (16:ℝ) • congOp a b

theorem sym_return (ha : IsProj A) (hb : IsProj B) : (returnOp A B).IsSymmetric :=
  sym_smul (sym_cong ha.1 hb.1) _

/-- Compress the two-coset graph to the first of the two coset spaces.
If (a+b)x=(1+s)x, then a b a x=s²a x. -/
theorem projected_mode (ha : IsProj A) (hb : IsProj B)
    {x : V} {s : ℝ} (he : (A+B) x = (1+s) • x) :
    B (A x) = s • B x ∧ A (B x) = s • A x ∧
    returnOp A B (A x) = (4*s)^2 • A x := by
  have hax : A (A x) = A x := DFunLike.congr_fun ha.2 x
  have hbx : B (B x) = B x := DFunLike.congr_fun hb.2 x
  have hy := congrArg A he
  have hz := congrArg B he
  rw [LinearMap.add_apply,map_add,hax,map_smul,add_smul,one_smul] at hy
  rw [LinearMap.add_apply,map_add,hbx,map_smul,add_smul,one_smul,add_comm (B x)] at hz
  have a := add_left_cancel hy
  have b := add_right_cancel hz
  refine ⟨b,a,?_⟩
  rw [returnOp,LinearMap.smul_apply,congOp,Module.End.mul_apply,Module.End.mul_apply,
    hax,b,map_smul,a]
  module

/-- Distinct high orthonormal modes stay orthogonal on compression. -/
theorem projected_inner (ha : IsProj A) (hb : IsProj B)
    {x y : V} {s t' : ℝ} (hx : (A+B) x = (1+s) • x)
    (hy : (A+B) y = (1+t') • y) (hs : 0 < s) (ht : 0 < t') :
    ⟪A x,A y⟫ = (1+t')/2 * ⟪x,y⟫ := by
  obtain ⟨_,hxy,_⟩ := projected_mode ha hb hx
  obtain ⟨hyx,_,_⟩ := projected_mode ha hb hy
  have h : s * ⟪A x,y⟫ = t' * ⟪x,B y⟫ := by
    rw [← real_inner_smul_left,← hxy,ha.1 _ _,hb.1 _ _,hyx,real_inner_smul_right]
  have k : t' * ⟪A x,y⟫ = s * ⟪x,B y⟫ := by
    have hy' := (projected_mode ha hb hy).2.1
    have hx' := (projected_mode ha hb hx).1
    rw [ha.1 x y,← real_inner_smul_right,← hy',← ha.1 _ _,← hb.1 _ _,hx',
      real_inner_smul_left,hb.1 x y]
  have equal : ⟪A x,y⟫ = ⟪x,B y⟫ :=
    (mul_left_cancel₀ (add_pos hs ht).ne' (by rw [add_mul,add_mul,h,k,add_comm]))
  have e := congrArg (fun z => ⟪x,z⟫) hy
  simp only [LinearMap.add_apply,inner_add_right,real_inner_smul_right] at e
  rw [← ha.1 x y,← equal] at e
  have ax : A (A x) = A x := DFunLike.congr_fun ha.2 x
  rw [← ha.1 _ _,ax]
  linarith

def twoStep (A B : Op V) := unlazy (mid A B)
def shift (l : ℝ) := (3*l-1)/2
def cut (l : ℝ) := (6*l-2)^2

theorem two_mode {x : V} {l : ℝ} (he : twoStep A B x = l • x) :
    (A+B) x = (1+shift l) • x := by
  have k : (A+B) x = (1/2:ℝ) • x + (3/2:ℝ) • twoStep A B x := by
    simp only [twoStep,unlazy,mid,LinearMap.smul_apply,LinearMap.sub_apply,
      Module.End.one_apply]
    module
  rw [k,he]
  unfold shift
  module

theorem two_mode_bounds {l : ℝ} (hl : r ≤ l) :
    0 < shift l ∧ cut r ≤ (4*shift l)^2 := by
  unfold r at *
  unfold shift cut
  refine ⟨by linarith,?_⟩
  exact (sq_le_sq₀ (by norm_num) (by linarith)).mpr (by linarith)

def highIndex {A : Op V} [FiniteDimensional ℝ V] (h : A.IsSymmetric) (a : ℝ) :=
  {i : Idx V // a ≤ eigL h i}

noncomputable instance highFintype {A : Op V} [FiniteDimensional ℝ V]
    (h : A.IsSymmetric) (a : ℝ) : Fintype (highIndex h a) := by
  classical
  unfold highIndex
  infer_instance

theorem two_sym (ha : IsProj A) (hb : IsProj B) : (twoStep A B).IsSymmetric :=
  sym_unlazy (sym_mid ha.1 hb.1)

variable [FiniteDimensional ℝ V]

theorem two_count (ha : IsProj A) (hb : IsProj B) (b : ONB I V)
    (p : ℝ[X]) (lo : ∀ x, 0 ≤ p.eval x) (hi : ∀ x, cut r ≤ x → 1 ≤ p.eval x) :
    (Fintype.card (highIndex (two_sym ha hb) r) : ℝ) ≤
      applyMoments p (fun n => trB b (congOp A (returnOp A B ^ n))) := by
  classical
  let h := two_sym ha hb
  let J := highIndex h r
  let v : J → V := fun i => eigB h i.val
  let s : J → ℝ := fun i => shift (eigL h i.val)
  have pos (i : J) : 0 < s i := (two_mode_bounds i.property).1
  have ev (i : J) : (A+B) (v i) = (1+s i) • v i := two_mode (eigEq h i.val)
  let c : J → ℝ := fun i => Real.sqrt ((1+s i)/2)
  have cp (i : J) : 0 < c i := Real.sqrt_pos_of_pos (by linarith [pos i])
  have cs (i : J) : c i ^ 2 = (1+s i)/2 := Real.sq_sqrt (by linarith [pos i])
  let u : J → V := fun i => (c i)⁻¹ • A (v i)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [u]
    rw [real_inner_smul_left,real_inner_smul_right,projected_inner ha hb
        (ev i) (ev j) (pos i) (pos j)]
    split
    · next he =>
      subst j
      dsimp only [v]
      rw [onb_self,← cs]
      field_simp [(cp i).ne']
      ring
    · next ne =>
      have he : i.val ≠ j.val := fun e => ne (Subtype.ext e)
      change (c i)⁻¹ * ((c j)⁻¹ * ((1+s j)/2 * ⟪eigB h i.val,eigB h j.val⟫)) = 0
      rw [(eigB h).orthonormal.inner_eq_zero he]
      ring
  rw [← trace_moments]
  have ps := poly_pos p (sym_return ha hb) lo
  refine count_trace (sym_cong ha.1 (poly_sym p (sym_return ha hb))) ?_ b hu ?_
  · intro x
    rw [cong_form ha.1]
    exact ps _
  · intro i
    have ha' : A (u i) = u i := by
      dsimp only [u]
      rw [map_smul,← Module.End.mul_apply,ha.2]
    have he : returnOp A B (u i) = (4*s i)^2 • u i := by
      dsimp only [u]
      rw [map_smul,(projected_mode ha hb (ev i)).2.2,smul_comm]
    rw [cong_form ha.1,ha',form_eig (poly_eig p he),real_inner_self_eq_norm_sq,
      hu.norm_eq_one,one_pow,mul_one]
    exact hi _ (two_mode_bounds i.property).2

end
end Rubik
