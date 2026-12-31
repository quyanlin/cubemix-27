import Cube.Quadratic

/-!
# The four-face harmonic mean

Completing a square proves the harmonic comparison also for singular
matrices. The substitution x = (I + 5B)y avoids any limiting argument.
-/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Submodule ℝ V} {a b B D : Op V}

theorem axis_bounds (ha : IsProj a) (hb : IsProj b) (hc : Commute a b) (x : V) :
    0 ≤ form (mid a b - mid a b * mid a b) x ∧
    2 * form (mid a b - mid a b * mid a b) x ≤ form (mid a b) x ∧
    2 * form (mid a b - mid a b * mid a b) x ≤ ⟪x,x⟫ - form (mid a b) x := by
  have h : (2 : ℝ) • (mid a b - mid a b * mid a b) = mid a b - a*b := by
    unfold mid
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, ha.2, hb.2, hc.eq]
    module
  have e := congrArg (fun T => form T x) h
  change form _ x = form _ x at e
  rw [form_smul, form_sub (mid a b) (a*b)] at e
  have hd : (diff a b).IsSymmetric := sym_smul (ha.1.sub hb.1) _
  have hp : Positive ((1-a)*(1-b)) :=
    (ha.comp.product hb.comp (by
      show (1-a)*(1-b) = (1-b)*(1-a)
      simp only [sub_mul,mul_sub,mul_one,one_mul,hc.eq]
      abel)).pos
  refine ⟨?_, by linarith [(ha.product hb hc).pos x], ?_⟩
  · rw [← axis_variance ha.2 hb.2,form_sq hd]
    exact real_inner_self_nonneg
  · have hn := hp x
    rw [sub_mul,one_mul,mul_sub,mul_one,form_sub,form_sub,form_sub,form_one] at hn
    rw [e, form_mid]
    linarith

theorem bounds8 (ha : Positive (a-a*a)) (hb : Positive (b-b*b))
    (ka : ∀ x : V, 2 * form (a-a*a) x ≤ form a x ∧
      2 * form (a-a*a) x ≤ ⟪x,x⟫ - form a x)
    (kb : ∀ x : V, 2 * form (b-b*b) x ≤ form b x ∧
      2 * form (b-b*b) x ≤ ⟪x,x⟫ - form b x) :
    Positive ((a-a*a)+(b-b*b)) ∧
    Positive (mid a b - ((a-a*a)+(b-b*b))) ∧
    Positive ((1 - mid a b) - ((a-a*a)+(b-b*b))) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [form_add]
    exact add_nonneg (ha x) (hb x)
  · rw [form_sub,form_mid,form_add]
    linarith [(ka x).1, (kb x).1]
  · rw [form_sub,form_sub,form_mid,form_one,form_add]
    linarith [(ka x).2, (kb x).2]

theorem weighted_square (p : Positive D) (q : Positive (B-D))
    (r' : Positive ((1-B)-D)) (u v : V) :
    form D (u+v) ≤ 7 * form B u + 7/6 * form (1-B) v := by
  have k := p ((6:ℝ) • u - v)
  have l := q u
  have m := r' v
  rw [form_sub] at l m
  simp only [form,map_sub,map_smul,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right] at k
  simp only [form,map_add,inner_add_left,inner_add_right] at *
  linarith

theorem harmonic_scalar (s : ℝ) (hs : 0 ≤ s) (hw : s ≤ w) :
    0 ≤ (1+5*s)^2 * (s*(alpha-s)) -
      (1/8 : ℝ) * (7*(1-s)^2*s + (7/6)*(6*s)^2*(1-s)) := by
  have h : 0 ≤ 8*(alpha-s)*(1+5*s) - 7*(1-s) := by
    have h' := mul_nonneg hs (sub_nonneg.mpr hw)
    unfold alpha t
    unfold w at hw h'
    linarith
  convert mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/8) hs)
    (mul_nonneg (show 0 ≤ 1+5*s by linarith) h) using 1
  ring

def congOp (T A : Op V) := T * (A * T)

theorem cong_form {T A : Op V} (h : T.IsSymmetric) (x : V) :
    form (congOp T A) x = form A (T x) := h (A (T x)) x

theorem cong_eig {T A : Op V} {x : V} {m l : ℝ}
    (ht : T x = m • x) (ha : A x = l • x) :
    congOp T A x = (m^2*l) • x := by
  simp only [congOp,Module.End.mul_apply,ht,map_smul,ha]
  module

variable [FiniteDimensional ℝ V]

/-- No commutation between B and D is required. -/
theorem harmonic (hB : B.IsSymmetric) (kB : Pres X B) (pB : Positive B)
    (hi : ∀ x ∈ X, x ≠ 0 → ∀ l : ℝ, B x = l • x → l ≤ w)
    (p : Positive D) (q : Positive (B-D)) (r' : Positive ((1-B)-D)) :
    PosOn X (defect alpha B - (1/8:ℝ) • D) := by
  let T := (1:Op V) + (5:ℝ) • B
  let U := (1:Op V) - B
  let W := (6:ℝ) • B
  let C := congOp T (defect alpha B) - (1/8:ℝ) •
    ((7:ℝ) • congOp U B + (7/6:ℝ) • congOp W (1-B))
  have hC : PosOn X C := by
    apply diagonal_pos hB kB
    intro x hx hn s he
    have hT : T x = (1+5*s) • x := by
      simp only [T, LinearMap.add_apply,Module.End.one_apply,LinearMap.smul_apply,he]
      module
    have hU : U x = (1-s) • x := by
      simp only [U, LinearMap.sub_apply,Module.End.one_apply,he]
      module
    have hW : W x = (6*s) • x := by
      simp only [W,LinearMap.smul_apply,he,smul_smul]
    refine ⟨_, harmonic_scalar s (pB.eig hn he) (hi x hx hn s he), ?_⟩
    dsimp only [C]
    rw [LinearMap.sub_apply, cong_eig hT (defect_eigen _ _ _ _ he),LinearMap.smul_apply,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,cong_eig hU he,
      cong_eig hW (show (1-B) x = (1-s) • x from hU)]
    module
  intro x hx
  obtain ⟨y,hy,rfl⟩ := resolvent_onto kB pB x hx
  change 0 ≤ form _ (T y)
  have hc := hC y hy
  have ht : T.IsSymmetric := sym_one.add (sym_smul hB _)
  have hu : U.IsSymmetric := sym_one.sub hB
  have hw : W.IsSymmetric := sym_smul hB _
  dsimp only [C] at hc
  rw [form_sub,form_smul,form_add,form_smul,form_smul,cong_form ht,cong_form hu,cong_form hw] at hc
  have hp := weighted_square p q r' (U y) (W y)
  have e : U y + W y = T y := by
    simp only [U,W,T,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply]
    module
  rw [e] at hp
  rw [form_sub,form_smul]
  linarith

end
end Rubik
