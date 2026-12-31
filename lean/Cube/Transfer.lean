import Cube.Restriction

/-!
# Transferring a Gram coefficient to an induced column

This is a dual version of the induced-trace argument. Averaging a rank-one
map produces an intertwiner whose squared Hilbert--Schmidt norm is precisely
the coefficient to be bounded. Thus a single-column calculation suffices.
-/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {H V W Y I : Type} [Group H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [AddCommGroup Y] [Module ℝ Y]
  {R : H →* Op V} {S : H →* Op W} {X : G →* Op V}
  {s : Set Face} {U : Family Y}

def averaged (R : H →* Op V) (S : H →* Op W) (x : V) (z : W) : V →ₗ[ℝ] W :=
  (Fintype.card H:ℝ)⁻¹ •
    ∑ g, (innerₗ V (R g x)).smulRight (S g z)

theorem averaged_eq (x y : V) (z : W) :
    averaged R S x z y = (Fintype.card H:ℝ)⁻¹ • ∑ g, ⟪R g x,y⟫ • S g z := by
  simp only [averaged,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.smulRight_apply]
  rfl

theorem averaged_matches (h : orthRep R) (S : H →* Op W) (x : V) (z : W) (g : H) :
    Matches (averaged R S x z) (R g) (S g) := by
  intro y
  rw [averaged_eq,averaged_eq,map_smul,map_sum]
  apply congrArg ((Fintype.card H:ℝ)⁻¹ • ·)
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun i => ⟪R i x,R g y⟫ • S i z)]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪R (g*i) x,R g y⟫ • S (g*i) z = S g (⟪R i x,y⟫ • S i z)
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,h g,map_smul]

theorem averaged_hs {J : Type} [Fintype J] (b : ONB J V) (h : orthRep R)
    (k : orthRep S) (x : V) (z : W) :
    hs2 b (averaged R S x z) = ⟪z,averaged R S x z x⟫ := by
  let T := averaged R S x z
  have e (i : J) : ‖T (b i)‖^2 =
      (Fintype.card H:ℝ)⁻¹ * ∑ g, ⟪R g x,b i⟫ * ⟪S g z,T (b i)⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv => lhs; arg 1; rw [show T (b i) = _ from averaged_eq x (b i) z]
    rw [real_inner_smul_left,sum_inner]
    simp only [real_inner_smul_left]
  have f (g : H) : ∑ i, ⟪R g x,b i⟫ * ⟪S g z,T (b i)⟫ = ⟪z,T x⟫ := by
    have y := congrArg T (b.sum_repr' (R g x))
    rw [map_sum,averaged_matches h S x z g x] at y
    rw [← k g z (T x),← y,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,real_inner_smul_right,real_inner_comm (b i) (R g x)]
  change ∑ i, ‖T (b i)‖^2 = ⟪z,T x⟫
  simp only [e,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_pos.mpr Fintype.card_pos).ne' _

def kernelCoeff (S : H →* Op W) (z : W) (c : ℝ) (g : H) :=
  c / (Fintype.card H:ℝ) * ⟪S g z,z⟫

theorem coeff_eq (R : H →* Op V) (S : H →* Op W) (x : V) (z : W) (c : ℝ) :
    form (mix R (kernelCoeff S z c)) x = c * ⟪z,averaged R S x z x⟫ := by
  rw [form_mix,averaged_eq,real_inner_smul_right,inner_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [kernelCoeff,form,real_inner_smul_right,real_inner_comm z (S g z)]
  ring

/-- A table for an induced column. The rows need not be minimal. -/
structure Rows (s : Set Face) (inc : H →* G) (I : Type) where
  rep : I → G
  base : I
  unit : rep base = 1
  next : Face → I → I
  tail : Face → I → H
  law : ∀ f ∈ s, ∀ i, rep i * q f = inc (tail f i) * rep (next f i)

namespace Rows
variable {inc : H →* G} (D : Rows s inc I)

def act (S : H →* Op W) : Family (I → W) := fun f =>
  { toFun := fun y i => S (D.tail f i) (y (D.next f i))
    map_add' := by intro a b; funext i; simp
    map_smul' := by intro a b; funext i; simp }

def send (X : G →* Op V) (T : V →ₗ[ℝ] W) : V →ₗ[ℝ] (I → W) where
  toFun x i := T (X (D.rep i) x)
  map_add' := by intro x y; funext i; simp
  map_smul' := by intro x y; funext i; simp

omit [Fintype H] in
theorem base_eq (X : G →* Op V) (T : V →ₗ[ℝ] W) (x : V) :
    D.send X T x D.base = T x := by
  change T (X (D.rep D.base) x) = T x
  rw [D.unit,map_one,Module.End.one_apply]

omit [Fintype H] in
theorem send_hom {T : V →ₗ[ℝ] W} (h : ∀ g, Matches T ((X.comp inc) g) (S g)) :
    HomOn s (faces X) (D.act S) (D.send X T) := by
  intro f hf x
  funext i
  change T ((X (D.rep i)*X (q f)) x) = S (D.tail f i) (T (X (D.rep (D.next f i)) x))
  rw [← map_mul,D.law f hf,map_mul,Module.End.mul_apply]
  exact h _ _

variable [Fintype I]

/-- The one-column consequence to be supplied by a polynomial recurrence. -/
def Cap {i : Pair} {f : Face} {inc : H →* G} (D : Rows (threeSet i f) inc I)
    (S : H →* Op W) (z : W) (U : Family Y) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ y ∈ outside (threeSet i f) (D.act S) U, ∀ l : ℝ, t ≤ l →
    unlazy (triple (proj (D.act S)) i f) y = l • y →
    ⟪z,y D.base⟫^2 ≤ β * ∑ j, ‖y j‖^2

theorem contribution [FiniteDimensional ℝ V]
    {i : Pair} {f : Face} {inc : H →* G} {D : Rows (threeSet i f) inc I}
    {z : W} {β c : ℝ} (hs : orthRep S) (hc : 0 ≤ c) (h : Unitary X)
    (cap : D.Cap S z U β) {x : V} {l : ℝ}
    (hx : x ∈ outside (threeSet i f) (faces X) U) (hl : t ≤ l)
    (he : unlazy (triple (proj (faces X)) i f) x = l • x) :
    form (mix (X.comp inc) (kernelCoeff S z c)) x ≤
      ((Fintype.card I : ℝ)*c*β) * ⟪x,x⟫ := by
  let R := X.comp inc
  let T := averaged R S x z
  let b := stdOrthonormalBasis ℝ V
  have hr : orthRep R := fun g => h (inc g)
  have ht := D.send_hom (X:=X) (averaged_matches hr S x z)
  have cap' := cap.2 _ (outside_map hx ht) l hl (ht.triple.unlazy.eig he)
  rw [base_eq] at cap'
  let a := ⟪z,T x⟫
  have eq : hs2 b T = a := averaged_hs b hr hs x z
  have k (j : I) : ‖D.send X T x j‖^2 ≤ a * ‖x‖^2 := by
    have e := hs_apply b T (X (D.rep j) x)
    rw [eq,← real_inner_self_eq_norm_sq (X _ _),h _ _ _,real_inner_self_eq_norm_sq] at e
    exact e
  have ub : ∑ j, ‖D.send X T x j‖^2 ≤ (Fintype.card I:ℝ) * (a * ‖x‖^2) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => k j)
  have e1 : a^2 ≤ β * ((Fintype.card I:ℝ) * (a * ‖x‖^2)) :=
    cap'.trans (mul_le_mul_of_nonneg_left ub cap.1)
  have e2 : a ≤ (Fintype.card I:ℝ) * β * ‖x‖^2 := by
    rcases le_or_gt a 0 with ha|ha
    · exact ha.trans (mul_nonneg (mul_nonneg (by positivity) cap.1) (sq_nonneg _))
    · apply le_of_mul_le_mul_left _ ha
      linarith
  rw [coeff_eq,real_inner_self_eq_norm_sq]
  exact (mul_le_mul_of_nonneg_left e2 hc).trans_eq (by ring)

end Rows
end
end Rubik
