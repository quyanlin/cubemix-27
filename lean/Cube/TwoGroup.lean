import Cube.Moments

/-! # The two-face return counts in the regular representation -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {H V W : Type} [Group H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

structure Generators (H : Type) [Group H] where
  a : H
  b : H
  a4 : a*(a*(a*a)) = 1
  b4 : b*(b*(b*b)) = 1

def orthRep (R : H →* Op V) : Prop := ∀ g x y, ⟪R g x,R g y⟫ = ⟪x,y⟫

theorem orthRep.adj {R : H →* Op V} (h : orthRep R) (g : H) (x y : V) :
    ⟪R g x,y⟫ = ⟪x,R g⁻¹ y⟫ := by
  have e := h g x (R g⁻¹ y)
  rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at e

theorem orthRep.isom {R : H →* Op V} (h : orthRep R) (g : H) (x : V) :
    ‖R g x‖ = ‖x‖ := by
  have e := h g x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem orthRep.rot {R : H →* Op V} (h : orthRep R) {g : H} (hg : g*(g*(g*g)) = 1) :
    IsProj (rotAvg (R g)) := by
  apply proj_of_turn _ (h g)
  rw [← map_mul,← map_mul,← map_mul,hg,map_one]

def paired (k : Generators H) (R : H →* Op V) :=
  twoStep (rotAvg (R k.a)) (rotAvg (R k.b))

theorem orthRep.pair_sym {R : H →* Op V} (h : orthRep R) (k : Generators H) :
    (paired k R).IsSymmetric := two_sym (h.rot k.a4) (h.rot k.b4)

theorem orthRep.pair_bound {R : H →* Op V} (h : orthRep R) (k : Generators H)
    (x : V) : form (paired k R) x ≤ ⟪x,x⟫ := by
  rw [paired,twoStep,unlazy,form_smul,form_sub,form_smul,form_mid,form_one]
  linarith [(h.rot k.a4).bound x,(h.rot k.b4).bound x]

theorem Matches.pow {T : V →ₗ[ℝ] W} {A : Op V} {B : Op W} (h : Matches T A B)
    (n : ℕ) : Matches T (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Matches.one _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Matches.pair {T : V →ₗ[ℝ] W} {R : H →* Op V} {S : H →* Op W}
    (k : Generators H) (h : ∀ g, Matches T (R g) (S g)) :
    Matches T (paired k R) (paired k S) :=
  ((h k.a).rot.mid (h k.b).rot).unlazy

def rightShift (g : H) : Op (Vec H) where
  toFun x := vec fun i => x (i * g⁻¹)
  map_add' := by intro x y; rfl
  map_smul' := by intro x y; rfl

theorem rightShift_reg (g h : H) :
    Matches (rightShift g) (regular H h) (regular H h) := by
  intro x
  apply PiLp.ext
  intro j
  change x (h⁻¹ * (j*g⁻¹)) = x ((h⁻¹*j)*g⁻¹)
  rw [mul_assoc]

theorem rightShift_delta (g : H) : rightShift g (delta 1) = delta g := by
  classical
  apply PiLp.ext
  intro j
  change delta (1:H) (j*g⁻¹) = _
  rw [delta_val,delta_val, mul_inv_eq_iff_eq_mul,one_mul]

theorem regular_delta (g h : H) : regular H g (delta h) = delta (g*h) := by
  classical
  apply PiLp.ext
  intro j
  rw [regular_apply,delta_val,delta_val,inv_mul_eq_iff_eq_mul]

/-- Each of the four summands contributes an unnormalized step. -/
def fourSum (A : Op V) := 1 + A + A*A + A*(A*A)

theorem fourSum_eq (A : Op V) : fourSum A = (4:ℝ) • rotAvg A := by
  unfold rotAvg fourSum
  module

theorem raw_product {a b : Op V} (ha : IsProj a) (n : ℕ) :
    (4:ℝ) • congOp a (returnOp a b ^ n) =
      (((4:ℝ) • a) * ((4:ℝ) • b))^n * ((4:ℝ) • a) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,congOp,one_mul,one_mul,ha.2]
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,← ih]
    simp only [returnOp,congOp,smul_mul_assoc,mul_smul_comm,← mul_assoc,ha.2]
    module

variable [Fintype H]

theorem rightShift_inner (g : H) (x y : Vec H) :
    ⟪rightShift g x,rightShift g y⟫ = ⟪x,y⟫ := by
  rw [inner_vec,inner_vec]
  exact Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun i => x i * y i)

theorem tr_transitive (A : Op (Vec H)) (h : ∀ g, Matches (rightShift g) A A) :
    trB (canon H) A = (Fintype.card H:ℝ) * form A (delta 1) := by
  have ht (i : H) : form A (canon H i) = form A (delta 1) := by
    rw [canon_eq,← rightShift_delta i,form,← h i _,rightShift_inner]
    rfl
  simp only [trB,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem regular_orth (H : Type) [Group H] [Fintype H] : orthRep (regular H) := regular_inner

def pairSym (k : Generators H) : (paired k (regular H)).IsSymmetric :=
  (regular_orth H).pair_sym k

/-- Counting words R^i U^j ... R^k at the identity is equivalent to
returning to the coset of R. This is the unscaled integer computation. -/
def returns (k : Generators H) (n : ℕ) : ℝ :=
  let a := fourSum (regular H k.a)
  let b := fourSum (regular H k.b)
  form ((a*b)^n * a) (delta 1)

def moment (k : Generators H) (n : ℕ) := (Fintype.card H:ℝ)/4 * returns k n

theorem return_trace (k : Generators H) (n : ℕ) :
    let a := rotAvg (regular H k.a)
    let b := rotAvg (regular H k.b)
    trB (canon H) (congOp a (returnOp a b ^ n)) = moment k n := by
  intro a b
  have hm (g : H) : Matches (rightShift g) (congOp a (returnOp a b ^ n))
      (congOp a (returnOp a b ^ n)) := by
    have x := (rightShift_reg g k.a).rot
    have y := (rightShift_reg g k.b).rot
    exact x.mul ((((x.mul (y.mul x)).smul _).pow n).mul x)
  rw [tr_transitive _ hm]
  simp only [moment,returns,fourSum_eq,← raw_product ((regular_orth H).rot k.a4),form_smul]
  dsimp only [a,b]
  ring

/-- The finite input from ru.nodes and long.dat. All other quantities in
this record are defined by the generators. -/
structure ReturnData (k : Generators H) where
  low : List ℝ
  high : List ℝ
  lowCount : low.length = 199
  highCount : high.length = 13
  sep : separated low high (cut r)
  trace : applyMoments (majorant low high (cut r)) (moment k) < 4555008/1000

theorem ReturnData.degree {k : Generators H} (D : ReturnData k) :
    (majorant D.low D.high (cut r)).natDegree ≤ 424 := by
  have e := majorant_degree D.low D.high (cut r)
  rwa [D.lowCount,D.highCount] at e

theorem ReturnData.rank {k : Generators H} (D : ReturnData k) :
    Fintype.card (highIndex (pairSym k) r) ≤ 4555 := by
  have e := two_count ((regular_orth H).rot k.a4) ((regular_orth H).rot k.b4)
    (canon H) (majorant D.low D.high (cut r)) (fun x => (majorant_bound D.sep x).1)
    (fun x => (majorant_bound D.sep x).2)
  have hm : (fun n => trB (canon H) (congOp (rotAvg (regular H k.a))
      (returnOp (rotAvg (regular H k.a)) (rotAvg (regular H k.b)) ^ n))) = moment k :=
    funext (return_trace k)
  rw [hm] at e
  have h : (Fintype.card (highIndex (pairSym k) r) : ℝ) < 4556 :=
    (lt_of_le_of_lt e D.trace).trans (by norm_num)
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

end
end Rubik
