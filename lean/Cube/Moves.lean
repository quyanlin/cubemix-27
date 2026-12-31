import Cube.Distance

/-! # Counting words in the half-turn metric -/
namespace Rubik
noncomputable section
open scoped BigOperators

abbrev Move := Face × Fin 3
abbrev Word := List Move
abbrev Raw (n : ℕ) := Fin n → Move

theorem moves_card : Fintype.card Move = 18 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem raw_card (n : ℕ) : Fintype.card (Raw n) = 18^n := by
  rw [Fintype.card_fun,moves_card,Fintype.card_fin]

def move (m : Move) : G := q m.1 ^ (m.2.val+1)
def undo (m : Move) : Move := (m.1,⟨2-m.2.val,by omega⟩)

theorem undo_involution : ∀ m : Move, undo (undo m) = m := by decide +kernel

theorem q_pow_four (f : Face) : q f ^ 4 = 1 := by
  simpa only [pow_succ',pow_zero,mul_one] using q_four f

theorem move_undo (m : Move) : move (undo m) = (move m)⁻¹ := by
  apply (inv_eq_of_mul_eq_one_right _).symm
  unfold move undo
  simp only [← pow_add]
  rw [show m.2.val+1+(2-m.2.val+1) = 4 by omega,q_pow_four]

/-- Apply moves left to right to a state, so later factors occur on the left. -/
def product : Word → G
  | [] => 1
  | m::w => product w * move m

def solvedBy (w : Word) : G := (product w)⁻¹

theorem append_product (u v : Word) : product (u++v) = product v * product u := by
  induction u with
  | nil => simp [product]
  | cons m u ih => rw [List.cons_append,product,product,ih,mul_assoc]

def inverseWord (u : Word) := u.reverse.map undo

theorem inverse_invol (u : Word) : inverseWord (inverseWord u) = u := by
  simp [inverseWord, List.map_reverse, List.map_map,Function.comp_def,undo_involution]

theorem inverse_length (u : Word) : (inverseWord u).length = u.length := by
  simp [inverseWord]

theorem inverse_product (u : Word) : product (inverseWord u) = solvedBy u := by
  induction u with
  | nil => simp [inverseWord,solvedBy,product]
  | cons m u ih =>
    rw [inverseWord,List.reverse_cons,List.map_append,append_product]
    change product [undo m] * product (inverseWord u) = _
    rw [ih,product,product,one_mul,move_undo,solvedBy,solvedBy,product,mul_inv_rev]

theorem solves_iff (w : Word) (x : G) : product w * x = 1 ↔ solvedBy w = x := by
  rw [solvedBy]
  exact ⟨inv_eq_of_mul_eq_one_right,fun h => by rw [← h,mul_inv_cancel]⟩

theorem walk_moves (u : G → ℝ) (x : G) :
    walk u x = (∑ m : Move, u (move m * x))/18 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_six,Fin.sum_univ_three,move,walk,total,faceSum]
  have aux (f : Face) :
      u (q f ^ 1 * x) + u (q f ^ 2 * x) + u (q f ^ 3 * x) = faceSum f u x := by
    simp only [pow_succ',pow_zero,mul_one,mul_assoc,faceSum]
  change _ = (u (q 0 ^ 1*x) + u (q 0 ^ 2*x) + u (q 0 ^ 3*x) +
    (u (q 1 ^ 1*x) + u (q 1 ^ 2*x) + u (q 1 ^ 3*x)) +
    (u (q 2 ^ 1*x) + u (q 2 ^ 2*x) + u (q 2 ^ 3*x)) +
    (u (q 3 ^ 1*x) + u (q 3 ^ 2*x) + u (q 3 ^ 3*x)) +
    (u (q 4 ^ 1*x) + u (q 4 ^ 2*x) + u (q 4 ^ 3*x)) +
    (u (q 5 ^ 1*x) + u (q 5 ^ 2*x) + u (q 5 ^ 3*x))) / 18
  rw [aux,aux,aux,aux,aux,aux]
  rfl

theorem p_succ (n : ℕ) (x : G) : p (n+1) x = (∑ m : Move, p n (move m*x))/18 := by
  rw [p,law_succ,P_apply,walk_moves]; rfl

open Classical in
def countSolutions (n : ℕ) (x : G) : ℝ :=
  ∑ u : Raw n, if solvedBy (List.ofFn u) = x then 1 else 0

theorem count_zero (x : G) : countSolutions 0 x = p 0 x := by
  classical
  rw [countSolutions,Fintype.sum_unique,p,law_zero,delta_val,List.ofFn_zero,solvedBy,product,
    inv_one]
  by_cases h : x = 1 <;> simp [h,eq_comm]

theorem count_step (n : ℕ) (x : G) :
    countSolutions (n+1) x = ∑ m : Move, countSolutions n (move m*x) := by
  classical
  let e : (Move × Raw n) ≃ Raw (n+1) := Fin.consEquiv fun _ => Move
  unfold countSolutions
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro u _
  have h : List.ofFn (e (m,u)) = m :: List.ofFn u := List.ofFn_cons m u
  have eq : solvedBy (List.ofFn (e (m,u))) = x ↔ solvedBy (List.ofFn u) = move m * x := by
    rw [h,solvedBy,product,mul_inv_rev,inv_mul_eq_iff_eq_mul,solvedBy]
  simp only [eq]

theorem p_count (n : ℕ) (x : G) : p n x = countSolutions n x / 18^n := by
  induction n generalizing x with
  | zero => rw [count_zero,pow_zero,div_one]
  | succ n ih =>
    rw [p_succ,count_step,pow_succ]
    simp_rw [ih]
    rw [← Finset.sum_div]
    ring

/-- Total variation is nonincreasing. The proof is for every n, including n=0. -/
theorem d_decreases (n : ℕ) : d (n+1) ≤ d n := by
  have h (x : G) : |p (n+1) x-1/N| ≤ (∑ m : Move, |p n (move m*x)-1/N|)/18 := by
    have h' : p (n+1) x-1/N = (∑ m : Move, (p n (move m*x)-1/N))/18 := by
      rw [p_succ,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,moves_card,nsmul_eq_mul]
      push_cast
      ring
    rw [h',abs_div,abs_of_pos (by norm_num : (0:ℝ)<18)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  unfold d
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Finset.sum_le_sum (fun x _ => h x)).trans
  rw [← Finset.sum_div,Finset.sum_comm]
  have e (m : Move) : (∑ x, |p n (move m*x)-1/N|) = ∑ x, |p n x-1/N| :=
    Equiv.sum_comp (Equiv.mulLeft (move m)) (fun x => |p n x-1/N|)
  simp only [e,Finset.sum_const,Finset.card_univ,moves_card,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem antitone_d : Antitone d := antitone_nat_of_succ_le d_decreases

end
end Rubik
