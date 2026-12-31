import Cube.TwoGroup

/-!
# Integer return counts on an equitable partition

The input consists of the two class maps, the four-neighbour rows, the
starting class, and a permutation matching each row to the uncompressed
row. Repeated neighbours retain their multiplicities.
-/
namespace Rubik
noncomputable section

namespace ReturnTable
variable {H I J : Type} [Group H]

def row (g : H) (u : H → ℝ) (x : H) := ∑ i : Fin 4, u (x*g^i.val)

theorem four_row [Fintype H] (g : H) (v : Vec H) (x : H) :
    fourSum (regular H g) v x⁻¹ = row g (fun h => v h⁻¹) x := by
  simp only [fourSum,LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,
    PiLp.add_apply,regular_apply,row,Fin.sum_univ_four,mul_inv_rev]
  change _ = v ((x*g^(0:ℕ))⁻¹) + v ((x*g^(1:ℕ))⁻¹) +
    v ((x*g^(2:ℕ))⁻¹) + v ((x*g^(3:ℕ))⁻¹)
  rw [pow_zero,pow_one,pow_two,pow_succ,pow_two]
  rw [mul_one,mul_inv_rev x g,mul_inv_rev x (g*g),mul_inv_rev x (g*g*g),
    mul_inv_rev (g*g) g,mul_inv_rev g g,mul_assoc g⁻¹ g⁻¹ x⁻¹,
    mul_assoc g⁻¹ (g⁻¹*g⁻¹) x⁻¹,mul_assoc g⁻¹ g⁻¹ x⁻¹]

structure Data (k : Generators H) (I J : Type) where
  left : H → I
  right : H → J
  fromL : I → Fin 4 → J
  fromR : J → Fin 4 → I
  start : ∀ x, left x = left 1 ↔ ∃ i : Fin 4, x*k.a^i.val = 1
  distinct : Function.Injective (fun i : Fin 4 => k.a^i.val)
  nextL : ∀ x, ∃ e : Equiv.Perm (Fin 4), ∀ i : Fin 4,
    right (x*k.a^i.val) = fromL (left x) (e i)
  nextR : ∀ x, ∃ e : Equiv.Perm (Fin 4), ∀ i : Fin 4,
    left (x*k.b^i.val) = fromR (right x) (e i)

variable {k : Generators H} (D : Data k I J) [DecidableEq I]

def count : ℕ → I → ℕ
  | 0, x => if x = D.left 1 then 1 else 0
  | n+1, x => ∑ i, ∑ j, count n (D.fromR (D.fromL x i) j)

variable [Fintype H]

def raw (k : Generators H) (n : ℕ) : Vec H :=
  let a := fourSum (regular H k.a)
  let b := fourSum (regular H k.b)
  ((a*b)^n*a) (delta 1)

omit [DecidableEq I] in
theorem raw_step (k : Generators H) (n : ℕ) (x : H) :
    raw k (n+1) x⁻¹ = row k.a (row k.b (fun h => raw k n h⁻¹)) x := by
  simp only [raw,pow_succ',mul_assoc,Module.End.mul_apply,four_row]

theorem initial (x : H) : raw k 0 x⁻¹ = (count D 0 (D.left x) : ℝ) := by
  classical
  simp only [raw,pow_zero,one_mul,four_row,row,delta_val,inv_eq_one,count,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]
  by_cases h : D.left x = D.left 1
  · obtain ⟨i,hi⟩ := (D.start x).mp h
    rw [if_pos h,Finset.sum_eq_single i]
    · rw [if_pos hi]
    · intro j _ hji
      rw [if_neg]
      exact fun hj => hji (D.distinct (mul_left_cancel (hj.trans hi.symm)))
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun i _ => if_neg (fun hi => h ((D.start x).mpr ⟨i,hi⟩)))

theorem agrees (n : ℕ) (x : H) : raw k n x⁻¹ = (count D n (D.left x) : ℝ) := by
  induction n generalizing x with
  | zero => exact initial D x
  | succ n ih =>
    obtain ⟨a,ha⟩ := D.nextL x
    rw [raw_step,count]
    simp only [row,Nat.cast_sum,ih]
    apply Fintype.sum_equiv a
    intro i
    obtain ⟨b,hb⟩ := D.nextR (x*k.a^i.val)
    apply Fintype.sum_equiv b
    intro j
    rw [hb,ha]

theorem moment_eq (n : ℕ) :
    moment k n = (Fintype.card H:ℝ)/4 * (count D n (D.left 1) : ℝ) := by
  have h := agrees D n 1
  rw [inv_one] at h
  simp only [moment,returns,form,inner_delta']
  rw [← h]
  rfl

end ReturnTable
end
end Rubik
