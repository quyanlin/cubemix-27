import Cube.Hermite

/-!
# Identifying the polynomial used in the moment calculation

An integer verifier may use any interpolation algorithm. Divisibility by
the two products and a degree bound identify its result uniquely. In
particular a repeated entry imposes the correct multiplicity.
-/
namespace Rubik
noncomputable section
open Polynomial

def nodeProduct : List ℝ → ℝ[X]
  | [] => 1
  | a :: l => (X-C a)*nodeProduct l

theorem nodeProduct_ne (l : List ℝ) : nodeProduct l ≠ 0 := by
  induction l with
  | nil => simp [nodeProduct]
  | cons a l ih => exact mul_ne_zero (X_sub_C_ne_zero a) ih

theorem nodeProduct_degree (l : List ℝ) : (nodeProduct l).natDegree = l.length := by
  induction l with
  | nil => simp [nodeProduct]
  | cons a l ih =>
    rw [nodeProduct,natDegree_mul (X_sub_C_ne_zero _) (nodeProduct_ne _),
      natDegree_X_sub_C,ih,List.length_cons,add_comm]

theorem nodeProduct_coprime {l h : List ℝ} {u : ℝ} (sep : separated l h u) :
    IsCoprime (nodeProduct l) (nodeProduct h) := by
  have atom (a : ℝ) (ha : a < u) (s : List ℝ) (hs : ∀ b ∈ s, u ≤ b) :
      IsCoprime (X-C a) (nodeProduct s) := by
    induction s with
    | nil => exact isCoprime_one_right
    | cons b s ih =>
      have hab := ha.trans_le (hs b (by simp))
      exact (isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr hab.ne))).mul_right
        (ih fun z hz => hs z (List.mem_cons_of_mem _ hz))
  induction l with
  | nil => exact isCoprime_one_left
  | cons a l ih =>
    exact (atom a (sep.1 a (by simp)) h sep.2).mul_left
      (ih ⟨fun z hz => sep.1 z (List.mem_cons_of_mem _ hz),sep.2⟩)

theorem node_divisibility {l h : List ℝ} {u : ℝ} (sep : separated l h u) :
    nodeProduct l ∣ interpolateStep l h ∧ nodeProduct h ∣ 1-interpolateStep l h := by
  induction l generalizing h with
  | nil => simp [nodeProduct,interpolateStep]
  | cons a l ih =>
    induction h with
    | nil => simp [nodeProduct,interpolateStep]
    | cons b h jh =>
      have hba := sub_pos.mpr ((sep.1 a (by simp)).trans_le (sep.2 b (by simp)))
      obtain ⟨il,ir⟩ := ih (h:=b::h)
        ⟨fun z hz => sep.1 z (List.mem_cons_of_mem _ hz),sep.2⟩
      obtain ⟨jl,jr⟩ := jh ⟨sep.1,fun z hz => sep.2 z (List.mem_cons_of_mem _ hz)⟩
      rw [interpolateStep]
      constructor
      · exact dvd_mul_of_dvd_right (dvd_add (mul_dvd_mul_left _ il)
          (dvd_mul_of_dvd_right jl _)) _
      · have inv : C (b-a)⁻¹ * (C b - C a) = (1 : ℝ[X]) := by
          rw [← C_sub,← C_mul,inv_mul_cancel₀ hba.ne',C_1]
        have e (p q : ℝ[X]) :
            1 - C (b-a)⁻¹ * ((X-C a) * p + (C b-X) * q) =
              C (b-a)⁻¹ * ((X-C a) * (1-p) - (X-C b) * (1-q)) := by
          linear_combination -inv
        rw [e]
        exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right ir _)
          (mul_dvd_mul_left _ jr)) _

theorem interpolate_unique {l h : List ℝ} {u : ℝ} (sep : separated l h u)
    {p : ℝ[X]} (deg : p.natDegree < l.length + h.length)
    (left : nodeProduct l ∣ p) (right : nodeProduct h ∣ 1-p) :
    p = interpolateStep l h := by
  obtain ⟨il,ir⟩ := node_divisibility sep
  by_contra ne
  have hh : nodeProduct h ∣ p-interpolateStep l h := by
    rw [show p-interpolateStep l h = (1-interpolateStep l h)-(1-p) by ring]
    exact dvd_sub ir right
  have hd := natDegree_le_of_dvd ((nodeProduct_coprime sep).mul_dvd
    (dvd_sub left il) hh) (sub_ne_zero.mpr ne)
  rw [natDegree_mul (nodeProduct_ne l) (nodeProduct_ne h),nodeProduct_degree,
    nodeProduct_degree] at hd
  have i := interpolate_degree l h (by omega)
  have up := natDegree_sub_le p (interpolateStep l h)
  omega

/-- The archive uses double nodes away from the cutoff and a simple node
at the cutoff. The result of the check can be substituted for the recurrence. -/
theorem majorant_unique {l h : List ℝ} {u : ℝ} (sep : separated l h u)
    {p : ℝ[X]} (deg : p.natDegree ≤ 2*(l.length+h.length))
    (left : nodeProduct (l++l) ∣ p) (right : nodeProduct (u::(h++h)) ∣ 1-p) :
    p = majorant l h u := by
  apply interpolate_unique (u:=u) _ _ left right
  · simp only [separated,List.mem_append,List.mem_cons,or_self]
    exact ⟨sep.1,fun z hz => hz.elim (fun e => e.ge) (sep.2 z)⟩
  · simp only [List.length_cons,List.length_append]
    omega

end
end Rubik
