import Cube.Hilbert
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# A polynomial majorant for a spectral step

The recursion is the two-colour form of polynomial interpolation. It accepts
repeated nodes. Signs of the two factorizations below replace a Rolle count.
-/
namespace Rubik
noncomputable section
open Polynomial

def interpolateStep : List ℝ → List ℝ → ℝ[X]
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: as, b :: bs =>
    C (b-a)⁻¹ * ((X-C a) * interpolateStep as (b :: bs) +
      (C b-X) * interpolateStep (a :: as) bs)
termination_by l h => l.length + h.length
decreasing_by all_goals simp

theorem interpolate_degree (l h : List ℝ) (hn : 0 < l.length + h.length) :
    (interpolateStep l h).natDegree + 1 ≤ l.length + h.length := by
  induction l generalizing h with
  | nil => simpa [interpolateStep] using hn
  | cons a l ih =>
    induction h with
    | nil => simp [interpolateStep]
    | cons b h jh =>
      have hl := ih (b::h) (by simp)
      have hh := jh (by simp)
      have hm : (C b-X : ℝ[X]).natDegree ≤ 1 := by
        apply (natDegree_sub_le _ _).trans
        simp
      have h1 := natDegree_mul_le (p:=X-C a) (q:=interpolateStep l (b::h))
      have h2 := natDegree_mul_le (p:=C b-X) (q:=interpolateStep (a::l) h)
      rw [natDegree_X_sub_C] at h1
      rw [interpolateStep]
      apply le_trans (Nat.succ_le_succ (natDegree_C_mul_le _ _))
      apply le_trans (Nat.succ_le_succ (natDegree_add_le _ _))
      simp only [List.length_cons] at *
      omega

def separated (l h : List ℝ) (u : ℝ) : Prop := (∀ a ∈ l, a < u) ∧ (∀ b ∈ h, u ≤ b)

theorem interpolate_factors (l h : List ℝ) (u x : ℝ) (sep : separated l h u) :
    (x ≤ u → ∃ c : ℝ, 0 ≤ c ∧ (interpolateStep l h).eval x =
      (l.map (x-·)).prod * c) ∧
    (u ≤ x → ∃ c : ℝ, 0 ≤ c ∧ 1 - (interpolateStep l h).eval x =
      (h.map (·-x)).prod * c) := by
  induction l generalizing h with
  | nil =>
    constructor
    · exact fun _ => ⟨1,zero_le_one,by simp [interpolateStep]⟩
    · exact fun _ => ⟨0,le_rfl,by simp [interpolateStep]⟩
  | cons a l ih =>
    induction h with
    | nil =>
      constructor
      · exact fun _ => ⟨0,le_rfl,by simp [interpolateStep]⟩
      · exact fun _ => ⟨1,zero_le_one,by simp [interpolateStep]⟩
    | cons b h jh =>
      have ha := sep.1 a (by simp)
      have hb := sep.2 b (by simp)
      have den := sub_pos.mpr (ha.trans_le hb)
      obtain ⟨il,ir⟩ := ih (b::h)
        ⟨fun z hz => sep.1 z (List.mem_cons_of_mem _ hz),sep.2⟩
      obtain ⟨jl,jr⟩ := jh ⟨sep.1,fun z hz => sep.2 z (List.mem_cons_of_mem _ hz)⟩
      rw [interpolateStep]
      simp only [eval_mul,eval_add,eval_sub,eval_X,eval_C,List.map_cons,List.prod_cons]
      constructor
      · intro hx
        obtain ⟨c,hc,ec⟩ := il hx
        obtain ⟨d,hd,ed⟩ := jl hx
        refine ⟨(b-a)⁻¹ * (c+(b-x)*d),mul_nonneg (inv_nonneg.mpr den.le)
          (add_nonneg hc (mul_nonneg (sub_nonneg.mpr (hx.trans hb)) hd)),?_⟩
        rw [ec,ed,List.map_cons,List.prod_cons]
        ring
      · intro hx
        obtain ⟨c,hc,ec⟩ := ir hx
        obtain ⟨d,hd,ed⟩ := jr hx
        refine ⟨(b-a)⁻¹ * ((x-a)*c+d),mul_nonneg (inv_nonneg.mpr den.le)
          (add_nonneg (mul_nonneg (sub_nonneg.mpr (ha.le.trans hx)) hc) hd),?_⟩
        rw [List.map_cons,List.prod_cons] at ec
        have e : (b-a)⁻¹ * (b-a) = 1 := inv_mul_cancel₀ den.ne'
        linear_combination (b-a)⁻¹ * (x-a) * ec + (b-a)⁻¹ * (b-x) * ed - e

def majorant (l h : List ℝ) (u : ℝ) :=
  interpolateStep (l++l) (u :: (h++h))

theorem majorant_degree (l h : List ℝ) (u : ℝ) :
    (majorant l h u).natDegree ≤ 2*(l.length+h.length) := by
  have hh := interpolate_degree (l++l) (u :: (h++h)) (by simp)
  simp only [List.length_cons,List.length_append] at hh
  unfold majorant
  omega

theorem majorant_bound {l h : List ℝ} {u : ℝ} (sep : separated l h u) (x : ℝ) :
    0 ≤ (majorant l h u).eval x ∧ (u ≤ x → 1 ≤ (majorant l h u).eval x) := by
  have hs : separated (l++l) (u::(h++h)) u := by
    simp only [separated, List.mem_append,List.mem_cons,or_self]
    exact ⟨sep.1,fun z hz => hz.elim (fun e => e.ge) (sep.2 z)⟩
  obtain ⟨h1,h2⟩ := interpolate_factors _ _ _ x hs
  unfold majorant
  have high (hu : u ≤ x) : 1 ≤ (interpolateStep (l++l) (u::(h++h))).eval x := by
    obtain ⟨c,hc,ec⟩ := h2 hu
    rw [List.map_cons,List.prod_cons,List.map_append,List.prod_append] at ec
    rw [← sub_nonpos,ec]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (mul_self_nonneg _)) hc
  refine ⟨?_,high⟩
  rcases le_total u x with h|h
  · exact zero_le_one.trans (high h)
  obtain ⟨c,hc,ec⟩ := h1 h
  rw [ec,List.map_append,List.prod_append]
  exact mul_nonneg (mul_self_nonneg _) hc

end
end Rubik
