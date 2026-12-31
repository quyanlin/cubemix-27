import Cube.LowerObservation

/-!
# The shortcut used when only one trial is usually observed

The cancellation holds for every four-tuple. Exchangeability gives
the mean for the actual first trial. The sign is fixed before the trials.
-/
namespace Rubik
noncomputable section

namespace Shortcut

abbrev Four := Fin 4 → ℝ

def plus (v : Four) := ∑ j, posPart (v j)
def minus (v : Four) := ∑ j, posPart (-v j)
def overlap (v : Four) := min (plus v) (minus v)
def active (s : ℝ) (v : Four) := Finset.univ.filter (fun j => 0 < s*v j)
def K (s : ℝ) (v : Four) : ℝ := (active s v).card
def z (s : ℝ) (v : Four) (j : Fin 4) :=
  posPart (v j) - if 0 < s*v j then overlap v / K s v else 0

theorem empty_case {s : ℝ} (hs : s = 1 ∨ s = -1) {v : Four} (h : K s v = 0) :
    overlap v = 0 := by
  have none (i : Fin 4) : s*v i ≤ 0 := by
    by_contra! hi
    have ha : 0 < (active s v).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hp : 0 < K s v := Nat.cast_pos.mpr ha
    exact hp.ne' h
  have lo : 0 ≤ plus v := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hi : 0 ≤ minus v := Finset.sum_nonneg fun _ _ => le_max_right _ _
  rcases hs with rfl|rfl
  · have e : plus v = 0 := Finset.sum_eq_zero fun j _ =>
      max_eq_right (by simpa only [one_mul] using none j)
    rw [overlap,e,min_eq_left hi]
  · have e : minus v = 0 := Finset.sum_eq_zero fun j _ =>
      max_eq_right (by simpa only [neg_one_mul] using none j)
    rw [overlap,e,min_eq_right lo]

theorem total {s : ℝ} (hs : s = 1 ∨ s = -1) (v : Four) :
    ∑ j, z s v j = posPart (∑ j, v j) := by
  have pay : (∑ j, if 0 < s*v j then overlap v/K s v else 0) = overlap v := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change K s v * (overlap v / K s v) = overlap v
    by_cases h : K s v = 0
    · rw [empty_case hs h,zero_div,mul_zero]
    exact mul_div_cancel₀ _ h
  have d : plus v - minus v = ∑ j, v j := by
    rw [plus,minus,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [posPart_abs,posPart_abs,abs_neg]
    ring
  unfold z
  rw [Finset.sum_sub_distrib,pay,← d]
  change plus v - min (plus v) (minus v) = max (plus v - minus v) 0
  rcases le_total (plus v) (minus v) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

theorem permute (s : ℝ) (v : Four) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    z s (v ∘ π) i = z s v (π i) := by
  have hp : plus (v ∘ π) = plus v := Equiv.sum_comp π (fun j => posPart (v j))
  have hn : minus (v ∘ π) = minus v := Equiv.sum_comp π (fun j => posPart (-v j))
  have hk : K s (v ∘ π) = K s v := by
    have card (w : Four) : K s w = ∑ i, if 0 < s*w i then (1:ℝ) else 0 := by
      simp only [K,active,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [card,card]
    exact Equiv.sum_comp π (fun j => if 0 < s*v j then (1:ℝ) else 0)
  simp only [z,overlap,hp,hn,hk,Function.comp_apply]

theorem z_le (s : ℝ) (v : Four) (i : Fin 4) : z s v i ≤ posPart (v i) := by
  have hn : 0 ≤ overlap v := le_min
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  apply sub_le_self
  split
  · exact div_nonneg hn (Nat.cast_nonneg _)
  · exact le_rfl

end Shortcut

namespace Design
open Shortcut

variable {x : G} {D : Short x} (P : Design D)

def differences (w : P.law.Ω) : Four := fun i => 1 - P.hat i w

def Exchangeable : Prop := ∀ (π : Equiv.Perm (Fin 4)) (g : Four → ℝ),
  P.law.E (fun w => g (P.differences w ∘ π)) = P.law.E (fun w => g (P.differences w))

def Z (s : ℝ) (w : P.law.Ω) :=
  if 1 ≤ D.R then 0 else z s (P.differences w) 0

theorem four_average {s : ℝ} (hs : s = 1 ∨ s = -1) (w : P.law.Ω) :
    (1/4:ℝ) * ∑ i, z s (P.differences w) i = posPart (1-P.tilde w) := by
  rw [Shortcut.total hs]
  simp only [differences,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,tilde,posPart]
  push_cast
  rcases le_total (∑ i, P.hat i w) 4 with h|h
  · rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith),max_eq_right (by linarith),mul_zero]

theorem Z_mean (he : P.Exchangeable) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    P.law.E (P.Z s) = P.expected := by
  by_cases h : 1 ≤ D.R
  · rw [P.skip_eq h]
    exact (P.law.congr (fun w => if_pos h : ∀ w, P.Z s w = 0)).trans (P.law.const 0)
  let k := fun i w => z s (P.differences w) i
  have each (i : Fin 4) : P.law.E (k i) = P.law.E (P.Z s) := by
    have e := he (Equiv.swap 0 i) (fun v => z s v 0)
    simp only [permute,Equiv.swap_apply_left] at e
    exact e.trans (P.law.congr (fun w => (if_neg h).symm : ∀ w, z s (P.differences w) 0 = P.Z s w))
  unfold expected
  rw [← P.law.congr (P.four_average hs),
    P.law.times _ (fun w => ∑ i, k i w),P.law.sum k]
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem hat_ge (i : Fin 4) (w : P.law.Ω) : D.R ≤ P.hat i w := by
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg ((P.F k).L_nonneg _)
    (P.positive k (Nat.zero_lt_of_lt j.isLt) _ (P.member i k j w)).le

theorem Z_le (s : ℝ) (w : P.law.Ω) : P.Z s w ≤ posPart (1-D.R) := by
  unfold Z
  split
  · exact le_max_right _ _
  · apply (z_le _ _ _).trans
    exact max_le_max (sub_le_sub_left (P.hat_ge 0 w) _) le_rfl

end Design
end
end Rubik
