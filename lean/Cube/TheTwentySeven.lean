import Cube.Search

/-!
# The 27

Every expectation below is a finite sum. A joint law for the four trials
and all selected prefixes is allowed to have arbitrary dependence. The
only probabilistic input to the comparison is the marginal of each draw.
-/
namespace Rubik
noncomputable section
open Reduction

structure Law where
  Ω : Type
  [fin : Fintype Ω]
  pr : Ω → ℝ
  nonneg : ∀ w, 0 ≤ pr w
  total : ∑ w, pr w = 1

attribute [instance] Law.fin

namespace Law

def E (P : Law) (f : P.Ω → ℝ) : ℝ := ∑ w, P.pr w * f w

variable (P : Law)

theorem const (a : ℝ) : P.E (fun _ => a) = a := by
  rw [E,← Finset.sum_mul,P.total,one_mul]

theorem add (u v : P.Ω → ℝ) : P.E (fun w => u w + v w) = P.E u + P.E v := by
  simp only [E,mul_add,Finset.sum_add_distrib]

theorem sub (u v : P.Ω → ℝ) : P.E (fun w => u w - v w) = P.E u - P.E v := by
  simp only [E,mul_sub,Finset.sum_sub_distrib]

theorem times (a : ℝ) (u : P.Ω → ℝ) : P.E (fun w => a * u w) = a * P.E u := by
  rw [E,E,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum {J : Type} [Fintype J] (u : J → P.Ω → ℝ) :
    P.E (fun w => ∑ i, u i w) = ∑ i, P.E (u i) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mono {u v : P.Ω → ℝ} (h : ∀ w, u w ≤ v w) : P.E u ≤ P.E v :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (P.nonneg w)

theorem congr {u v : P.Ω → ℝ} (h : ∀ w, u w = v w) : P.E u = P.E v :=
  congrArg P.E (funext h)

/-- Summation by fibers of the marginal law. -/
theorem marginal {I : Type} [DecidableEq I] (s : Finset I) (draw : P.Ω → I)
    (q : I → ℝ) (hs : ∀ w, draw w ∈ s)
    (hq : ∀ i ∈ s, ∑ w, (if draw w = i then P.pr w else 0) = q i)
    (f : I → ℝ) :
    P.E (fun w => f (draw w)) = ∑ i ∈ s, q i * f i := by
  calc
    _ = ∑ w, ∑ i ∈ s, (if draw w = i then P.pr w else 0) * f i := by
      rw [E]
      apply Finset.sum_congr rfl
      intro w _
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,if_pos (hs w)]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul,hq _ hi]

theorem importance {I : Type} [DecidableEq I] (s : Finset I) (draw : P.Ω → I)
    (q : I → ℝ) (hs : ∀ w, draw w ∈ s)
    (hq : ∀ i ∈ s, ∑ w, (if draw w = i then P.pr w else 0) = q i)
    (hp : ∀ i ∈ s, 0 < q i) (f : I → ℝ) :
    P.E (fun w => f (draw w) / q (draw w)) = ∑ i ∈ s, f i := by
  rw [P.marginal s draw q hs hq (fun i => f i / q i)]
  exact Finset.sum_congr rfl fun i hi => mul_div_cancel₀ _ (hp i hi).ne'

theorem shortfall (u : P.Ω → ℝ) (a : ℝ) (h : P.E u ≤ a) :
    posPart (1-a) ≤ P.E (fun w => posPart (1-u w)) := by
  apply max_le
  · have h1 : P.E (fun w => 1-u w) ≤ P.E (fun w => posPart (1-u w)) :=
      P.mono (fun _ => le_max_left _ _)
    rw [P.sub (fun _ => 1) u,P.const] at h1
    exact (sub_le_sub_left h 1).trans h1
  · exact Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (le_max_right _ _)

end Law

/-- All design choices can depend on the fixed initial search at x. -/
structure Design {x : G} (D : Short x) where
  F : Long x
  law : Law
  B : Depth → ℕ
  skip : 1 ≤ D.R → ∀ k, B k = 0
  q : Depth → Word → ℝ
  draw : Fin 4 → (k : Depth) → Fin (B k) → law.Ω → Word
  member : ∀ a k j w, draw a k j w ∈ (F k).labels
  positive : ∀ k, 0 < B k → ∀ u ∈ (F k).labels, 0 < q k u
  marginal : ∀ a k j, ∀ u ∈ (F k).labels,
    (∑ w, if draw a k j w = u then law.pr w else 0) = q k u

namespace Design

variable {x : G} {D : Short x} (P : Design D)

def term (a : Fin 4) (k : Depth) (j : Fin (P.B k)) (w : P.law.Ω) :=
  (P.F k).L (P.draw a k j w) / P.q k (P.draw a k j w)

def layer (a : Fin 4) (k : Depth) (w : P.law.Ω) :=
  (1 / (P.B k:ℝ)) * ∑ j, P.term a k j w

def hat (a : Fin 4) (w : P.law.Ω) := D.R + ∑ k, P.layer a k w

def tilde (w : P.law.Ω) := (1/4 : ℝ) * ∑ a, P.hat a w

def expected := P.law.E (fun w => posPart (1-P.tilde w))

theorem term_eq (a : Fin 4) (k : Depth) (j : Fin (P.B k)) :
    P.law.E (P.term a k j) = ∑ u ∈ (P.F k).labels, (P.F k).L u :=
  P.law.importance _ _ _ (P.member a k j) (P.marginal a k j)
    (P.positive k (Nat.zero_lt_of_lt j.isLt)) _

theorem layer_eq (a : Fin 4) (k : Depth) :
    P.law.E (P.layer a k) = if P.B k = 0 then 0 else ∑ u ∈ (P.F k).labels, (P.F k).L u := by
  unfold layer
  rw [P.law.times _ (fun w => ∑ j, P.term a k j w),
    P.law.sum (P.term a k)]
  simp only [P.term_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  split
  · next h => simp [h]
  · next h =>
    rw [← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h),one_mul]

theorem layer_le (a : Fin 4) (k : Depth) :
    P.law.E (P.layer a k) ≤ ∑ u ∈ (P.F k).labels, (P.F k).L u := by
  rw [P.layer_eq]
  split
  · exact Finset.sum_nonneg fun u _ => (P.F k).L_nonneg _
  · exact le_rfl

theorem hat_le (a : Fin 4) : P.law.E (P.hat a) ≤ density 27 x := by
  unfold hat
  rw [P.law.add (fun _ => D.R) (fun w => ∑ k, P.layer a k w),
    P.law.const,P.law.sum (P.layer a)]
  exact (add_le_add le_rfl (Finset.sum_le_sum fun k _ => P.layer_le a k)).trans
    (prefix_budget D P.F)

theorem tilde_le : P.law.E P.tilde ≤ density 27 x := by
  unfold tilde
  rw [P.law.times _ (fun w => ∑ a, P.hat a w),P.law.sum P.hat]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) fun a _ => P.hat_le a) (by norm_num))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem expected_bound : posPart (1-density 27 x) ≤ P.expected :=
  P.law.shortfall _ _ P.tilde_le

theorem skip_eq (h : 1 ≤ D.R) : P.expected = 0 := by
  have he (a : Fin 4) (w : P.law.Ω) : P.hat a w = D.R := by
    have e (k : Depth) : P.layer a k w = 0 := by
      rw [layer,Nat.cast_eq_zero.mpr (P.skip h k),div_zero,zero_mul]
    simp only [hat,e,Finset.sum_const_zero,add_zero]
  have hm (w : P.law.Ω) : posPart (1-P.tilde w) = 0 := by
    have ht : P.tilde w = D.R := by
      simp only [tilde,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
    rw [ht,posPart,max_eq_right (sub_nonpos.mpr h)]
  exact (P.law.congr hm).trans (P.law.const 0)

end Design

abbrev Protocol (S : Search) := ∀ x, Design (S x)

def U27 {S : Search} (P : Protocol S) := unifMean fun x => (P x).expected

theorem upper27 {S : Search} (P : Protocol S) : d 27 ≤ U27 P := by
  rw [d_shortfall]
  exact mean_mono fun x => (P x).expected_bound

theorem theTwentySeven (S : Search) (P : Protocol S) :
    L26 S ≤ d 26 ∧ d 27 ≤ U27 P := ⟨lower26 S,upper27 P⟩

/-- Deterministic implication only. No Monte Carlo decision is made here. -/
theorem crossing {S : Search} {P : Protocol S}
    (hl : 1/4 < L26 S) (hu : U27 P ≤ 1/4) :
    IsLeast {n : ℕ | d n ≤ 1/4} 27 := by
  refine ⟨(upper27 P).trans hu,?_⟩
  intro n hn
  by_contra h
  have le : n ≤ 26 := by omega
  exact (not_le_of_gt (hl.trans_le (lower26 S))) ((antitone_d le).trans hn)

end
end Rubik
