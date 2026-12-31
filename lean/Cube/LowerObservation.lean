import Cube.TheTwentySeven

/-!
# The mean of the lower observation

A uniform inverse scramble has the same word law as a uniform scramble.
We work directly with that inverse word. The edge control is centered by
the transition operator, without making assumptions on cube coordinates.
-/
namespace Rubik
noncomputable section
open Reduction
open RealInnerProductSpace
open scoped InnerProductSpace

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem face_eigen_table : ∀ i : Fin 3, ∀ a b c : Face,
    eighteen (faceScore i.val) (a,b,c) = 16 * faceScore i.val (a,b,c) := by
  decide +kernel

def edgeObservable (i : ℕ) (s : Slot) (x : G) : ℝ := faceScore i (x.val s)

theorem contrast_center (a : Face) (s : Slot) :
    ∑ x, edgeObservable (ax a) s x = 0 := by
  let f := edgeObservable (ax a) s
  have h (g : Face) (x : G) :
      faceSum g f x = ((three (faceScore (ax a)) g (x.val s)) : ℝ) := by
    simp only [three,Int.cast_add]
    rfl
  have e : P (vec f) = (8/9:ℝ) • vec f := by
    apply PiLp.ext
    intro x
    have hp := congrArg (Int.cast : Int → ℝ)
      (face_eigen_table (which a) (x.val s).1 (x.val s).2.1 (x.val s).2.2)
    change ((eighteen (faceScore (ax a)) (x.val s) : Int) : ℝ) =
      ((16 * faceScore (ax a) (x.val s) : Int) : ℝ) at hp
    rw [P_apply]
    change walk f x = (8/9) * f x
    simp only [walk,total,h]
    simp only [eighteen,Int.cast_add,Int.cast_mul,Int.cast_ofNat] at hp
    rw [hp]
    unfold f edgeObservable
    ring
  have hs := P_sym (ones G) (vec f)
  rw [P_const,e,real_inner_smul_right,ones_inner] at hs
  change ∑ x, vec f x = 0
  linarith

theorem edge_center : unifMean edgeTotal = 0 := by
  rw [unifMean]
  unfold edgeTotal
  rw [Finset.sum_comm]
  suffices (∑ a : Face, ∑ x : G, ∑ b : Face,
      if ax a < ax b then edgeContrast x a b else 0) = 0 by rw [this,mul_zero]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  by_cases t : ax a < ax b
  · simp only [t,if_true,edgeContrast,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((contrast_center a (a,b,b)).trans (contrast_center b (a,b,b)).symm)
  · simp [t]

theorem edge_bound (x : G) : |edgeTotal x| ≤ 24 := by
  have lim (i : ℕ) (s : Slot) : |(faceScore i s : ℝ)| ≤ 1 := by
    unfold faceScore
    split_ifs <;> norm_num
  have lim2 (a b : Face) : |edgeContrast x a b| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (lim _ _) (lim _ _)).trans (by norm_num))
  have cnt : (∑ a : Face, ∑ b : Face, if ax a < ax b then (2:ℝ) else 0) = 24 := by
    have j : (3 : Face).val = 3 := rfl
    have k : (4 : Face).val = 4 := rfl
    have l : (5 : Face).val = 5 := rfl
    norm_num [Fin.sum_univ_six,ax,j,k,l]
  rw [edgeTotal,← cnt]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  split
  · exact lim2 a b
  · exact (abs_zero).le

namespace Law

def UniformOn (P : Law) {I : Type} [Fintype I] [DecidableEq I] (u : P.Ω → I) :=
  ∀ i : I, (∑ w, if u w = i then P.pr w else 0) = 1 / Fintype.card I

theorem UniformOn.mean {P : Law} {I : Type} [Fintype I] [DecidableEq I]
    {u : P.Ω → I} (h : P.UniformOn u) (f : I → ℝ) :
    P.E (fun w => f (u w)) = (1/(Fintype.card I:ℝ)) * ∑ i, f i := by
  rw [Finset.mul_sum]
  exact P.marginal Finset.univ u _ (by simp) (fun i _ => h i) f

open Classical in
theorem uniform_cube {P : Law} {x : P.Ω → G} (h : P.UniformOn x) (f : G → ℝ) :
    P.E (fun w => f (x w)) = unifMean f := h.mean f

end Law

def rawMean (n : ℕ) (f : Raw n → ℝ) := (1 / 18^n) * ∑ u, f u

theorem word_readout (n : ℕ) (f : G → ℝ) :
    rawMean n (fun u => f (solvedBy (List.ofFn u))) = ∑ x, p n x * f x := by
  classical
  simp only [rawMean,p_count,countSolutions,div_eq_inv_mul, mul_one, mul_assoc]
  simp only [Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp

def predictor (g : Shape → ℝ) (u : Raw 26) := g (shape (reduce (List.ofFn u)))

def H (S : Search) (g : Shape → ℝ) (u : Raw 26) (y : G) :=
  inSet (event26 S) (solvedBy (List.ofFn u)) - inSet (event26 S) y -
  predictor g u + rawMean 26 (predictor g) + (1/100)*edgeTotal y

open Classical in
theorem H_mean (S : Search) (g : Shape → ℝ) {P : Law}
    {w : P.Ω → Raw 26} {x : P.Ω → G} (hw : P.UniformOn w) (hx : P.UniformOn x) :
    P.E (fun i => H S g (w i) (x i)) = L26 S := by
  have raw (f : Raw 26 → ℝ) : P.E (fun i => f (w i)) = rawMean 26 f := by
    rw [hw.mean,raw_card,rawMean]
    norm_num
  let y := fun i => inSet (event26 S) (solvedBy (List.ofFn (w i)))
  let z := fun i => inSet (event26 S) (x i)
  let v := fun i => predictor g (w i)
  let c := fun i => edgeTotal (x i)
  have h1 : P.E y = ∑ t, p 26 t * inSet (event26 S) t :=
    (raw (fun u => inSet (event26 S) (solvedBy (List.ofFn u)))).trans (word_readout _ _)
  have h2 : P.E z = unifMean (inSet (event26 S)) := Law.uniform_cube hx _
  have h3 : P.E v = rawMean 26 (predictor g) := raw _
  have h4 : P.E c = 0 := (Law.uniform_cube hx edgeTotal).trans edge_center
  unfold H
  rw [P.add (fun i => y i - z i - v i + rawMean 26 (predictor g)) (fun i => 1/100*c i),
    P.add (fun i => y i - z i - v i) (fun _ => rawMean 26 (predictor g)),
    P.sub (fun i => y i - z i) v,P.sub y z,P.const,P.times _ c,h1,h2,h3,h4]
  unfold L26 lower
  ring

theorem H_floor (S : Search) (g : Shape → ℝ) (hg : ∀ s, g s ∈ Set.Icc (0:ℝ) 1)
    (u : Raw 26) (y : G) : -(224/100:ℝ) ≤ H S g u y := by
  have hc : 0 ≤ rawMean 26 (predictor g) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (hg _).1)
  have ha (z : G) : inSet (event26 S) z ∈ Set.Icc (0:ℝ) 1 := by
    unfold inSet
    split <;> simp
  have hu : predictor g u ≤ 1 := (hg _).2
  unfold H
  linarith [(ha (solvedBy (List.ofFn u))).1,(ha y).2,(abs_le.mp (edge_bound y)).1]

end
end Rubik
