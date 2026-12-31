import Cube.Gram

/-! # Spectral projection and the Hilbert--Schmidt error on the pair group -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : Op V} [Group H] [Fintype H]

def spectralCut (h : A.IsSymmetric) (u : ℝ) : Op V :=
  (eigB h).toBasis.constr ℝ fun i => if u ≤ eigL h i then eigB h i else 0

theorem cut_basis (h : A.IsSymmetric) (u : ℝ) (i : Idx V) :
    spectralCut h u (eigB h i) = if u ≤ eigL h i then eigB h i else 0 :=
  (eigB h).toBasis.constr_basis ℝ _ i

theorem cut_trace_error (h : A.IsSymmetric) (B : Op V) :
    hs2 (eigB h) (spectralCut h r - B) =
      (Fintype.card (highIndex h r) : ℝ) -
        2 * (trB (eigB h) B - Mode.leakage h B) + hs2 (eigB h) B := by
  classical
  have n : (Fintype.card (highIndex h r) : ℝ) =
      ∑ i, if r ≤ eigL h i then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
    unfold highIndex
    rw [Fintype.card_subtype]
  rw [n,trB,Mode.leakage,hs2,hs2,← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.sub_apply,norm_sub_sq_real,cut_basis]
  split
  · rw [(eigB h).orthonormal.norm_eq_one,real_inner_comm,form]
    ring
  · rw [norm_zero,inner_zero_left]
    ring

/-- The high spectral projection only has to be approximated on the
two-face regular representation. -/
theorem cut_order (h : A.IsSymmetric) (k : ∀ x, form A x ≤ ⟪x,x⟫) (x : V) :
    form A x ≤ r * ⟪x,x⟫ + (1-r) * form (spectralCut h r) x := by
  let l : Idx V → ℝ := fun i => if r ≤ eigL h i then 1 else 0
  have b (i : Idx V) : spectralCut h r (eigB h i) = l i • eigB h i := by
    rw [cut_basis]
    unfold l
    split <;> simp
  rw [diag_sum _ _ _ (eigEq h),diag_sum _ _ _ b,real_inner_self_eq_norm_sq,
    ← parseval (eigB h) x,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hu := k (eigB h i)
  rw [form_eig (eigEq h i),onb_self,mul_one] at hu
  unfold l
  split
  · linarith
  · next hn => linarith [not_le.mp hn]

abbrev Modes (H : Type) [Group H] := Fin 13 → Mode H

def combined (m : Modes H) (g : H) := ∑ j, (m j).coeff g

def grams (m : Modes H) := mix (regular H) (combined m)

theorem grams_eq (m : Modes H) : grams m = ∑ j, (m j).gram := by
  unfold grams Mode.gram mix combined
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]

theorem grams_form (m : Modes H) (x : Vec H) :
    form (grams m) x = ∑ j, form (m j).gram x := by
  rw [grams_eq]
  simp only [form,LinearMap.sum_apply,sum_inner]

def massGram (m : Modes H) := ∑ j, (m j).γ * ‖(m j).ξ‖^2
def tailGram (k : Generators H) (m : Modes H) := ∑ j, (m j).error k
def squareGram (m : Modes H) := (Fintype.card H:ℝ) * ∑ g, (combined m g)^2
def tolerance : ℝ := 1/1000000000

theorem grams_trace {I : Type} [Fintype I] (m : Modes H) (b : ONB I (Vec H)) :
    trB b (grams m) = massGram m := by
  simp only [trB,grams_form,massGram]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (m j).tr b

theorem grams_leakage (k : Generators H) (m : Modes H) :
    Mode.leakage (pairSym k) (grams m) ≤ tailGram k m := by
  calc
    _ = ∑ j, Mode.leakage (pairSym k) (m j).gram := by
      unfold Mode.leakage
      rw [Finset.sum_comm (f:=fun j i =>
        if r ≤ eigL (pairSym k) i then 0 else form (m j).gram (eigB (pairSym k) i))]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp [grams_form]
    _ ≤ _ := Finset.sum_le_sum fun j _ => (m j).leakage_le k

theorem grams_hs {I : Type} [Fintype I] (m : Modes H) (b : ONB I (Vec H)) :
    hs2 b (grams m) = squareGram m :=
  (hs_change b (canon H) _).trans (mix_hs (combined m))

/-- An inequality of the input coefficients, involving no unknown eigenvalues. -/
def GramCheck (k : Generators H) (m : Modes H) :=
  4555 - 2 * (massGram m - tailGram k m) + squareGram m < tolerance^2

theorem close_gram {k : Generators H} {m : Modes H} (D : ReturnData k) (e : GramCheck k m) :
    hs2 (eigB (pairSym k)) (spectralCut (pairSym k) r - grams m) < tolerance^2 := by
  rw [cut_trace_error,grams_trace,grams_hs]
  have rank : (Fintype.card (highIndex (pairSym k) r):ℝ) ≤ 4555 := by exact_mod_cast D.rank
  unfold GramCheck at e
  linarith [grams_leakage k m]

theorem regular_bound {k : Generators H} {m : Modes H} (D : ReturnData k) (e : GramCheck k m)
    (x : Vec H) : form (paired k (regular H)) x ≤
    r * ⟪x,x⟫ + (1-r) * (tolerance * ⟪x,x⟫ + form (grams m) x) := by
  have a := cut_order (pairSym k) ((regular_orth H).pair_bound k) x
  have b := hs_form _ _ (by norm_num [tolerance] : 0 ≤ tolerance) (close_gram D e).le x
  rw [form_sub] at b
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp b)
    (show 0 ≤ 1-r by norm_num [r])))

end
end Rubik
