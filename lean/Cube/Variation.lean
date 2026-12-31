import Cube.Shapes

/-! # Exact shortfall, discrepancy and reduced-word mass identities -/
namespace Rubik
noncomputable section
open scoped symmDiff
open Classical

def density (n : ℕ) (x : G) := N * p n x
def ideal (n : ℕ) := {x : G | 1 < density n x}
def posPart (a : ℝ) := max a 0
def unifMean (f : G → ℝ) := (1/N) * ∑ x, f x
def inSet (A : Set G) (x : G) : ℝ := if x ∈ A then 1 else 0
def lower (n : ℕ) (A : Set G) :=
  (∑ x, p n x * inSet A x) - unifMean (inSet A)

theorem mean_mono {f g : G → ℝ} (h : ∀ x, f x ≤ g x) : unifMean f ≤ unifMean g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (div_nonneg zero_le_one N_pos.le)

theorem mean_one : unifMean (fun _ => 1) = 1 := by
  simp only [unifMean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact div_mul_cancel₀ _ N_ne

theorem centered_sum (n : ℕ) : ∑ x, (p n x-1/N) = 0 := by
  rw [Finset.sum_sub_distrib,sum_p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change 1-N*(1/N) = 0
  rw [mul_comm,div_mul_cancel₀ _ N_ne,sub_self]

theorem scaled (n : ℕ) (x : G) : density n x-1 = N * (p n x-1/N) := by
  rw [density,mul_sub,mul_one_div_cancel N_ne]

theorem scaled_abs (n : ℕ) (x : G) : (1/N)*|density n x - 1| = |p n x-1/N| := by
  rw [scaled,abs_mul,abs_of_pos N_pos,← mul_assoc,div_mul_cancel₀ _ N_ne,one_mul]

theorem posPart_abs (a : ℝ) : posPart a = (|a| + a)/2 := by
  rcases le_total 0 a with h|h
  · rw [posPart,max_eq_left h,abs_of_nonneg h]; ring
  · rw [posPart,max_eq_right h,abs_of_nonpos h]; ring

theorem d_shortfall (n : ℕ) : d n = unifMean (fun x => posPart (1-density n x)) := by
  have e (x : G) : 1/N*posPart (1-density n x) =
      (|p n x-1/N| - (p n x-1/N))/2 := by
    rw [posPart_abs,abs_sub_comm,← neg_sub (density n x) 1]
    have h : (1/N)*(density n x - 1) = p n x - 1/N := by
      rw [scaled,← mul_assoc,div_mul_cancel₀ _ N_ne,one_mul]
    linarith only [scaled_abs n x,h]
  rw [unifMean,Finset.mul_sum]
  simp only [e,← Finset.sum_div]
  rw [Finset.sum_sub_distrib,centered_sum,d]
  ring

theorem ideal_test (n : ℕ) (x : G) : x ∈ ideal n ↔ 1/N < p n x := by
  change 1 < N * p n x ↔ _
  rw [div_lt_iff₀ N_pos,mul_comm]

theorem loss_at (n : ℕ) (A : Set G) (x : G) :
    (1/2)*|p n x-1/N| + (1/2)*(p n x-1/N) - (p n x - 1/N) * inSet A x =
    1/N * (inSet (A ∆ ideal n) x * |density n x-1|) := by
  rw [mul_left_comm, scaled_abs]
  by_cases h : 1/N < p n x
  · have hh := (ideal_test n x).mpr h
    rw [abs_of_pos (sub_pos.mpr h)]
    by_cases ha : x ∈ A <;> simp [inSet,Set.mem_symmDiff,ha,hh] <;> ring
  · have hh := mt (ideal_test n x).mp h
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    by_cases ha : x ∈ A <;> simp [inSet,Set.mem_symmDiff,ha,hh] <;> ring

theorem lower_exact (n : ℕ) (A : Set G) :
    d n - lower n A = unifMean (fun x => inSet (A ∆ ideal n) x * |density n x-1|) := by
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => loss_at n A x)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    centered_sum,← Finset.mul_sum] at h
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  unfold d lower unifMean
  linarith

theorem lower_le (n : ℕ) (A : Set G) : lower n A ≤ d n := by
  rw [← sub_nonneg,lower_exact]
  apply mul_nonneg (div_nonneg zero_le_one N_pos.le)
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by unfold inSet; split <;> norm_num)
    (abs_nonneg _)

theorem lower_ideal (n : ℕ) : lower n (ideal n) = d n := by
  have e := lower_exact n (ideal n)
  simp [unifMean,inSet,Set.mem_symmDiff] at e
  linarith

theorem max_event (n : ℕ) : IsGreatest (Set.range (lower n)) (d n) := by
  refine ⟨⟨ideal n,lower_ideal n⟩,?_⟩
  rintro _ ⟨A,rfl⟩
  exact lower_le _ _

namespace Reduction

def mass (n : ℕ) (s : Finset Stack) := ∑ w ∈ s, weight n w

theorem mass_nonneg (n : ℕ) (s : Finset Stack) : 0 ≤ mass n s :=
  Finset.sum_nonneg fun w _ => weight_nonneg n w

theorem mass_raw (n : ℕ) (s : Finset Stack) :
    mass n s = (N/18^n) * ∑ u : Raw n, if reduce (List.ofFn u) ∈ s then 1 else 0 := by
  simp only [mass,weight,stackCount,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]

theorem density_raw (n : ℕ) (x : G) :
    density n x = (N/18^n) * ∑ u : Raw n, if target (reduce (List.ofFn u)) = x
      then 1 else 0 := by
  simp only [density,p_count,target_reduce,countSolutions]
  ring

/-- There is no need for the search to return all the solutions. -/
theorem mass_le (n : ℕ) (x : G) (s : Finset Stack) (h : ∀ w ∈ s, target w = x) :
    mass n s ≤ density n x := by
  rw [mass_raw,density_raw]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg N_pos.le (by positivity))
  apply Finset.sum_le_sum
  intro u _
  split
  · next hn => rw [if_pos (h _ hn)]
  · split <;> norm_num

def supportAt (n : ℕ) (x : G) :=
  (Finset.univ.image fun u : Raw n => reduce (List.ofFn u)).filter (fun w => target w = x)

theorem weight_identity (n : ℕ) (x : G) : density n x = mass n (supportAt n x) := by
  rw [mass_raw,density_raw]
  apply congrArg ((N / 18^n) * ·)
  apply Finset.sum_congr rfl
  intro u _
  have e : reduce (List.ofFn u) ∈ (Finset.univ.image fun v : Raw n => reduce (List.ofFn v)) :=
    Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  simp only [supportAt,Finset.mem_filter,e,true_and]

end Reduction
end
end Rubik
