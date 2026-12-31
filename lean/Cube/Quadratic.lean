import Cube.Projections
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Finite-dimensional spectral comparisons, including all multiplicities -/
namespace Rubik
noncomputable section
open scoped InnerProductSpace
open RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X Z : Submodule ℝ V} {A B : Op V} {U : Family V}

theorem sym_axis (h : ∀ f, IsProj (U f)) (i : Pair) : (axis U i).IsSymmetric :=
  sym_mid (h _).1 (h _).1
theorem sym_four (h : ∀ f, IsProj (U f)) (i j : Pair) : (four U i j).IsSymmetric :=
  sym_mid (sym_axis h i) (sym_axis h j)
theorem sym_triple (h : ∀ f, IsProj (U f)) (i : Pair) (f : Face) :
    (triple U i f).IsSymmetric :=
  sym_mid (sym_axis h i) (h f).1
theorem sym_six (h : ∀ f, IsProj (U f)) : (six U).IsSymmetric :=
  sym_smul (((sym_axis h rl).add (sym_axis h ud)).add (sym_axis h fb)) _
theorem sym_test (h : ∀ f, IsProj (U f)) (i j : Pair) : (test4 U i j).IsSymmetric := by
  have a := sym_axis h i
  have b := sym_axis h j
  have c := sym_four h i j
  exact ((sym_smul c _).sub (sym_sq c)).sub
    (sym_smul ((a.sub (sym_sq a)).add (b.sub (sym_sq b))) _)

theorem pos_axis (h : ∀ f, IsProj (U f)) (i : Pair) : Positive (axis U i) :=
  (h _).pos.mid (h _).pos
theorem pos_four (h : ∀ f, IsProj (U f)) (i j : Pair) : Positive (four U i j) :=
  (pos_axis h i).mid (pos_axis h j)
theorem pos_triple (h : ∀ f, IsProj (U f)) (i : Pair) (f : Face) :
    Positive (triple U i f) :=
  (pos_axis h i).mid (h f).pos
theorem pos_six (h : ∀ f, IsProj (U f)) : Positive (six U) := by
  intro x
  rw [six, form_mean]
  exact div_nonneg (add_nonneg (add_nonneg (pos_axis h rl x) (pos_axis h ud x))
    (pos_axis h fb x)) (by norm_num)

theorem PosOn.eig (h : PosOn Z A) {x : V} (hx : x ∈ Z) (hn : x ≠ 0)
    {l : ℝ} (he : A x = l • x) : 0 ≤ l := by
  have k := h x hx
  rw [form_eig he] at k
  exact nonneg_of_mul_nonneg_left k (real_inner_self_pos.mpr hn)

theorem orth_zero {x : V} (hx : x ∈ Z) (hy : x ∈ Zᗮ) : x = 0 :=
  inner_self_eq_zero.mp ((Z.mem_orthogonal x).mp hy x hx)

variable [FiniteDimensional ℝ V]

/-- Positivity on two orthogonal pieces. Stability prevents cross terms. -/
theorem split_pos (h : A.IsSymmetric) (k : Pres Z A) (hz : Z ≤ X)
    (h1 : PosOn Z A) (h2 : PosOn (X ⊓ Zᗮ) A) : PosOn X A := by
  intro x hx
  obtain ⟨y,hy,z,hz',rfl⟩ := Z.exists_add_mem_mem_orthogonal x
  have hyz := (Z.mem_orthogonal z).mp hz' (A y) (k y hy)
  have hzy : ⟪A z,y⟫ = 0 := by rw [h z y,real_inner_comm,hyz]
  have hz'' : z ∈ X := by simpa using X.sub_mem hx (hz hy)
  rw [form,map_add,inner_add_left,inner_add_right,inner_add_right,hyz,hzy,zero_add,add_zero]
  exact add_nonneg (h1 y hy) (h2 z ⟨hz'',hz'⟩)

/-- A diagonal quadratic form is positive if its entries on an eigenbasis
of the reference operator are nonnegative. -/
theorem diagonal_pos (h : B.IsSymmetric) (k : Pres Z B)
    (d : ∀ x ∈ Z, x ≠ 0 → ∀ l : ℝ, B x = l • x →
      ∃ a : ℝ, 0 ≤ a ∧ A x = a • x) : PosOn Z A := by
  have hs := h.restrict_invariant (V:=Z) k
  let b := hs.eigenvectorBasis rfl
  let l := hs.eigenvalues rfl
  intro x hx
  have dec : ∑ i, ⟪(b i : V),x⟫ • (b i : V) = x := by
    simpa only [map_sum,map_smul] using
      congrArg Z.subtype (b.sum_repr' (⟨x,hx⟩ : Z))
  unfold form
  rw [congrArg A dec.symm,map_sum,sum_inner]
  apply Finset.sum_nonneg
  intro i _
  have he : B (b i : V) = l i • (b i : V) :=
    congrArg Z.subtype (hs.apply_eigenvectorBasis rfl i)
  obtain ⟨a,ha,ea⟩ := d (b i) (b i).2
    (Submodule.coe_eq_zero.not.mpr (b.toBasis.ne_zero i)) _ he
  rw [map_smul,ea,real_inner_smul_left,real_inner_smul_left]
  nlinarith only [mul_nonneg ha (sq_nonneg ⟪(b i : V),x⟫)]

theorem eig_pos (h : A.IsSymmetric) (k : Pres Z A)
    (d : ∀ x ∈ Z, x ≠ 0 → ∀ l : ℝ, A x = l • x → 0 ≤ l) : PosOn Z A :=
  diagonal_pos h k fun x hx hn l he => ⟨l,d x hx hn l he,he⟩

theorem defect_pos (h : A.IsSymmetric) (k : Pres Z A) (p : Positive A) (a : ℝ)
    (d : ∀ x ∈ Z, x ≠ 0 → ∀ l : ℝ, A x = l • x → l ≤ a) :
    PosOn Z (defect a A) :=
  diagonal_pos h k fun x hx hn l he =>
    ⟨l*(a-l),mul_nonneg (p.eig hn he) (sub_nonneg.mpr (d x hx hn l he)),
      defect_eigen _ _ _ _ he⟩

/-- The resolvent needed in the harmonic-mean argument is onto. -/
theorem resolvent_onto (k : Pres Z B) (p : Positive B) (x : V) (hx : x ∈ Z) :
    ∃ y ∈ Z, x = y + (5:ℝ) • B y := by
  let C := (1 : Op V) + (5:ℝ) • B
  have kc : Pres Z C := (Pres.one _).add (k.smul _)
  have hi : Function.Injective (C.restrict (p:=Z) (q:=Z) kc) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have e : C (z : V) = 0 := congrArg Z.subtype hz
    by_contra hn
    have hpos := real_inner_self_pos.mpr (Submodule.coe_eq_zero.not.mpr hn)
    have hzero : form C z = 0 := by rw [form,e,inner_zero_left]
    rw [form_add,form_one,form_smul] at hzero
    linarith [p z]
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hi) (⟨x,hx⟩ : Z)
  exact ⟨y,y.2,congrArg Z.subtype hy.symm⟩

end
end Rubik
