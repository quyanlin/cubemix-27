import Cube.Transfer
import Cube.Filter

/-! # Single-column and all-column certificates for the reduced matrices -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {V W Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {s : Set Face} {U : Family V} {M : Family W} {D : Family Y}

/-- Linear combinations of adjoint images of intertwining maps. Checking
an elementary summand only requires a finite list of matrix equalities. -/
def discarded (s : Set Face) (U : Family V) (M : Family W) : Submodule ℝ V :=
  Submodule.span ℝ {z | ∃ T : V →ₗ[ℝ] W, HomOn s U M T ∧
    ∃ w : W, ∀ x, ⟪x,z⟫ = ⟪T x,w⟫}

theorem discarded_orth {x : V} (hx : x ∈ outside s U M) :
    ∀ z ∈ discarded s U M, ⟪x,z⟫ = 0 := by
  intro z hz
  refine Submodule.span_induction (p:=fun z _ => ⟪x,z⟫ = 0) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨T,h,w,k⟩
    rw [k,hx T h,inner_zero_left]
  · exact inner_zero_right _
  · intro v w _ _ hv hw
    rw [inner_add_right,hv,hw,add_zero]
  · intro c v _ hv
    rw [real_inner_smul_right,hv,mul_zero]

def both (s : Set Face) (U : Family V) (M : Family W) (D : Family Y) (z : V) :=
  ∃ z₁ ∈ discarded s U M, ∃ z₂ ∈ discarded s U D, z = z₁ + z₂

theorem both_orth {x : V} (h1 : x ∈ outside s U M) (h2 : x ∈ outside s U D) :
    ∀ z, both s U M D z → ⟪x,z⟫ = 0 := by
  rintro _ ⟨z1,hz1,z2,hz2,rfl⟩
  rw [inner_add_right,discarded_orth h1 _ hz1,discarded_orth h2 _ hz2,add_zero]

section Transport
variable {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

def changeBasis (e : A ≃ₗ[ℝ] B) (U : Family A) : Family B := fun f => e.conj (U f)

theorem change_hom (e : A ≃ₗ[ℝ] B) (U : Family A) (s : Set Face) :
    HomOn s U (changeBasis e U) e.toLinearMap := by
  intro f _ x
  simp only [changeBasis,LinearEquiv.conj_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

end Transport

abbrev RowsSpace (I W : Type) [NormedAddCommGroup W] := PiLp 2 (fun _ : I => W)
def asRows (I W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    (I → W) ≃ₗ[ℝ] RowsSpace I W := (WithLp.linearEquiv 2 ℝ _).symm

def spike {I : Type} (i : I) (z : W) : RowsSpace I W := by
  classical
  exact asRows I W (Pi.single i z)

theorem spike_inner {I : Type} [Fintype I] (i : I) (z : W) (y : I → W) :
    ⟪asRows I W y,spike i z⟫ = ⟪z,y i⟫ := by
  classical
  rw [PiLp.inner_apply,real_inner_comm (y i)]
  change ∑ j : I, ⟪y j,(Pi.single i z : I → W) j⟫ = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,inner_zero_right]
  · simp

namespace Rows
variable {I H : Type} [Fintype I] [Group H] {inc : H →* G} {i : Pair} {f : Face}
    (T : Rows (threeSet i f) inc I) (S : H →* Op W) (z : W) (A : Family V)

def hilb := changeBasis (asRows I W) (T.act S)

def matrix := unlazy (triple (proj (T.hilb S)) i f)

structure Column where
  sym : (T.matrix S).IsSymmetric
  run : Run (T.matrix S) (· ∈ discarded (threeSet i f) (T.hilb S) A)
    (fun _ : Unit => spike T.base z) t

variable {T S z A}

theorem Column.cap (C : T.Column S z A) : T.Cap S z A (C.run.bound^2) := by
  refine ⟨sq_nonneg _,?_⟩
  intro y hy l hl he
  have h := change_hom (asRows I W) (T.act S) (threeSet i f)
  have e := h.triple.unlazy.eig he
  have k := C.run.estimate_sq C.sym e hl (discarded_orth (outside_map hy h))
  change ∑ _ : Unit, ⟪asRows I W y,spike T.base z⟫^2 ≤ C.run.bound^2 * ‖asRows I W y‖^2 at k
  rw [Fintype.sum_unique,spike_inner,PiLp.norm_sq_eq_of_L2] at k
  exact k

end Rows

/-- The four-face tests use all columns, although symmetry-related columns
may be reconstructed from one representative in the computation. -/
structure FourColumns {I : Type} [Fintype I] (U : Family (Vec I)) (i j : Pair)
    (W4 : Family W) (D : Family Y) where
  sym : (unlazy (four (proj U) i j)).IsSymmetric
  run : Run (unlazy (four (proj U) i j)) (both (fourSet i j) U W4 D) (canon I) (901/1000)
  check : run.bound^2 < 1

theorem FourColumns.missing {I : Type} [Fintype I] {U : Family (Vec I)}
    {i j : Pair} (C : FourColumns U i j M D) : Missing4Bound U i j M D := by
  intro x hx l hl he
  exact C.run.excludes C.sym C.check he (le_of_lt hl) (both_orth hx.1 hx.2)

def allowed6 (A : Op V) (z : V) :=
  ∃ c u : V, A c = c ∧ A u = (8/9:ℝ) • u ∧ z = c + u

structure SixColumns {I : Type} [Fintype I] (U : Family (Vec I)) where
  sym : (step U).IsSymmetric
  run : Run (step U) (allowed6 (step U)) (canon I) rho
  check : run.bound^2 < 1

theorem SixColumns.missing {I : Type} [Fintype I] {U : Family (Vec I)}
    (C : SixColumns U) : NoGap U := by
  intro x _ l hl he
  have h1 : 8/9 < l := hl.1
  have h2 : l < 1 := hl.2
  refine C.run.excludes C.sym C.check he (by unfold rho t; linarith) ?_
  rintro _ ⟨c,u,hc,hu,rfl⟩
  have hc' : step U c = (1:ℝ) • c := by rwa [one_smul]
  rw [inner_add_right,eig_orth C.sym he hc' h2.ne,
    eig_orth C.sym he hu h1.ne',add_zero]

end
end Rubik
