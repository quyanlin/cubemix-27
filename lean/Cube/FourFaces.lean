import Cube.Relabel

/-! # The pure corner calculation and the two four-face permutation modules -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def sumMap (I J : Type) [Fintype I] [Fintype J] : Vec I →ₗ[ℝ] Vec J :=
  (innerₗ (Vec I) (ones I)).smulRight (ones J)

theorem sumMap_eval {I J : Type} [Fintype I] [Fintype J] (x : Vec I) :
    sumMap I J x = (∑ i, x i) • ones J := by
  rw [sumMap,LinearMap.smulRight_apply,← ones_inner]; rfl

theorem sumMap_zero {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    {x : Vec I} (hx : sumMap I J x = 0) : ∑ i, x i = 0 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  rw [sumMap_eval] at hx
  have h := congrArg (fun v : Vec J => v j) hx
  simpa only [PiLp.smul_apply,smul_eq_mul,ones,vec_apply,mul_one,PiLp.zero_apply] using h

def sqForm (v : V) : Op V := (innerₗ V v).smulRight v

theorem sqForm_eq (v x : V) : form (sqForm v) x = ⟪v,x⟫^2 := by
  change ⟪⟪v,x⟫ • v,x⟫ = _
  rw [real_inner_smul_left,sq]

/-- A matrix identity recording the nonzero terms of an exact symmetric
elimination. The columns and positive pivots may all be rational. -/
structure Factor (A : Op V) (d : ℕ) where
  z : Fin d → V
  weight : Fin d → ℝ
  signs : ∀ j, 0 < weight j
  check : A = ∑ j, weight j • sqForm (z j)

theorem Factor.pos {A : Op V} {d : ℕ} (D : Factor A d) : Positive A := by
  intro x
  rw [D.check,form,LinearMap.sum_apply,sum_inner]
  apply Finset.sum_nonneg
  intro i _
  rw [LinearMap.smul_apply,real_inner_smul_left]
  exact mul_nonneg (D.signs i).le (by rw [← form,sqForm_eq]; exact sq_nonneg _)

def C4 (U : Family V) (f : Face) := (4:ℝ) • proj U f
def R4 (U : Family V) := (C4 U 0 + C4 U 1) + (C4 U 2 + C4 U 3)
def cornerMatrix {I : Type} [Fintype I] (U : Family (Vec I)) :=
  (32 * alpha) • R4 U - (2:ℝ) • (R4 U * R4 U) -
    (C4 U 0 - C4 U 1) * (C4 U 0 - C4 U 1) -
    (C4 U 2 - C4 U 3) * (C4 U 2 - C4 U 3) + sumMap I I

theorem corner_identity {I : Type} [Fintype I] (U : Family (Vec I))
    (h : ∀ f ∈ Mfaces, proj U f * proj U f = proj U f) :
    cornerMatrix U = (512:ℝ) • test4 (proj U) rl ud + sumMap I I := by
  have a := h 0 (.inl (.inl rfl))
  have b := h 1 (.inl (.inr rfl))
  have c := h 2 (.inr (.inl rfl))
  have d := h 3 (.inr (.inr rfl))
  simp only [cornerMatrix,C4,R4,test4,defect,correction,four,axis,mid,rl,ud,
    smul_mul_assoc,mul_smul_comm,mul_add,add_mul,mul_sub,sub_mul,a,b,c,d]
  module

structure CornerCheck {I J : Type} [Fintype I] [Fintype J]
    (D : Family (Vec I)) (A : Family (Vec J)) where
  idempotent : ∀ f ∈ Mfaces, proj D f * proj D f = proj D f
  sums : HomOn Mfaces D A (sumMap I J)
  pivots : Factor (cornerMatrix D) 288

theorem CornerCheck.pure {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    {D : Family (Vec I)} {A : Family (Vec J)} (C : CornerCheck D A) :
    PureBound D rl ud A := by
  intro x hx l hl he
  have hz := sumMap_zero (hx (sumMap I J) C.sums)
  have p := C.pivots.pos x
  rw [corner_identity D C.idempotent,form_add,form_smul,form_eig he,form,
    sumMap_eval,hz,zero_smul,inner_zero_left,add_zero] at p
  by_contra hn
  exact (not_le_of_gt (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<512)
    (mul_neg_of_neg_of_pos hl (real_inner_self_pos.mpr hn)))) p

/-- A pair of equivariant coordinate maps. The reconstruction identity is
a matrix equality, e.g. the inverse of a permutation of basis labels. -/
structure TwoCharts {U E F : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : Family U) (B : Family E) (C : Family F) where
  first : U →ₗ[ℝ] E
  second : U →ₗ[ℝ] F
  rev1 : E →ₗ[ℝ] U
  rev2 : F →ₗ[ℝ] U
  h1 : HomOn Mfaces A B first
  h2 : HomOn Mfaces A C second
  back : ∀ x, rev1 (first x) + rev2 (second x) = x

theorem TwoCharts.missing {U E F : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {A : Family U} {B : Family E} {C : Family F} {W4 : Family V} {D : Family W}
    (S : TwoCharts A B C) (p : Missing4Bound B rl ud W4 D) (q : Missing4Bound C rl ud W4 D) :
    Missing4Bound A rl ud W4 D := by
  intro x hx l hl he
  have k1 : S.first x = 0 := p _ ⟨outside_map hx.1 S.h1,outside_map hx.2 S.h1⟩ l hl
    ((HomOn.four (i:=rl) (j:=ud) S.h1).unlazy.eig he)
  have k2 : S.second x = 0 := q _ ⟨outside_map hx.1 S.h2,outside_map hx.2 S.h2⟩ l hl
    ((HomOn.four (i:=rl) (j:=ud) S.h2).unlazy.eig he)
  rw [← S.back x,k1,k2,map_zero,map_zero,add_zero]

abbrev W3Space := Vec (Fin 2496)
abbrev W4Space := Vec (Fin 288)
abbrev DSpace := Vec (Fin 336)

/-- Three faces to four. All dimensions refer to the original real
permutation modules, before removing any unwanted directions. -/
structure LocalChecks where
  W3 : Family W3Space
  W4 : Family W4Space
  D : Family DSpace
  pair : PairData rl 2 rl.pos W3
  reflection : Mirror.Transport flipX Lfaces W3
  sym : LocalSymmetries W4 D
  cosets : Table Mfaces Lfaces (Fin 132)
  E4 : Family (Vec (Fin 285120))
  E2 : Family (Vec (Fin 44352))
  split : TwoCharts (cosets.induce W3) E4 E2
  four1 : FourColumns E4 rl ud W4 D
  four2 : FourColumns E2 rl ud W4 D
  pure : CornerCheck D W4

theorem LocalChecks.four [FiniteDimensional ℝ V] (C : LocalChecks)
    {R : G →* Op V} (h : Unitary R) :
    PosOn (outside Mfaces (faces R) C.W4) (test4 (proj (faces R)) rl ud) := by
  refine standard_four h C.sym C.pure.pure ?_
  intro S hs
  exact guard_of_table (i:=rl) (j:=ud) (a:=rl) (f:=ud.pos) C.cosets hs
    (standard_three hs C.pair C.reflection)
    (C.split.missing C.four1.missing C.four2.missing)

end
end Rubik
