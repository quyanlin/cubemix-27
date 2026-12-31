import Cube.Approximation

/-!
# Restricting an arbitrary orthogonal action to the two-face group

Coefficient functions embed an orthogonal representation into copies of
the regular representation. This works even when the homomorphism is
not faithful.
-/
namespace Rubik
noncomputable section

open RealInnerProductSpace
open scoped InnerProductSpace

variable {H V W : Type} [Group H] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {R : H →* Op V} {S : H →* Op W} {T : V →ₗ[ℝ] W}

def copy (R : H →* Op V) (e : V) : V →ₗ[ℝ] Vec H where
  toFun x := vec fun g => ⟪e,R g⁻¹ x⟫
  map_add' := by
    intro x y
    ext g
    simp only [vec_apply,map_add,inner_add_right,PiLp.add_apply]
  map_smul' := by
    intro c x
    ext g
    simp only [vec_apply,map_smul,real_inner_smul_right,RingHom.id_apply,PiLp.smul_apply,smul_eq_mul]

theorem copy_eq (R : H →* Op V) (e x : V) (g : H) : copy R e x g = ⟪e,R g⁻¹ x⟫ := rfl

theorem copy_match (R : H →* Op V) (e : V) (g : H) :
    Matches (copy R e) (R g) (regular H g) := by
  intro x
  apply PiLp.ext
  intro i
  rw [regular_apply,copy_eq,copy_eq,mul_inv_rev,inv_inv,map_mul,Module.End.mul_apply]

theorem Matches.mix (h : ∀ g, Matches T (R g) (S g)) (b : H → ℝ) :
    Matches T (Rubik.mix R b) (Rubik.mix S b) := by
  intro x
  simp only [Rubik.mix,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v => b i • v) (h i x)

theorem copies {I : Type} [Fintype I] (b : ONB I V) (k : orthRep R) (x y : V) :
    ∑ i, ⟪copy R (b i) x,copy R (b i) y⟫ = (Fintype.card H:ℝ) * ⟪x,y⟫ := by
  simp only [inner_vec,copy_eq]
  rw [Finset.sum_comm]
  have aux (g : H) : ∑ i, ⟪b i,R g⁻¹ x⟫ * ⟪b i,R g⁻¹ y⟫ = ⟪x,y⟫ := by
    rw [← k g⁻¹ x y,← b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (R g⁻¹ x) (b i)]
  simp only [aux,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem copies_form {I : Type} [Fintype I] (b : ONB I V) (k : orthRep R)
    {A : Op V} {B : Op (Vec H)} (h : ∀ i, Matches (copy R (b i)) A B) (x : V) :
    ∑ i, form B (copy R (b i) x) = (Fintype.card H:ℝ) * form A x := by
  rw [form,← copies b k]
  apply Finset.sum_congr rfl
  intro i _
  rw [form,h i x]

theorem pair_bound [FiniteDimensional ℝ V] {k : Generators H} {m : Modes H}
    (D : ReturnData k) (e : GramCheck k m) (hr : orthRep R) (x : V) :
    form (paired k R) x ≤ r * ⟪x,x⟫ +
    (1-r) * (tolerance * ⟪x,x⟫ + form (mix R (combined m)) x) := by
  let b := stdOrthonormalBasis ℝ V
  have g := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => regular_bound D e (copy R (b i) x))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum,copies b hr,copies_form b hr (fun i => Matches.pair k (copy_match R (b i)))] at g
  unfold grams at g
  rw [copies_form b hr (fun i => Matches.mix (copy_match R (b i)) (combined m))] at g
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card H:ℝ))
  exact g.trans_eq (by ring)

end
end Rubik
