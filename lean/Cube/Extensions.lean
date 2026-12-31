import Cube.Columns

/-!
# Direct inductions and the nine extensions of a twist character

Use the same rule with multiplicity one for the direct case. The coefficient
sum is checked on the group of extensions, never on the full cube group.
-/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {H V W : Type} [Group H] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {i : Pair} {f : Face} {inc : H →* G} {m : Mode H} {A : Family W}

/-- Data for one mode. The actions agree on K. On the other cosets the
phases cancel. The intervening index is one in the direct case. -/
structure Extensions (i : Pair) (f : Face) (inc : H →* G) (m : Mode H) (A : Family W) where
  K : Type
  [grp : Group K]
  [fin : Fintype K]
  j : H →* K
  inj : Function.Injective j
  embed : K →* G
  compat : ∀ g, embed (j g) = inc g
  d : ℕ
  mult : Fintype.card K = d * Fintype.card H
  act : Fin d → K →* Op (Vec (Fin m.dim))
  iso : ∀ a, orthRep (act a)
  agree : ∀ a g, act a (j g) m.ξ = m.σ g m.ξ
  cancel : ∀ g ∉ Set.range j, ∑ a, act a g m.ξ = 0
  size : ℕ
  rows : Rows (threeSet i f) embed (Fin size)
  columns : ∀ a, rows.Column (act a) m.ξ A

attribute [instance] Extensions.grp Extensions.fin

namespace Extensions

variable (D : Extensions i f inc m A)

def value : ℝ := ∑ a, (D.size : ℝ)*m.γ*(D.columns a).run.bound^2

theorem card : (Fintype.card D.K : ℝ) = (D.d:ℝ) * (Fintype.card H:ℝ) := by
  exact_mod_cast D.mult

theorem split (R : G →* Op V) (x : V) :
    form (mix (R.comp inc) m.coeff) x =
    ∑ a, form (mix (R.comp D.embed) (kernelCoeff (D.act a) m.ξ m.γ)) x := by
  simp only [form_mix]
  rw [Finset.sum_comm]
  apply Fintype.sum_of_injective D.j D.inj
  · intro g hg
    simp only [kernelCoeff,← Finset.sum_mul,← Finset.mul_sum,← sum_inner,D.cancel g hg,
      inner_zero_left,mul_zero,zero_mul]
  · intro g
    simp only [MonoidHom.comp_apply,D.compat,kernelCoeff,D.agree,Mode.coeff,Mode.scale,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h1 : (0:ℝ) < Fintype.card D.K := Nat.cast_pos.mpr Fintype.card_pos
    have h2 : (0:ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
    have hd : (0:ℝ) < D.d := pos_of_mul_pos_left (D.card ▸ h1) h2.le
    rw [D.card]
    field_simp [hd.ne',h2.ne']
    ring

theorem bound [FiniteDimensional ℝ V] {R : G →* Op V} (h : Unitary R)
    {x : V} {l : ℝ} (hx : x ∈ outside (threeSet i f) (faces R) A)
    (hl : t ≤ l) (he : unlazy (triple (proj (faces R)) i f) x = l • x) :
    form (mix (R.comp inc) m.coeff) x ≤ D.value * ⟪x,x⟫ := by
  rw [D.split R x,value,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have hk := Rows.contribution (D.iso a) m.γpos.le h (D.columns a).cap hx hl he
  rwa [Fintype.card_fin] at hk

end Extensions

/-- Combined numerical input for a choice of the two adjacent faces. -/
structure PairData (i : Pair) (f g : Face) (A : Family W) where
  H : Type
  [grp : Group H]
  [fin : Fintype H]
  k : Generators H
  inc : H →* G
  left : inc k.a = q g
  right : inc k.b = q f
  moments : ReturnData k
  modes : Modes H
  check : GramCheck k modes
  ext : ∀ j, Extensions i f inc (modes j) A
  sum : ∑ j, (ext j).value < 3/10000

attribute [instance] PairData.grp PairData.fin

variable {g : Face} {R : G →* Op V}

theorem combined_form (m : Modes H) (U : H →* Op V) (x : V) :
    form (mix U (combined m)) x = ∑ j, form (mix U (m j).coeff) x := by
  simp only [form_mix,combined, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pair_strict [FiniteDimensional ℝ V] (D : PairData i f g A) (h : Unitary R)
    {x : V} {l : ℝ} (hx : x ∈ outside (threeSet i f) (faces R) A) (hn : x ≠ 0)
    (hl : t ≤ l) (he : unlazy (triple (proj (faces R)) i f) x = l • x) :
    form (unlazy (two (proj (faces R)) g f)) x < t * ⟪x,x⟫ := by
  have hr : orthRep (R.comp D.inc) := fun a => h (D.inc a)
  have h1 := pair_bound D.moments D.check hr x
  have h2 : form (mix (R.comp D.inc) (combined D.modes)) x ≤
      (∑ j, (D.ext j).value) * ⟪x,x⟫ := by
    rw [combined_form, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (D.ext j).bound h hx hl he
  have hn' := real_inner_self_pos.mpr hn
  have h3 := h2.trans_lt (mul_lt_mul_of_pos_right D.sum hn')
  have eq : paired D.k (R.comp D.inc) = unlazy (two (proj (faces R)) g f) := by
    simp only [paired,MonoidHom.comp_apply,D.left,D.right]; rfl
  rw [eq] at h1
  unfold t
  unfold r tolerance at h1
  linarith

theorem triple_checked [FiniteDimensional ℝ V] (h : Unitary R)
    (p1 : PairData i f i.pos A) (p2 : PairData i f i.neg A) :
    TripleBound (faces R) i f A := by
  intro x hx l hl he
  by_contra hn
  have a := pair_strict p1 h hx hn hl he
  have b := pair_strict p2 h hx hn hl he
  have c := form_eig he
  rw [unlazy,form_smul,form_sub,form_smul,two_to_three,form_mid] at c
  rw [unlazy,form_smul,form_sub,form_smul] at a b
  have d : t * ⟪x,x⟫ ≤ l * ⟪x,x⟫ := mul_le_mul_of_nonneg_right hl real_inner_self_nonneg
  linarith

end
end Rubik
