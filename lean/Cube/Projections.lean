import Cube.Branch
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! # Orthogonal projections, invariant subspaces and quadratic forms -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : G →* Op V} {A U : Family V} {s : Set Face} {i j : Pair}
    {f : Face} {Z : Submodule ℝ V} {a b : Op V}

def Unitary (R : G →* Op V) : Prop := ∀ g x y, ⟪R g x, R g y⟫ = ⟪x,y⟫

theorem Unitary.adj (h : Unitary R) (g : G) (x y : V) :
    ⟪R g x,y⟫ = ⟪x,R g⁻¹ y⟫ := by
  have k := h g x (R g⁻¹ y)
  rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at k

theorem faces_four (R : G →* Op V) (f : Face) :
    faces R f * (faces R f * (faces R f * faces R f)) = 1 := by
  simp only [faces, ← map_mul, q_four, map_one]

theorem faces_opp (R : G →* Op V) (i : Pair) (hi : i.neg = opp i.pos) :
    Commute (faces R i.pos) (faces R i.neg) := by
  change R (q i.pos) * R (q i.neg) = R (q i.neg) * R (q i.pos)
  rw [← map_mul, ← map_mul, hi, q_opposite]

theorem Unitary.orthogonal (h : Unitary R) (hz : Stable s (faces R) Z) :
    Stable s (faces R) Zᗮ := by
  intro f hf x hx
  rw [Submodule.mem_orthogonal']
  intro y hy
  change ⟪R (q f) x,y⟫ = 0
  rw [h.adj, q_inverse,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply]
  exact (Z.mem_orthogonal' x).mp hx _ (hz f hf _ (hz f hf _ (hz f hf y hy)))

def Pres (Z : Submodule ℝ V) (a : Op V) : Prop := ∀ x ∈ Z, a x ∈ Z

namespace Pres

theorem one (Z : Submodule ℝ V) : Pres Z 1 := fun _ hx => hx
theorem add (h : Pres Z a) (k : Pres Z b) : Pres Z (a+b) :=
  fun x hx => Z.add_mem (h x hx) (k x hx)
theorem sub (h : Pres Z a) (k : Pres Z b) : Pres Z (a-b) :=
  fun x hx => Z.sub_mem (h x hx) (k x hx)
theorem smul (h : Pres Z a) (c : ℝ) : Pres Z (c • a) :=
  fun x hx => Z.smul_mem c (h x hx)
theorem mul (h : Pres Z a) (k : Pres Z b) : Pres Z (a*b) :=
  fun x hx => h (b x) (k x hx)
theorem rot (h : Pres Z a) : Pres Z (rotAvg a) :=
  ((((one Z).add h).add (h.mul h)).add (h.mul (h.mul h))).smul _
theorem mid (h : Pres Z a) (k : Pres Z b) : Pres Z (Rubik.mid a b) :=
  (h.add k).smul _
theorem unlazy (h : Pres Z a) : Pres Z (Rubik.unlazy a) :=
  ((h.smul _).sub (one _)).smul _
theorem ortho (h : Pres Z a) (ha : a.IsSymmetric) : Pres Zᗮ a := by
  intro x hx
  rw [Submodule.mem_orthogonal']
  intro y hy
  rw [ha x y]
  exact (Z.mem_orthogonal' x).mp hx _ (h y hy)
theorem inf {Y : Submodule ℝ V} (h : Pres Z a) (k : Pres Y a) : Pres (Z ⊓ Y) a :=
  fun x hx => ⟨h x hx.1, k x hx.2⟩

end Pres

namespace Stable
theorem avg (h : Stable s U Z) (hf : f ∈ s) : Pres Z (proj U f) :=
  Pres.rot (h f hf)
theorem axis (h : Stable s U Z) (hi : pairSet i ⊆ s) : Pres Z (Rubik.axis (proj U) i) :=
  (h.avg (hi (.inl rfl))).mid (h.avg (hi (.inr rfl)))
theorem triple (h : Stable (threeSet i f) U Z) : Pres Z (Rubik.triple (proj U) i f) :=
  (h.axis (fun _ hx => .inl hx)).mid (h.avg (.inr rfl))
theorem four (h : Stable (fourSet i j) U Z) : Pres Z (Rubik.four (proj U) i j) :=
  (h.axis (fun _ hx => .inl hx)).mid (h.axis (fun _ hx => .inr hx))
theorem test4 (h : Stable (fourSet i j) U Z) : Pres Z (Rubik.test4 (proj U) i j) := by
  have a := h.axis (i:=i) (fun _ hx => .inl hx)
  have b := h.axis (i:=j) (fun _ hx => .inr hx)
  exact ((h.four.smul _).sub (h.four.mul h.four)).sub
    (((a.sub (a.mul a)).add (b.sub (b.mul b))).smul _)
end Stable

def form (a : Op V) (x : V) : ℝ := ⟪a x,x⟫
def PosOn (Z : Submodule ℝ V) (a : Op V) : Prop := ∀ x ∈ Z, 0 ≤ form a x
def Positive (a : Op V) : Prop := ∀ x, 0 ≤ form a x
def IsProj (a : Op V) : Prop := a.IsSymmetric ∧ a*a = a

theorem form_add (a b : Op V) (x : V) : form (a+b) x = form a x + form b x :=
  inner_add_left _ _ _
theorem form_sub (a b : Op V) (x : V) : form (a-b) x = form a x - form b x :=
  inner_sub_left _ _ _
theorem form_smul (c : ℝ) (a : Op V) (x : V) : form (c • a) x = c * form a x :=
  real_inner_smul_left _ _ _
theorem form_mid (a b : Op V) (x : V) : form (mid a b) x = (form a x + form b x) / 2 := by
  rw [mid,form_smul,form_add]; ring
theorem form_mean (a b c : Op V) (x : V) :
    form (mean3 a b c) x = (form a x + form b x + form c x) / 3 := by
  rw [mean3,form_smul,form_add,form_add]; ring
theorem form_one (x : V) : form 1 x = ⟪x,x⟫ := rfl
theorem form_eig {x : V} {l : ℝ} (hx : a x = l • x) : form a x = l * ⟪x,x⟫ := by
  rw [form,hx,real_inner_smul_left]
theorem form_sq (h : a.IsSymmetric) (x : V) : form (a*a) x = ⟪a x,a x⟫ :=
  h (a x) x
theorem Positive.mid (ha : Positive a) (hb : Positive b) : Positive (Rubik.mid a b) := by
  intro x
  rw [form_mid]
  exact div_nonneg (add_nonneg (ha x) (hb x)) (by norm_num)
theorem Positive.eig {x : V} {l : ℝ} (ha : Positive a) (hne : x ≠ 0)
    (hx : a x = l • x) : 0 ≤ l := by
  have k := ha x
  rw [form_eig hx] at k
  exact nonneg_of_mul_nonneg_left k (real_inner_self_pos.mpr hne)

theorem sym_smul (ha : a.IsSymmetric) (c : ℝ) : (c • a).IsSymmetric :=
  LinearMap.IsSymmetric.smul (by rfl) ha
theorem sym_one : (1 : Op V).IsSymmetric := fun _ _ => rfl
theorem sym_mid (ha : a.IsSymmetric) (hb : b.IsSymmetric) : (mid a b).IsSymmetric :=
  sym_smul (ha.add hb) _
theorem sym_sq (ha : a.IsSymmetric) : (a*a).IsSymmetric := by
  intro x y
  exact (ha (a x) y).trans (ha x (a y))
theorem sym_unlazy (ha : a.IsSymmetric) : (unlazy a).IsSymmetric :=
  sym_smul ((sym_smul ha _).sub sym_one) _

theorem proj_of_turn (u : Op V) (h : ∀ x y, ⟪u x, u y⟫ = ⟪x,y⟫)
    (hu : u*(u*(u*u)) = 1) : IsProj (rotAvg u) := by
  refine ⟨?_, rotIdem hu⟩
  have h4 (y : V) : u (u (u (u y))) = y := DFunLike.congr_fun hu y
  have h1 (x y : V) : ⟪u x,y⟫ = ⟪x,u (u (u y))⟫ := by
    simpa only [h4] using h x (u (u (u y)))
  intro x y
  simp only [rotAvg,LinearMap.smul_apply,LinearMap.add_apply,Module.End.one_apply,
    Module.End.mul_apply,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right]
  rw [h1, h1, h1, h4, h1, h1, h4, h1, h4]
  ring

theorem Unitary.projections (h : Unitary R) (f : Face) : IsProj (proj (faces R) f) :=
  proj_of_turn _ (h _) (faces_four _ _)

theorem IsProj.pos (h : IsProj a) : Positive a := by
  intro x
  rw [← h.2,form_sq h.1]
  exact real_inner_self_nonneg

theorem IsProj.comp (h : IsProj a) : IsProj (1-a) := by
  refine ⟨sym_one.sub h.1, ?_⟩
  rw [sub_mul,one_mul,mul_sub,mul_one,h.2,sub_self,sub_zero]

theorem IsProj.product (h : IsProj a) (k : IsProj b) (hc : Commute a b) :
    IsProj (a*b) := by
  constructor
  · intro x y
    rw [Module.End.mul_apply,h.1 _ _,k.1 _ _,← Module.End.mul_apply,hc.eq]
  · rw [mul_assoc,← mul_assoc b,← hc.eq,mul_assoc a b b,k.2,← mul_assoc,h.2]

theorem IsProj.bound (h : IsProj a) (x : V) : form a x ≤ ⟪x,x⟫ := by
  have hx := h.comp.pos x
  rwa [form_sub, form_one, sub_nonneg] at hx

theorem IsProj.fixed (h : IsProj a) {x : V} (hx : form a x = ⟪x,x⟫) : a x = x := by
  have hv : ⟪(1-a) x,(1-a) x⟫ = 0 := by
    rw [← form_sq h.comp.1,h.comp.2,form_sub,form_one,hx,sub_self]
  have hv' := inner_self_eq_zero.mp hv
  exact (sub_eq_zero.mp hv').symm

end
end Rubik
