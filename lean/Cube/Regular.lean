import Cube.Comparison

/-! # The regular action and the actual 18-move transition operator -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

abbrev Vec (I : Type) := EuclideanSpace ℝ I

variable {I : Type}

def vec (f : I → ℝ) : Vec I := (WithLp.equiv 2 _).symm f
@[simp] theorem vec_apply (f : I → ℝ) (i : I) : vec f i = f i := rfl

def coord (I : Type) : Vec I ≃ₗ[ℝ] (I → ℝ) := WithLp.linearEquiv 2 ℝ _

theorem inner_vec [Fintype I] (u v : Vec I) : ⟪u,v⟫ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  exact mul_comm _ _

def delta (i : I) : Vec I := by
  classical
  exact EuclideanSpace.single i 1

theorem delta_val [DecidableEq I] (i j : I) : delta i j = if j = i then 1 else 0 := by
  classical
  have e := @EuclideanSpace.single_apply I ℝ _ (fun a b => Classical.propDecidable (a=b)) i 1 j
  exact e.trans (by by_cases h : j = i <;> simp [h])

theorem inner_delta [Fintype I] (i : I) (x : Vec I) : ⟪delta i,x⟫ = x i := by
  classical
  rw [delta,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem inner_delta' [Fintype I] (i : I) (x : Vec I) : ⟪x,delta i⟫ = x i := by
  rw [real_inner_comm,inner_delta]

def ones (I : Type) : Vec I := vec fun _ => 1

theorem ones_inner [Fintype I] (u : Vec I) : ⟪ones I,u⟫ = ∑ i, u i := by
  simp only [inner_vec,ones,vec_apply,one_mul]

theorem inner_ones [Fintype I] (u : Vec I) : ⟪u,ones I⟫ = ∑ i, u i := by
  rw [real_inner_comm,ones_inner]

theorem ones_sq [Fintype I] : ⟪ones I,ones I⟫ = (Fintype.card I:ℝ) := by
  rw [ones_inner]; simp [ones]

def regular (H : Type) [Group H] : H →* Op (Vec H) where
  toFun g :=
    { toFun := fun u => vec fun x => u (g⁻¹*x)
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl }
  map_one' := by
    ext u x
    change u ((1:H)⁻¹*x) = u x
    rw [inv_one, one_mul]
  map_mul' := by
    intro g h
    ext u x
    change u ((g*h)⁻¹*x) = u (h⁻¹*(g⁻¹*x))
    rw [mul_inv_rev,mul_assoc]

theorem regular_apply {H : Type} [Group H] (g : H) (u : Vec H) (x : H) :
    regular H g u x = u (g⁻¹*x) := rfl

theorem regular_inner {H : Type} [Group H] [Fintype H] (g : H) (x y : Vec H) :
    ⟪regular H g x,regular H g y⟫ = ⟪x,y⟫ := by
  rw [inner_vec,inner_vec]
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun i => x i * y i)

abbrev CubeSpace := Vec G
def turns := faces (regular G)
def P := step turns

theorem cube_unitary : Unitary (regular G) := regular_inner
theorem cube_proj : ∀ f, IsProj (proj turns f) := cube_unitary.projections
theorem P_sym : P.IsSymmetric := sym_unlazy (sym_six cube_proj)

theorem three_inverse (f : Face) :
    (q f)⁻¹ * ((q f)⁻¹ * (q f)⁻¹) = q f := by
  rw [← mul_inv_rev,← mul_inv_rev, mul_assoc,← q_inverse, inv_inv]

theorem two_inverse (f : Face) :
    (q f)⁻¹ * (q f)⁻¹ = q f * q f := by
  have e := congrArg (fun g : G => q f * g) (three_inverse f)
  simpa only [mul_inv_cancel_left] using e

theorem avg_coord (f : Face) (u : CubeSpace) (x : G) :
    proj turns f u x = (u x + faceSum f u x)/4 := by
  simp only [proj,turns,faces,rotAvg,LinearMap.smul_apply,LinearMap.add_apply,
    Module.End.one_apply,Module.End.mul_apply,PiLp.smul_apply,PiLp.add_apply,
    smul_eq_mul,regular_apply,faceSum]
  have e1 : (q f)⁻¹*x = q f * (q f * (q f * x)) := by rw [q_inverse,mul_assoc,mul_assoc]
  have e2 : (q f)⁻¹*((q f)⁻¹*x) = q f * (q f * x) := by rw [← mul_assoc,two_inverse,mul_assoc]
  have e3 : (q f)⁻¹*((q f)⁻¹*((q f)⁻¹*x)) = q f*x := by rw [e2,inv_mul_cancel_left]
  rw [e3,e2,e1]
  ring

/-- On observables this is the transition matrix; on masses it is the
forward equation as well, by symmetry. -/
theorem P_apply (u : CubeSpace) (x : G) : P u x = walk (fun y => u y) x := by
  simp only [P,step,unlazy,six,mean3,axis,mid,rl,ud,fb,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.sub_apply,Module.End.one_apply,
    PiLp.smul_apply,PiLp.sub_apply,PiLp.add_apply,smul_eq_mul,
    avg_coord,walk,total]
  ring

theorem P_const : P (ones G) = ones G := by
  apply PiLp.ext
  intro x
  rw [P_apply]
  norm_num [walk,total,faceSum,ones]

theorem P_score : P (vec score) = (8/9:ℝ) • vec score := by
  apply PiLp.ext
  intro x
  rw [P_apply]
  exact score_eigen x

theorem vec_score_ne : vec score ≠ 0 := by
  intro h
  exact score_nonzero (funext fun x => congrArg (fun v : CubeSpace => v x) h)

theorem six_bound (u : CubeSpace) :
    form (six (proj turns)) u ≤ ⟪u,u⟫ ∧
    (form (six (proj turns)) u = ⟪u,u⟫ → ∀ f, form (proj turns f) u = ⟪u,u⟫) := by
  have a := (cube_proj 0).bound u
  have b := (cube_proj 1).bound u
  have c := (cube_proj 2).bound u
  have d := (cube_proj 3).bound u
  have e := (cube_proj 4).bound u
  have g := (cube_proj 5).bound u
  simp only [six,form_mean,axis,form_mid,rl,ud,fb]
  constructor
  · linarith
  · intro he f
    have hf : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 := by revert f; decide
    rcases hf with h|h|h|h|h|h <;> rw [h] <;> linarith

theorem P_fixed (u : CubeSpace) (h : P u = u) : u = u 1 • ones G := by
  have hs : six (proj turns) u = u := by
    have he := from_step_eigen turns u 1 (by rw [one_smul]; exact h)
    norm_num at he
    exact he
  have ha (f : Face) : proj turns f u = u :=
    (cube_proj f).fixed ((six_bound u).2 (by rw [form,hs]) f)
  have hb (f : Face) : turns f u = u := by
    have he : turns f (proj turns f u) = proj turns f u :=
      DFunLike.congr_fun (rotAbsorb (faces_four (regular G) f)) u
    rwa [ha] at he
  have hi (f : Face) (x : G) : u (q f * x) = u x := by
    have he : u ((q f)⁻¹*(q f*x)) = u (q f*x) :=
      congrArg (fun v : CubeSpace => v (q f*x)) (hb f)
    rw [inv_mul_cancel_left] at he
    exact he.symm
  apply PiLp.ext
  intro x
  simpa only [PiLp.smul_apply,ones,vec_apply,smul_eq_mul,mul_one] using
    (constant_of_invariant (fun y => u y) hi x)

theorem P_range {u : CubeSpace} {l : ℝ} (hn : u ≠ 0) (he : P u = l • u) :
    -1/3 ≤ l ∧ l ≤ 1 := by
  have hs := from_step_eigen turns u l he
  have hp := (pos_six cube_proj).eig hn hs
  have hh := (six_bound u).1
  rw [form_eig hs] at hh
  have hb : (1+3*l)/4 ≤ 1 := (mul_le_mul_iff_of_pos_right (real_inner_self_pos.mpr hn)).mp
    (by simpa using hh)
  constructor <;> linarith

theorem P_radius (h : NoGap turns) {u : CubeSpace} {l : ℝ} (hn : u ≠ 0)
    (he : P u = l • u) (hl : l ≠ 1) : |l| ≤ 8/9 := by
  obtain ⟨a,b⟩ := P_range hn he
  rw [abs_le]
  exact ⟨by linarith,le_of_not_gt fun ht => hn (h _ Submodule.mem_top l
    ⟨ht,lt_of_le_of_ne b hl⟩ he)⟩

def nontrivialSpectrum : Set ℝ :=
  {a | ∃ l : ℝ, l ≠ 1 ∧ ∃ u : CubeSpace, u ≠ 0 ∧ P u = l • u ∧ a = |l|}

theorem radius (h : NoGap turns) : IsGreatest nontrivialSpectrum (8/9) := by
  refine ⟨⟨8/9,by norm_num,vec score,vec_score_ne,P_score,(abs_of_pos (by norm_num : (0:ℝ)<8/9)).symm⟩,?_⟩
  rintro a ⟨l,hl,u,hn,he,rfl⟩
  exact P_radius h hn he hl

end
end Rubik
