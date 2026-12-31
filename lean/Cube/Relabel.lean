import Cube.Symmetry

/-! # Reducing all face choices to one calculation at each level -/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

section Identities
variable {V : Type} [AddCommGroup V] [Module ℝ V] (R : G →* Op V)

theorem mid_swap (a b : Op V) : mid a b = mid b a := by rw [mid,mid,add_comm]

theorem test_swap (A : Family V) (i j : Pair) : test4 A i j = test4 A j i := by
  unfold test4 four correction
  rw [mid_swap,add_comm (axis A i - _)]

theorem flipX_triple : triple (proj (faces (flipX.modify R))) rl 2 =
    triple (proj (faces R)) rl 2 := by
  unfold triple axis
  simp only [Mirror.change_proj]
  exact congrArg (fun b => mid b (proj (faces R) 2))
    (mid_swap (proj (faces R) 1) (proj (faces R) 0))

theorem flipX_two : two (proj (faces (flipX.modify R))) rl.pos 2 =
    two (proj (faces R)) rl.neg 2 := by
  unfold two
  simp only [Mirror.change_proj]
  rfl

theorem flipY_four : four (proj (faces (flipY.modify R))) rl ud =
    four (proj (faces R)) rl ud := by
  unfold four axis
  simp only [Mirror.change_proj]
  exact congrArg (mid (axis (proj (faces R)) rl)) (mid_swap (proj (faces R) 3) (proj (faces R) 2))

theorem swapXY_four : four (proj (faces (swapXY.modify R))) rl ud =
    four (proj (faces R)) rl ud := by
  unfold four axis
  simp only [Mirror.change_proj]
  exact mid_swap _ _

theorem flipY_triple : triple (proj (faces (flipY.modify R))) rl ud.pos =
    triple (proj (faces R)) rl ud.neg := by
  unfold triple axis
  simp only [Mirror.change_proj]
  rfl

theorem swapXY_triple_pos : triple (proj (faces (swapXY.modify R))) rl ud.pos =
    triple (proj (faces R)) ud rl.pos := by
  unfold triple axis
  simp only [Mirror.change_proj]
  rfl

theorem swapXY_triple_neg : triple (proj (faces (swapXY.modify R))) rl ud.neg =
    triple (proj (faces R)) ud rl.neg := by
  unfold triple axis
  simp only [Mirror.change_proj]
  rfl

theorem swapYZ_step : step (faces (swapYZ.modify R)) = step (faces R) := by
  unfold step six mean3 axis
  simp only [Mirror.change_proj]
  change unlazy ((1/3:ℝ) • (axis (proj (faces R)) rl + axis (proj (faces R)) fb +
    axis (proj (faces R)) ud)) = _
  rw [add_right_comm]
  rfl

theorem swapXZ_step : step (faces (swapXZ.modify R)) = step (faces R) := by
  unfold step six mean3 axis
  simp only [Mirror.change_proj]
  change unlazy ((1/3:ℝ) • (axis (proj (faces R)) fb + axis (proj (faces R)) ud +
    axis (proj (faces R)) rl)) = _
  rw [add_comm,← add_assoc,add_right_comm]
  rfl

theorem swapYZ_test : test4 (proj (faces (swapYZ.modify R))) rl ud =
    test4 (proj (faces R)) rl fb := by
  unfold test4 four axis
  simp only [Mirror.change_proj]
  rfl

theorem swapXZ_test : test4 (proj (faces (swapXZ.modify R))) rl ud =
    test4 (proj (faces R)) ud fb := by
  rw [test_swap _ ud fb]
  unfold test4 four axis
  simp only [Mirror.change_proj]
  rfl

end Identities

variable {V W Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {R : G →* Op V} {A : Family W} {D : Family Y}

/-- Only the R,U calculation is needed. Reflection in x supplies L,U. -/
theorem standard_three [FiniteDimensional ℝ V] (h : Unitary R)
    (p1 : PairData rl 2 rl.pos A) (k : Mirror.Transport flipX Lfaces A) :
    TripleBound (faces R) rl 2 A := by
  intro x hx l hl he
  by_contra hn
  have a := pair_strict p1 h hx hn hl he
  have hh := flipX.move_outside (R:=R) flipX_mem k hx
  have h' : unlazy (triple (proj (faces (flipX.modify R))) rl 2) x = l • x := by
    rw [flipX_triple]
    exact he
  have b := pair_strict p1 (flipX.unitary h) hh hn hl h'
  rw [flipX_two] at b
  have c := form_eig he
  rw [unlazy,form_smul,form_sub,form_smul,two_to_three,form_mid] at c
  rw [unlazy,form_smul,form_sub,form_smul] at a b
  have d : t * ⟪x,x⟫ ≤ l * ⟪x,x⟫ := mul_le_mul_of_nonneg_right hl real_inner_self_nonneg
  linarith

def Protection (R : G →* Op V) (A : Family W) (D : Family Y) (B : Op V) :=
  Guard Mfaces (faces R) (missing4 (faces R) rl ud A D)
    (four (proj (faces R)) rl ud) B

theorem transport_guard (m : Mirror) (hm : ∀ f ∈ Mfaces, m.π f ∈ Mfaces)
    (ha : Mirror.Transport m Mfaces A) (hd : Mirror.Transport m Mfaces D)
    (he : four (proj (faces (m.modify R))) rl ud = four (proj (faces R)) rl ud)
    {B : Op V} (k : Protection (m.modify R) A D B) :
    Protection R A D B := by
  obtain ⟨Z,hs,hp,hc⟩ := k
  refine ⟨Z,m.stable hm hs,hp,?_⟩
  intro x hx l hl e
  exact hc x ⟨m.move_outside hm ha hx.1,m.move_outside hm hd hx.2⟩ l hl (by rwa [he])

structure LocalSymmetries (A : Family W) (D : Family Y) where
  ya : Mirror.Transport flipY Mfaces A
  yd : Mirror.Transport flipY Mfaces D
  xa : Mirror.Transport swapXY Mfaces A
  xd : Mirror.Transport swapXY Mfaces D

theorem standard_four [FiniteDimensional ℝ V] (h : Unitary R)
    (sym : LocalSymmetries A D) (pure : PureBound D rl ud A)
    (k : ∀ R : G →* Op V, Unitary R → Protection R A D
      (defect alpha (triple (proj (faces R)) rl ud.pos))) :
    PosOn (outside Mfaces (faces R) A) (test4 (proj (faces R)) rl ud) := by
  have k' (R : G →* Op V) (hr : Unitary R) : Protection R A D
      (defect alpha (triple (proj (faces R)) rl ud.neg)) := by
    have e := transport_guard flipY flipY_mem sym.ya sym.yd (flipY_four R)
      (k _ (flipY.unitary hr))
    rwa [flipY_triple] at e
  have k3 := transport_guard swapXY swapXY_mem sym.xa sym.xd (swapXY_four R)
    (k _ (swapXY.unitary h))
  have k4 := transport_guard swapXY swapXY_mem sym.xa sym.xd (swapXY_four R)
    (k' _ (swapXY.unitary h))
  rw [swapXY_triple_pos] at k3
  rw [swapXY_triple_neg] at k4
  exact four_complete h pure
    (four_guards h rfl rfl (missing_stable _ _ _ _ _) (k R h) (k' R h) k3 k4)

/-- The three choices of omitted axis give a bound for the full walk. -/
theorem standard_six (h : Unitary R)
    (k : ∀ R : G →* Op V, Unitary R → ∀ x : V, ∀ l : ℝ,
      8/9 < l ∧ l < 1 → step (faces R) x = l • x →
      0 ≤ form (test4 (proj (faces R)) rl ud) x) :
    NoGap (faces R) := by
  apply six_exclusion
  intro x l hl he
  have b := k _ (swapYZ.unitary h) x l hl (by rwa [swapYZ_step])
  have c := k _ (swapXZ.unitary h) x l hl (by rwa [swapXZ_step])
  rw [swapYZ_test] at b
  rw [swapXZ_test] at c
  exact ⟨k R h x l hl he,b,c⟩

end
end Rubik
