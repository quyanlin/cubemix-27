import Cube.Harmonic

/-!
# The analytic comparisons from three faces to the full walk

The arguments use real intertwining maps. They work for arbitrary finite
orthogonal representations, including the regular representation of G.
No assumption on a decomposition into irreducibles is needed.
-/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

section Exclusions
variable {V W Y : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]

/-- The relevant eigenspaces of a specified test matrix are zero. -/
def Excludes (Z : Submodule ℝ V) (A : Op V) (bad : ℝ → Prop) : Prop :=
  ∀ x ∈ Z, ∀ l, bad l → A x = l • x → x = 0

def missing4 (U : Family V) (i j : Pair) (W4 : Family W) (D : Family Y) :=
  outside (fourSet i j) U W4 ⊓ outside (fourSet i j) U D

def Missing4Bound (U : Family V) (i j : Pair) (W4 : Family W) (D : Family Y) :=
  Excludes (missing4 U i j W4 D) (unlazy (four (proj U) i j)) (fun l => 901/1000 < l)

def PureBound (D : Family V) (i j : Pair) (W4 : Family W) :=
  Excludes (outside (fourSet i j) D W4) (test4 (proj D) i j) (fun l => l < 0)

def NoGap (U : Family V) :=
  Excludes ⊤ (step U) (fun l => 8/9 < l ∧ l < 1)

def TripleBound (U : Family V) (i : Pair) (f : Face) (W3 : Family W) :=
  Excludes (outside (threeSet i f) U W3) (unlazy (triple (proj U) i f)) (fun l => t ≤ l)

theorem missing_stable (U : Family V) (i j : Pair) (W4 : Family W) (D : Family Y) :
    Stable (fourSet i j) U (missing4 U i j W4 D) :=
  (outside_stable _ _ _).inf (outside_stable _ _ _)

theorem high_avoids {U : Family V} {A : Family W} {D : Family Y}
    {i j : Pair} {I : Type} [AddCommGroup I] [Module ℝ I] {J : Family I}
    (h : Missing4Bound J i j A D) {x : V} (hx : x ∈ missing4 U i j A D)
    {l : ℝ} (hl : w < l) (he : four (proj U) i j x = l • x) :
    x ∈ outside (fourSet i j) U J := by
  intro T ht
  refine h (T x) ⟨outside_map hx.1 ht,outside_map hx.2 ht⟩ ((4*l-1)/3) ?_
    (unlazy_eigen _ _ _ (ht.four.eig he))
  change (901:ℝ)/1000 < (4*l-1)/3
  unfold w at hl
  linarith

theorem avoid_induced {R : G →* Op V} {A : Family W} {s : Set Face} {I : Type}
    (D : Table Set.univ s I) (h : NoGap (D.induce A)) {x : V} {l : ℝ}
    (hl : 8/9 < l ∧ l < 1) (he : step (faces R) x = l • x) :
    x ∈ outside s (faces R) A := by
  apply D.restrict_outside R
  intro T ht
  exact h _ Submodule.mem_top l hl (ht.step.eig he)

end Exclusions

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : G →* Op V} {U : Family V} {X Z : Submodule ℝ V} {B A C : Op V}
  {s : Set Face} {i j : Pair} {f : Face}

/-- A stable subspace on which a triple comparison holds and which contains
all large four-face eigenvectors under consideration. -/
def Guard (s : Set Face) (U : Family V) (X : Submodule ℝ V) (B A : Op V) : Prop :=
  ∃ Y : Submodule ℝ V, Stable s U Y ∧ PosOn Y A ∧
    ∀ x ∈ X, ∀ l : ℝ, w < l → B x = l • x → x ∈ Y

theorem Guard.mid (h : Guard s U X B A) (k : Guard s U X B C) :
    Guard s U X B (Rubik.mid A C) := by
  obtain ⟨Y,hY,pY,cY⟩ := h
  obtain ⟨W,hW,pW,cW⟩ := k
  refine ⟨Y ⊓ W,hY.inf hW,?_,fun x hx l hl he => ⟨cY x hx l hl he,cW x hx l hl he⟩⟩
  intro x hx
  rw [form_mid]
  exact div_nonneg (add_nonneg (pY x hx.1) (pW x hx.2)) (by norm_num)

variable [FiniteDimensional ℝ V]

theorem triple_form {W : Type} [AddCommGroup W] [Module ℝ W] {W3 : Family W}
    (h : Unitary R) (k : TripleBound (faces R) i f W3) :
    PosOn (outside (threeSet i f) (faces R) W3) (defect alpha (triple (proj (faces R)) i f)) := by
  refine defect_pos (sym_triple h.projections i f) (outside_stable _ _ _).triple
    (pos_triple h.projections i f) _ ?_
  intro x hx hn l he
  by_contra! hl
  apply hn
  refine k x hx _ ?_ (unlazy_eigen _ _ _ he)
  change t ≤ (4*l-1)/3
  unfold alpha at hl
  linarith

theorem guard_of_table {W Y J I : Type}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup J] [Module ℝ J]
    {W4 : Family W} {D : Family Y} {W3 : Family J}
    {a : Pair} (T : Table (fourSet i j) (threeSet a f) I)
    (h : Unitary R) (k : TripleBound (faces R) a f W3)
    (m : Missing4Bound (T.induce W3) i j W4 D) :
    Guard (fourSet i j) (faces R) (missing4 (faces R) i j W4 D)
      (four (proj (faces R)) i j) (defect alpha (triple (proj (faces R)) a f)) :=
  ⟨outside _ _ (T.induce W3),outside_stable _ _ _,
   fun x hx => triple_form h k x (T.restrict_outside R hx),
   fun _ hx _ hl he => high_avoids m hx hl he⟩

theorem four_low (h : Unitary R) (hi : i.neg = opp i.pos) (hj : j.neg = opp j.pos)
    (k : Stable (fourSet i j) (faces R) X)
    (d : ∀ x ∈ X, x ≠ 0 → ∀ l : ℝ, four (proj (faces R)) i j x = l • x → l ≤ w) :
    PosOn X (test4 (proj (faces R)) i j) := by
  have a := axis_bounds (h.projections i.pos) (h.projections i.neg)
    (rotComm (faces_opp R i hi))
  have b := axis_bounds (h.projections j.pos) (h.projections j.neg)
    (rotComm (faces_opp R j hj))
  obtain ⟨p,q,r'⟩ := bounds8 (a:=axis (proj (faces R)) i) (b:=axis (proj (faces R)) j)
    (fun x => (a x).1) (fun x => (b x).1) (fun x => (a x).2) (fun x => (b x).2)
  exact harmonic (sym_four h.projections i j) k.four (pos_four h.projections i j) d p q r'

theorem four_of_guard (h : Unitary R) (hi : i.neg = opp i.pos) (hj : j.neg = opp j.pos)
    (k : Stable (fourSet i j) (faces R) X)
    (d : Guard (fourSet i j) (faces R) X (four (proj (faces R)) i j)
      (test4 (proj (faces R)) i j)) :
    PosOn X (test4 (proj (faces R)) i j) := by
  obtain ⟨Y,hy,p,c⟩ := d
  have hz := k.inf hy
  refine split_pos (sym_test h.projections _ _) hz.test4 inf_le_left (fun x hx => p x hx.2)
    (four_low h hi hj (k.inf (h.orthogonal hz)) ?_)
  intro x hx hn l he
  exact le_of_not_gt fun hl => hn (orth_zero (Z:=X ⊓ Y) ⟨hx.1,c x hx.1 l hl he⟩ hx.2)

theorem four_guards (h : Unitary R) (hi : i.neg = opp i.pos) (hj : j.neg = opp j.pos)
    (k : Stable (fourSet i j) (faces R) X)
    (d1 : Guard (fourSet i j) (faces R) X (four (proj (faces R)) i j)
      (defect alpha (triple (proj (faces R)) i j.pos)))
    (d2 : Guard (fourSet i j) (faces R) X (four (proj (faces R)) i j)
      (defect alpha (triple (proj (faces R)) i j.neg)))
    (d3 : Guard (fourSet i j) (faces R) X (four (proj (faces R)) i j)
      (defect alpha (triple (proj (faces R)) j i.pos)))
    (d4 : Guard (fourSet i j) (faces R) X (four (proj (faces R)) i j)
      (defect alpha (triple (proj (faces R)) j i.neg))) :
    PosOn X (test4 (proj (faces R)) i j) := by
  apply four_of_guard h hi hj k
  rw [three_to_four _ (fun u => (h.projections u).2)]
  exact (d1.mid d2).mid (d3.mid d4)

/-- Add back the pure corner module, still working outside W₄. -/
theorem four_complete {W Y : Type} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y] [Module ℝ Y] {W4 : Family W} {D : Family Y}
    (h : Unitary R) (k : PureBound D i j W4)
    (d : PosOn (missing4 (faces R) i j W4 D) (test4 (proj (faces R)) i j)) :
    PosOn (outside (fourSet i j) (faces R) W4) (test4 (proj (faces R)) i j) := by
  refine eig_pos (sym_test h.projections i j) (outside_stable _ _ _).test4 ?_
  intro x hx hn l he
  by_contra! hl
  have hm : x ∈ outside (fourSet i j) (faces R) D :=
    fun T ht => k _ (outside_map hx ht) l hl (ht.test4.eig he)
  exact (not_le_of_gt hl) (d.eig ⟨hx,hm⟩ hn he)

omit [FiniteDimensional ℝ V] in
/-- The last averaging step forces any eigenvalue in the gap to satisfy
λ ≤ ρ, an impossibility. -/
theorem six_exclusion (U : Family V)
    (h : ∀ x : V, ∀ l : ℝ, 8/9 < l ∧ l < 1 → step U x = l • x →
      0 ≤ form (test4 (proj U) rl ud) x ∧ 0 ≤ form (test4 (proj U) rl fb) x ∧
      0 ≤ form (test4 (proj U) ud fb) x) :
    NoGap U := by
  intro x _ l hl he
  by_contra hn
  obtain ⟨a,b,c⟩ := h x l hl he
  have hv : 0 ≤ form (mean3 (test4 (proj U) rl ud) (test4 (proj U) rl fb)
      (test4 (proj U) ud fb)) x := by
    rw [form_mean]
    exact div_nonneg (add_nonneg (add_nonneg a b) c) (by norm_num)
  rw [four_to_six,form_smul,form_eig
    (defect_eigen _ x t _ (from_step_eigen U x l he))] at hv
  have hp : 0 < (1+3*l)/4 := by linarith [hl.1]
  have hq : t-(1+3*l)/4 < 0 := by unfold t; linarith [hl.1]
  exact (not_le_of_gt (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<3/4)
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp hq)
      (real_inner_self_pos.mpr hn)))) hv

end
end Rubik
