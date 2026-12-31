import Cube.Shortcut

/-!
# Group sampling, the clipped control and the upper observation

Only marginal uniformity, invariance under the required exchanges, and the
uniform choice of one of the eight positions enter these finite identities.
There is no assertion about the source of physical random bits.
-/
namespace Rubik
noncomputable section
open Classical

abbrev Batch := Fin 8 → G
abbrev Panel := Fin 5 → Batch

def clip (x : ℝ) : ℝ := max (-1/10) (min (1/10) x)

theorem clip_odd (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem clip_le (x : ℝ) : clip x ≤ 1/10 :=
  max_le (by norm_num) (min_le_left _ _)

def adjust (c : Batch → ℝ) (b : Panel) :=
  (1/4:ℝ) * ∑ j : Fin 4, clip (c (b j.succ) - c (b 0))

theorem adjust_le (c : Batch → ℝ) (b : Panel) : adjust c b ≤ 1/10 := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun j : Fin 4 => fun _ => clip_le (c (b j.succ)-c (b 0)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  unfold adjust
  linarith

structure Sampling where
  law : Law
  panel : law.Ω → Panel
  uniform : ∀ i, law.UniformOn (fun w => panel w 0 i)
  symmetry : ∀ (j : Fin 4) (f : Batch → Batch → ℝ),
    law.E (fun w => f (panel w j.succ) (panel w 0)) =
    law.E (fun w => f (panel w 0) (panel w j.succ))

theorem Sampling.adjust_zero (B : Sampling) (c : Batch → ℝ) :
    B.law.E (fun w => adjust c (B.panel w)) = 0 := by
  let k := fun (j : Fin 4) (w : B.law.Ω) =>
    clip (c (B.panel w j.succ) - c (B.panel w 0))
  have each (j : Fin 4) : B.law.E (k j) = 0 := by
    have ex := B.symmetry j (fun x y => clip (c x - c y))
    have eq : B.law.E (k j) = B.law.E (fun w => (-1) * k j w) := by
      refine ex.trans (B.law.congr ?_)
      intro w
      rw [← neg_sub,clip_odd,neg_one_mul]
    rw [B.law.times _ (k j)] at eq
    linarith
  unfold adjust
  rw [B.law.times _ (fun w => ∑ j, k j w), B.law.sum k]
  simp only [each,Finset.sum_const_zero,mul_zero]

structure Controls (S : Search) where
  sign : G → ℝ
  binary : ∀ x, sign x = 1 ∨ sign x = -1
  shift : Batch → Fin 8 → ℝ
  zero : ∀ b, ∑ i, shift b i = 0
  ceiling : ∀ b i, shift b i ≤ 4/100 + min 1 (S (b i)).R
  c : Batch → ℝ

variable {S : Search} (P : Protocol S) (C : Controls S)

/-- The observation if position i is selected in a fixed panel. -/
def V (b : Panel) (i : Fin 8) (w : (P (b 0 i)).law.Ω) :=
  (P (b 0 i)).Z (C.sign (b 0 i)) w + C.shift (b 0) i + adjust C.c b

theorem V_ceiling (b : Panel) (i : Fin 8) (w : (P (b 0 i)).law.Ω) :
    V P C b i w ≤ 114/100 := by
  have t := (P (b 0 i)).Z_le (C.sign (b 0 i)) w
  have u := C.ceiling (b 0) i
  have h (a : ℝ) : posPart (1-a) + min 1 a = 1 := by
    rcases le_total 1 a with ha|ha
    · rw [posPart,max_eq_right (sub_nonpos.mpr ha),min_eq_left ha,zero_add]
    · rw [posPart,max_eq_left (sub_nonneg.mpr ha),min_eq_right ha,sub_add_cancel]
  unfold V
  linarith [adjust_le C.c b,h (S (b 0 i)).R]

/-- The inner mean is over a trial at the selected position. The outer
finite sum selects that position uniformly given the full panel. -/
def averageV (b : Panel) : ℝ := (1/8:ℝ) * ∑ i, (P (b 0 i)).law.E (V P C b i)

theorem panel_identity (exc : ∀ x, (P x).Exchangeable) (b : Panel) :
    averageV P C b = (1/8:ℝ) * ∑ i, (P (b 0 i)).expected + adjust C.c b := by
  have col (i : Fin 8) :
      (P (b 0 i)).law.E (V P C b i) =
      (P (b 0 i)).expected + C.shift (b 0) i + adjust C.c b := by
    let p := P (b 0 i)
    let u := p.Z (C.sign (b 0 i))
    change p.law.E (fun w => u w + C.shift (b 0) i + adjust C.c b) = _
    rw [p.law.add (fun w => u w + C.shift (b 0) i) (fun _ => adjust C.c b),
      p.law.add u (fun _ => C.shift (b 0) i),p.law.const,p.law.const]
    dsimp only [u,p]
    rw [Design.Z_mean _ (exc _) (C.binary _)]
  simp only [averageV,col,Finset.sum_add_distrib,C.zero,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem V_mean (B : Sampling) (exc : ∀ x, (P x).Exchangeable) :
    B.law.E (fun w => averageV P C (B.panel w)) = U27 P := by
  let f := fun (i : Fin 8) (w : B.law.Ω) => (P (B.panel w 0 i)).expected
  have k (i : Fin 8) : B.law.E (f i) = U27 P :=
    Law.uniform_cube (B.uniform i) (fun x => (P x).expected)
  rw [B.law.congr (fun w => panel_identity P C exc (B.panel w)),
    B.law.add (fun w => (1/8:ℝ) * ∑ i, f i w) (fun w => adjust C.c (B.panel w)),
    B.adjust_zero,B.law.times _ (fun w => ∑ i, f i w),B.law.sum f]
  simp only [k,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end
end Rubik
