import Cube.Hilbert

/-!
# The polynomial filter, including accumulation of recurrence errors

We only need the expanding part of the interval. Successive differences of
the normalized iterates give the triangular error factor directly.
-/
namespace Rubik
noncomputable section

def cheb (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | n+2 => 2*z*cheb z (n+1) - cheb z n

def dc (z : ℝ) (n : ℕ) := cheb z (n+1) - cheb z n

theorem dc_succ (z : ℝ) (n : ℕ) :
    dc z (n+1) = 2*(z-1)*cheb z (n+1) + dc z n := by
  unfold dc
  rw [show cheb z (n+1+1) = 2*z*cheb z (n+1) - cheb z n by rfl]
  ring

theorem cheb_grows {z : ℝ} (h : 1 ≤ z) (n : ℕ) : 1 ≤ cheb z n ∧ 0 ≤ dc z n := by
  induction n with
  | zero =>
    simp only [dc,cheb]
    exact ⟨le_rfl,sub_nonneg.mpr h⟩
  | succ n ih =>
    have hn := ih.1.trans (sub_nonneg.mp ih.2)
    refine ⟨hn,?_⟩
    rw [dc_succ]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (zero_le_one.trans hn)) ih.2

theorem cheb_pos {z : ℝ} (h : 1 ≤ z) (n : ℕ) : 0 < cheb z n :=
  zero_lt_one.trans_le (cheb_grows h n).1

theorem cheb_mono {z y : ℝ} (h : 1 ≤ z) (k : z ≤ y) (n : ℕ) :
    cheb z n ≤ cheb y n ∧ dc z n ≤ dc y n := by
  induction n with
  | zero => simp [dc,cheb,k]
  | succ n ih =>
    have hn : cheb z (n+1) ≤ cheb y (n+1) := by
      unfold dc at ih
      linarith [ih.1,ih.2]
    refine ⟨hn,?_⟩
    rw [dc_succ,dc_succ]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right k 1) (by norm_num))
      hn (cheb_pos h _).le (mul_nonneg (by norm_num) (sub_nonneg.mpr (h.trans k)))) ih.2

def affine (b y : ℝ) := (2*y+1/3-b)/(1/3+b)

theorem affine_order {a b y : ℝ} (hb : 0 < b) (h : b < a) (hy : a ≤ y) :
    1 ≤ affine b a ∧ affine b a ≤ affine b y := by
  have d : 0 < 1/3+b := by linarith
  unfold affine
  exact ⟨(le_div_iff₀ d).mpr (by linarith),div_le_div_of_nonneg_right (by linarith) d.le⟩

def gain (a b : ℝ) (m j : ℕ) := a^j * cheb (affine b a) m

theorem gain_pos {a b : ℝ} (hb : 0 < b) (h : b < a) (m j : ℕ) :
    0 < gain a b m j :=
  mul_pos (pow_pos (hb.trans h) _) (cheb_pos (affine_order hb h le_rfl).1 m)

theorem gain_le {a b y : ℝ} (hb : 0 < b) (h : b < a) (hy : a ≤ y) (m j : ℕ) :
    gain a b m j ≤ gain y b m j := by
  have c := affine_order hb h hy
  exact mul_le_mul (pow_le_pow_left₀ (hb.trans h).le hy _)
    (cheb_mono c.1 c.2 m).1 (cheb_pos c.1 m).le (pow_nonneg ((hb.trans h).le.trans hy) _)

def tri (n : ℕ) : ℝ := 1 + (n:ℝ)*(n+1)/2
def post (a b : ℝ) (m f : ℕ) : ℝ := ∑ j ∈ Finset.range f, (gain a b m (j+1))⁻¹
def allowance (a b : ℝ) (m f : ℕ) := tri m + post a b m f

theorem tri_succ (n : ℕ) : tri (n+1) = tri n + (n+1:ℝ) := by
  unfold tri
  push_cast
  ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {z ε : ℝ} {v : ℕ → V}

def normalized (p : ℕ → ℝ) (v : ℕ → V) (n : ℕ) := (p n)⁻¹ • v n

theorem normed_eq {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (v : ℕ → V) (n : ℕ) :
    p n • normalized p v n = v n := smul_inv_smul₀ (hp n).ne' _

theorem normed_scale (p : ℕ → ℝ) (v : ℕ → V) (n : ℕ) (hp : 0 < p n) :
    ‖normalized p v n‖ = (p n)⁻¹ * ‖v n‖ := by
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]

def chebResidual (z : ℝ) (v : ℕ → V) : ℕ → V
  | 0 => v 1 - z • v 0
  | n+1 => v (n+2) - ((2*z) • v (n+1) - v n)

theorem cheb_difference (hz : 1 ≤ z) (v : ℕ → V) (n : ℕ) :
    let c := cheb z
    let u := normalized c v
    c (n+2) • (u (n+2) - u (n+1)) =
      chebResidual z v (n+1) + c n • (u (n+1)-u n) := by
  intro c u
  have e (j : ℕ) : c j • u j = v j := normed_eq (cheb_pos hz) v _
  rw [smul_sub,e,chebResidual,smul_sub,e]
  rw [show c (n+2) = 2*z*c (n+1) - c n by rfl,sub_smul,mul_smul,e]
  abel

/-- The normalized error introduced at stage i propagates with multiplier
at most m-i+1 after m stages. -/
theorem cheb_increment (hz : 1 ≤ z) {m : ℕ}
    (err : ∀ i < m, ‖chebResidual z v i‖ ≤ ε) (n : ℕ) (hn : n < m) :
    let c := cheb z
    let u := normalized c v
    c (n+1) * ‖u (n+1)-u n‖ ≤ ((n:ℝ)+1)*ε := by
  let c := cheb z
  let u := normalized c v
  have hp : ∀ j, 0 < c j := cheb_pos hz
  have e (j : ℕ) : c j • u j = v j := normed_eq hp v _
  change c (n+1) * ‖u (n+1)-u n‖ ≤ _
  induction n with
  | zero =>
    have he : c 1 • (u 1-u 0) = chebResidual z v 0 := by
      rw [smul_sub,e,chebResidual]
      have f : u 0 = v 0 := by simpa [c,cheb] using e 0
      rw [f]
      rfl
    rw [Nat.cast_zero,zero_add (1:ℝ),one_mul,← abs_of_pos (hp 1),← Real.norm_eq_abs,
      ← norm_smul,he]
    exact err 0 hn
  | succ n ih =>
    have k := ih (by omega)
    have hle : c n * ‖u (n+1)-u n‖ ≤ (n+1:ℝ)*ε :=
      (mul_le_mul_of_nonneg_right (sub_nonneg.mp (cheb_grows hz n).2) (norm_nonneg _)).trans k
    have ed : c (n+2) • (u (n+2) - u (n+1)) =
        chebResidual z v (n+1) + c n • (u (n+1)-u n) := cheb_difference hz v n
    rw [← abs_of_pos (hp (n+2)),← Real.norm_eq_abs,← norm_smul,ed]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hp n)]
    change ‖chebResidual z v (n+1)‖ + c n * ‖u (n+1)-u n‖ ≤ _
    push_cast
    linarith [err (n+1) hn]

theorem cheb_drift (hz : 1 ≤ z) {m : ℕ} {x : V} (init : ‖v 0-x‖ ≤ ε)
    (err : ∀ i < m, ‖chebResidual z v i‖ ≤ ε) :
    ‖normalized (cheb z) v m - x‖ ≤ tri m * ε := by
  let u := normalized (cheb z) v
  change ‖u m - x‖ ≤ _
  induction m with
  | zero => simpa [u,normalized,cheb,tri] using init
  | succ m ih =>
    have hm := cheb_increment hz err m (Nat.lt_succ_self _)
    have aux : ‖u (m+1)-u m‖ ≤ (m+1:ℝ)*ε := by
      apply le_trans _ hm
      exact le_mul_of_one_le_left (norm_nonneg _) (cheb_grows hz (m+1)).1
    have k := ih (fun i hi => err i (by omega))
    rw [tri_succ,add_mul,add_comm (tri m * ε)]
    exact (norm_sub_le_norm_sub_add_norm_sub (u (m+1)) (u m) x).trans (add_le_add aux k)

theorem post_drift {a b y : ℝ} (hb : 0 < b) (ha : b < a) (hy : a ≤ y)
    {m f : ℕ} (err : ∀ j < f, ‖v (j+1) - y • v j‖ ≤ ε) :
    let u := normalized (gain y b m) v
    ‖u f-u 0‖ ≤ post a b m f * ε := by
  intro u
  have p := gain_pos hb (ha.trans_le hy) m
  have e (j : ℕ) : gain y b m j • u j = v j := normed_eq p v j
  induction f with
  | zero => simp [post]
  | succ n ih =>
    have k := ih (fun i hi => err i (by omega))
    have he : gain y b m (n+1) • (u (n+1) - u n) = v (n+1) - y • v n := by
      rw [smul_sub,e]
      have eq : gain y b m (n+1) = y*gain y b m n := by rw [gain,gain,pow_succ',mul_assoc]
      rw [eq,mul_smul,e]
    have h1 := err n n.lt_succ_self
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos (p _)] at h1
    have h2 : ‖u (n+1)-u n‖ ≤ (gain a b m (n+1))⁻¹ * ε := by
      rw [le_inv_mul_iff₀ (gain_pos hb ha _ _)]
      exact (mul_le_mul_of_nonneg_right (gain_le hb ha hy _ _) (norm_nonneg _)).trans h1
    rw [post,Finset.sum_range_succ,add_mul,add_comm (_ * ε)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (u n) _).trans (add_le_add h2 k)

end
end Rubik
