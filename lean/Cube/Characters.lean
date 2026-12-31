import Cube.Hilbert

/-!
# Even flip sets, complementary characters and the twelve labels

Use the first eleven signs as independent coordinates. The last sign is
their product. A character is indexed by the subset omitting edge 12.
For the block label we then take the smaller of that subset and its
complement, choosing the one containing the marked edge in a tie.
-/
namespace Rubik.Fourier
noncomputable section

abbrev Edge := Fin 12
abbrev Bits := Fin 11 → Bool
abbrev Mask := Edge → Bool
abbrev Mark := Fin 288

theorem bits_card : Fintype.card Bits = 2048 := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  norm_num

def sgn : Bool → ℝ
  | false => 1
  | true => -1

theorem sgn_square (a : Bool) : sgn a * sgn a = 1 := by cases a <;> norm_num [sgn]

def parity (e : Bits) : Edge → ℝ := Fin.lastCases (motive:=fun _ => ℝ)
    (∏ j, sgn (e j)) (fun i => sgn (e i))

def expand (z : Bits) : Mask := Fin.lastCases (motive:=fun _ => Bool) false z
def invert (u : Mask) : Mask := fun j => !(u j)
def restrict (u : Mask) : Bits := fun j => u j.castSucc ^^ u (Fin.last 11)

theorem parity_square (e : Bits) (i : Edge) : parity e i * parity e i = 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [parity,Fin.lastCases_last,← Finset.prod_mul_distrib,sgn_square,Finset.prod_const_one]
  · simp only [parity,Fin.lastCases_castSucc,sgn_square]

theorem parity_even (e : Bits) : ∏ i, parity e i = 1 := by
  rw [Fin.prod_univ_castSucc]
  simp only [parity,Fin.lastCases_last,Fin.lastCases_castSucc,← Finset.prod_mul_distrib,
    sgn_square,Finset.prod_const_one]

theorem same_or_inv (u : Mask) : expand (restrict u) = u ∨ expand (restrict u) = invert u := by
  cases h : u (Fin.last 11) with
  | false =>
    left
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [expand,restrict,Fin.lastCases_last,Fin.lastCases_castSucc,h,Bool.xor_false]
  | true =>
    right
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [expand,restrict,invert,Fin.lastCases_last,Fin.lastCases_castSucc,h,Bool.xor_true, Bool.not_true]

def char (u : Mask) (y : Edge → ℝ) : ℝ := ∏ i, if u i then y i else 1

def chi (z e : Bits) : ℝ := ∏ i, if z i then sgn (e i) else 1

theorem chi_expand (z e : Bits) : char (expand z) (parity e) = chi z e := by
  rw [char,Fin.prod_univ_castSucc]
  simp only [expand,parity,Fin.lastCases_castSucc,Fin.lastCases_last,Bool.false_eq_true,
    ↓reduceIte,mul_one,chi]

theorem char_square (u : Mask) (e : Bits) : char u (parity e) * char u (parity e) = 1 := by
  rw [char,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split
  · exact parity_square e i
  · exact one_mul _

theorem char_complement (u : Mask) (e : Bits) :
    char (invert u) (parity e) = char u (parity e) := by
  have h : char (invert u) (parity e) * char u (parity e) = 1 := by
    refine Eq.trans ?_ (parity_even e)
    rw [char,char,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases h : u i <;> simp [invert,h]
  calc
    _ = char (invert u) (parity e) * (char u (parity e)*char u (parity e)) := by
      rw [char_square,mul_one]
    _ = _ := by rw [← mul_assoc,h,one_mul]

theorem chi_restrict (u : Mask) (e : Bits) : chi (restrict u) e = char u (parity e) := by
  rw [← chi_expand]
  rcases same_or_inv u with h|h
  · rw [h]
  · rw [h,char_complement]

def toggle (i : Fin 11) (z : Bits) : Bits := Function.update z i (!(z i))

theorem toggle_twice (i : Fin 11) (z : Bits) : toggle i (toggle i z) = z := by
  simp [toggle]

def togglePerm (i : Fin 11) : Equiv.Perm Bits := ⟨toggle i,toggle i,toggle_twice i,toggle_twice i⟩

theorem toggle_sign (i : Fin 11) (z e : Bits) :
    chi (toggle i z) e = sgn (e i) * chi z e := by
  let f (z : Bits) := fun j => if z j then sgn (e j) else 1
  have h : ∏ j ∈ Finset.univ.erase i, f (toggle i z) j = ∏ j ∈ Finset.univ.erase i, f z j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [f,toggle,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change ∏ j, f (toggle i z) j = sgn (e i) * ∏ j, f z j
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (f z) (Finset.mem_univ i),h,← mul_assoc]
  congr 1
  cases hz : z i <;> simp [f,toggle,hz,sgn_square]

theorem chi_sum (e e' : Bits) :
    ∑ z, chi z e * chi z e' = if e = e' then (2048:ℝ) else 0 := by
  split
  · next he =>
    subst e'
    simp only [← chi_expand,char_square,Finset.sum_const,Finset.card_univ,bits_card,nsmul_eq_mul]
    norm_num
  · next he =>
    obtain ⟨i,hi⟩ : ∃ i, e i ≠ e' i := by
      by_contra! h
      exact he (funext h)
    have neg : sgn (e i) * sgn (e' i) = -1 := by
      cases a : e i <;> cases b : e' i <;> simp_all [sgn]
    have h := Equiv.sum_comp (togglePerm i) (fun z => chi z e * chi z e')
    have flip (z : Bits) :
        chi (togglePerm i z) e * chi (togglePerm i z) e' = -(chi z e * chi z e') := by
      change chi (toggle i z) e * chi (toggle i z) e' = _
      rw [toggle_sign,toggle_sign,mul_mul_mul_comm,neg,neg_one_mul]
    simp only [flip,Finset.sum_neg_distrib] at h
    linarith

theorem inject {x : Bits → ℝ} (h : ∀ z, ∑ e, chi z e * x e = 0) (e : Bits) : x e = 0 := by
  have k : ∑ z, chi z e * (∑ i, chi z i * x i) = 0 := by
    simp only [h,mul_zero,Finset.sum_const_zero]
  simp only [Finset.mul_sum,← mul_assoc] at k
  rw [Finset.sum_comm] at k
  simp only [← Finset.sum_mul,chi_sum,ite_mul,zero_mul,Fintype.sum_ite_eq] at k
  linarith

def moved (p : Equiv.Perm Edge) (u : Mask) : Mask := fun i => u (p.symm i)

theorem chi_move (p : Equiv.Perm Edge) (d : Edge → ℝ) (z e e' : Bits)
    (h : ∀ i, parity e' i = d i * parity e (p i)) :
    chi z e' = char (expand z) d * chi (restrict (moved p (expand z))) e := by
  rw [← chi_expand z e',chi_restrict]
  unfold char
  rw [← Equiv.prod_comp p (fun i => if moved p (expand z) i then parity e i else 1)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [h,moved,Equiv.symm_apply_apply]
  split <;> simp

end
end Rubik.Fourier
