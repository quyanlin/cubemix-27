import Cube.UpperObservation

/-!
# Linking the two observations to the theoretical bounds

The sampled scramble is a word of 26 moves. The score uses its inverse.
The grouped upper observation is integrated first over the selected
trial, then over the group position, then over the five groups.
-/
namespace Rubik
noncomputable section
open Reduction
open Classical

def asRaw {n : ℕ} (u : Word) (h : u.length = n) : Raw n :=
  fun i => u.get ⟨i.val,h.symm ▸ i.isLt⟩

theorem asRaw_word {n : ℕ} (u : Word) (h : u.length = n) :
    List.ofFn (asRaw u h) = u := by
  subst n
  exact List.ofFn_get u

def reverseRaw {n : ℕ} (u : Raw n) : Raw n :=
  asRaw (inverseWord (List.ofFn u)) (by rw [inverse_length,List.length_ofFn])

theorem reverse_raw_word {n : ℕ} (u : Raw n) :
    List.ofFn (reverseRaw u) = inverseWord (List.ofFn u) := asRaw_word _ _

theorem reverse_raw_twice {n : ℕ} (u : Raw n) : reverseRaw (reverseRaw u) = u := by
  apply List.ofFn_injective
  rw [reverse_raw_word,reverse_raw_word,inverse_invol]

def revPerm (n : ℕ) : Equiv.Perm (Raw n) :=
  ⟨reverseRaw,reverseRaw,reverse_raw_twice,reverse_raw_twice⟩

theorem inverse_uniform {n : ℕ} {B : Law} {w : B.Ω → Raw n} (h : B.UniformOn w) :
    B.UniformOn (fun i => reverseRaw (w i)) := by
  intro z
  change (∑ i, if revPerm n (w i) = z then B.pr i else 0) = _
  simp only [Equiv.apply_eq_iff_eq_symm_apply]
  exact h _

theorem sampled_state {n : ℕ} (u : Raw n) :
    solvedBy (List.ofFn (reverseRaw u)) = product (List.ofFn u) := by
  rw [reverse_raw_word,solvedBy,inverse_product,solvedBy,inv_inv]

theorem lower_observation (S : Search) (g : Shape → ℝ) {B : Law}
    {w : B.Ω → Raw 26} {x : B.Ω → G} (hw : B.UniformOn w) (hx : B.UniformOn x) :
    B.E (fun i => H S g (reverseRaw (w i)) (x i)) ≤ d 26 :=
  (H_mean S g (inverse_uniform hw) hx).trans_le (lower26 S)

theorem upper_observation {S : Search} (P : Protocol S) (C : Controls S) (B : Sampling)
    (exc : ∀ x, (P x).Exchangeable) :
    d 27 ≤ B.law.E (fun w => averageV P C (B.panel w)) :=
  (upper27 P).trans_eq (V_mean P C B exc).symm

end
end Rubik
