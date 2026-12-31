import Cube.Variation

/-!
# The fixed classification rule and the disjoint classes of longer solutions

Search results are finite sets, so duplicate reports have no multiplicity.
The hypotheses require only soundness of returned solutions.
-/
namespace Rubik
noncomputable section
open Reduction
open scoped symmDiff

def edgeContrast (x : G) (a b : Face) : ℝ :=
  (faceScore (ax a) (x.val (a,b,b)) : ℝ) - (faceScore (ax b) (x.val (a,b,b)) : ℝ)

/-- Each unoriented home edge appears once, in increasing order of its axes. -/
def edgeTotal (x : G) := ∑ a : Face, ∑ b : Face,
  if ax a < ax b then edgeContrast x a b else 0

structure Short (x : G) where
  found : Finset Stack
  normal' : ∀ w ∈ found, normal w
  length : ∀ w ∈ found, (render w).length ≤ 18
  solves : ∀ w ∈ found, product (render w) * x = 1

abbrev Search := ∀ x : G, Short x

namespace Short
variable {x : G} (D : Short x)

theorem correct (w : Stack) (hw : w ∈ D.found) : target w = x :=
  (target_render w).symm.trans ((solves_iff _ _).mp (D.solves w hw))

def small := D.found.filter fun w => (render w).length ≤ 17
def eighteen := D.found.filter fun w => (render w).length = 18
def S (n : ℕ) := mass n D.small
def T (n : ℕ) := mass n D.eighteen
def R := D.S 27 + D.T 27

theorem split (n : ℕ) : D.S n + D.T n = mass n D.found := by
  have h : D.eighteen = D.found.filter (fun w => ¬ (render w).length ≤ 17) := by
    apply Finset.filter_congr
    intro w hw
    have e := D.length w hw
    omega
  rw [S,T,h]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

theorem R_mass : D.R = mass 27 D.found := D.split 27

theorem R_nonneg : 0 ≤ D.R := D.R_mass.symm ▸ mass_nonneg 27 D.found

theorem R_le : D.R ≤ density 27 x := by
  rw [R_mass]
  exact mass_le _ _ _ D.correct

def Q : ℝ := 1000 * D.S 26 + 1350 * D.T 26 +
    40 * D.small.card + 30 * D.eighteen.card + 7 * edgeTotal x

def accepts : Prop := (∃ w ∈ D.found, (render w).length ≤ 16) ∨ 600 ≤ D.Q

end Short

def event26 (S : Search) := {x | (S x).accepts}
def L26 (S : Search) := lower 26 (event26 S)

theorem L26_exact (S : Search) :
    d 26 - L26 S =
      unifMean (fun x => inSet (event26 S ∆ ideal 26) x * |density 26 x-1|) :=
  lower_exact 26 _

theorem lower26 (S : Search) : L26 S ≤ d 26 := lower_le _ _

/-- Indices 0,...,8 correspond to prefix lengths 1,...,9. -/
abbrev Depth := Fin 9
def prefixLen (k : Depth) := k.val+1

structure Suffix (x : G) (k : Depth) where
  labels : Finset Word
  length : ∀ u ∈ labels, u.length = prefixLen k
  found : Word → Finset Stack
  sound : ∀ u ∈ labels, ∀ w ∈ found u, normal w ∧
    ∃ v : Word, v.length = 18 ∧ render w = u ++ v ∧ product v * (product u * x) = 1

namespace Suffix
variable {x : G} {k : Depth} (D : Suffix x k)

def L (u : Word) := mass 27 (D.found u)
def allFound := D.labels.biUnion D.found

theorem disjoint : (↑D.labels : Set Word).PairwiseDisjoint D.found := by
  intro u hu v hv ne
  apply Finset.disjoint_left.mpr
  intro w h1 h2
  obtain ⟨_,u',_,e1,_⟩ := D.sound _ hu _ h1
  obtain ⟨_,v',_,e2,_⟩ := D.sound _ hv _ h2
  exact ne (List.append_inj_left (e1.symm.trans e2) ((D.length u hu).trans (D.length v hv).symm))

theorem L_sum : ∑ u ∈ D.labels, D.L u = mass 27 D.allFound :=
  (Finset.sum_biUnion D.disjoint).symm

theorem valid {w : Stack} (hw : w ∈ D.allFound) :
    (render w).length = prefixLen k + 18 ∧ target w = x := by
  obtain ⟨u,hu,hf⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨_,v,hlen,he,hs⟩ := D.sound u hu w hf
  refine ⟨by rw [he,List.length_append,D.length _ hu,hlen],?_⟩
  rw [← target_render,← solves_iff,he,append_product,mul_assoc,hs]

theorem L_nonneg (u : Word) : 0 ≤ D.L u := mass_nonneg _ _

end Suffix

abbrev Long (x : G) := ∀ k : Depth, Suffix x k

def extended {x : G} (F : Long x) :=
  Finset.univ.biUnion (fun k => (F k).allFound)

theorem no_repeat {x : G} (F : Long x) :
    (↑(Finset.univ : Finset Depth) : Set Depth).PairwiseDisjoint (fun k => (F k).allFound) := by
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro w hi hj
  have eq := ((F i).valid hi).1.symm.trans ((F j).valid hj).1
  unfold prefixLen at eq
  exact h (Fin.ext (by omega))

theorem extended_valid {x : G} (F : Long x) {w : Stack} (hw : w ∈ extended F) :
    18 < (render w).length ∧ target w = x := by
  obtain ⟨k,_,h⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨e,r⟩ := (F k).valid h
  unfold prefixLen at e
  exact ⟨by omega,r⟩

theorem prefix_budget {x : G} (D : Short x) (F : Long x) :
    D.R + ∑ k, ∑ u ∈ (F k).labels, (F k).L u ≤ density 27 x := by
  have h : Disjoint D.found (extended F) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    exact (not_le_of_gt (extended_valid F he).1) (D.length w hw)
  have e : ∑ k, ∑ u ∈ (F k).labels, (F k).L u = mass 27 (extended F) := by
    simp only [Suffix.L_sum]
    exact (Finset.sum_biUnion (no_repeat F)).symm
  rw [Short.R_mass,e,mass,mass,← Finset.sum_union h]
  apply mass_le
  intro w hw
  exact (Finset.mem_union.mp hw).elim (D.correct w) (fun hv => (extended_valid F hv).2)

end
end Rubik
