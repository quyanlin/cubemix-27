import Cube.Characters
import Cube.FourFaces

/-! # The marked edge selects a canonical representative of each Fourier label -/
namespace Rubik.Fourier
noncomputable section
open scoped InnerProductSpace

def size (u : Mask) : ℕ := ∑ i, if u i then 1 else 0
def edge (i : Mark) : Edge := ⟨i.val % 12, Nat.mod_lt _ (by decide)⟩

theorem size_compl (u : Mask) : size (invert u) + size u = 12 := by
  unfold size
  rw [← Finset.sum_add_distrib]
  have h (i : Edge) : (if invert u i then 1 else 0) + (if u i then 1 else 0) = (1:ℕ) := by
    cases he : u i <;> simp [invert,he]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem size_perm (p : Equiv.Perm Edge) (u : Mask) : size (moved p u) = size u :=
  Equiv.sum_comp p.symm (fun i => if u i then (1:ℕ) else 0)

/-- The labels are (0,0), (1,0), (1,1), ..., (5,0), (5,1), (6,1). -/
def code (n : ℕ) (h : Bool) : Fin 12 :=
  ⟨(if n = 0 then 0 else if n < 6 then 2*n-1 + h.toNat
    else if n = 6 then 11 else if n = 12 then 0 else 2*(12-n)-1 + (!h).toNat) % 12,
    Nat.mod_lt _ (by decide)⟩

def label (i : Edge) (u : Mask) := code (size u) (u i)

theorem code_flip : ∀ n : Fin 13, ∀ h : Bool, code (12-n.val) (!h) = code n.val h := by
  decide +kernel

theorem label_compl (i : Edge) (u : Mask) : label i (invert u) = label i u := by
  have h := size_compl u
  unfold label
  rw [show size (invert u) = 12 - size u by omega]
  exact code_flip ⟨size u,by omega⟩ (u i)

theorem label_restrict (i : Edge) (u : Mask) :
    label i (expand (restrict u)) = label i u := by
  rcases same_or_inv u with h|h
  · rw [h]
  · rw [h,label_compl]

theorem label_moved (p : Equiv.Perm Edge) (i : Edge) (u : Mask) :
    label (p i) (moved p u) = label i u := by
  rw [label,label,size_perm]
  simp only [moved,Equiv.symm_apply_apply]

abbrev Block := Fin 12
abbrev Index (k : Block) := {iz : Mark × Bits // label (edge iz.1) (expand iz.2) = k}
abbrev Bundle := Bits → W4Space

/-- The data needed to read a local coset label as a global sticker and edge.
The checks are only on rows, basis elements and face permutations. -/
structure Chart (T : Table Set.univ Mfaces Bits) (A : Family W4Space) where
  localAt : Bits → Equiv.Perm Mark
  pull : Face → Equiv.Perm Bits
  edgePerm : Face → Equiv.Perm Edge
  markPerm : Face → Equiv.Perm Mark
  sign : Face → Edge → ℝ
  next : ∀ f e, T.next f e = pull f e
  consistent : ∀ f i, edge (markPerm f i) = edgePerm f (edge i)
  flip : ∀ f e i, parity ((pull f).symm e) i = sign f i * parity e (edgePerm f i)
  table : ∀ f e i j, word A (T.tail f e) (delta j) (localAt e i) =
    delta j (localAt (pull f e) (markPerm f i))

namespace Chart
variable {T : Table Set.univ Mfaces Bits} {A : Family W4Space} (C : Chart T A)

def key (f : Face) {k : Block} (i : Index k) : Index k :=
  ⟨(C.markPerm f i.val.1,restrict (moved (C.edgePerm f) (expand i.val.2))),by
    simp only [label_restrict,C.consistent,label_moved]
    exact i.property⟩

def actions (k : Block) : Family (Vec (Index k)) := fun f =>
  { toFun := fun x => vec fun i =>
      char (expand i.val.2) (C.sign f) * x (C.key f i)
    map_add' := by
      intro x y
      ext i
      simp only [vec_apply,PiLp.add_apply,mul_add]
    map_smul' := by
      intro r x
      ext i
      simp only [vec_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

def transform (k : Block) : Bundle →ₗ[ℝ] Vec (Index k) where
  toFun x := vec fun i => ∑ e, chi i.val.2 e * (x e) (C.localAt e i.val.1)
  map_add' := by
    intro x y
    ext i
    simp only [vec_apply,Pi.add_apply,PiLp.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    ext i
    simp only [vec_apply,Pi.smul_apply,PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

theorem transform_eval (k : Block) (x : Bundle) (i : Index k) :
    C.transform k x i = ∑ e, chi i.val.2 e * (x e) (C.localAt e i.val.1) := rfl

theorem table_apply (f : Face) (e : Bits) (i : Mark) (y : W4Space) :
    word A (T.tail f e) y (C.localAt e i) = y (C.localAt (C.pull f e) (C.markPerm f i)) := by
  let b := canon Mark
  have k := C.table f e i
  rw [← b.sum_repr' y,map_sum]
  have coordSum (x : Mark → W4Space) (j : Mark) : (∑ i, x i) j = ∑ i, x i j := by
    exact congrArg (fun y : Mark → ℝ => y j) (map_sum (coord Mark) x Finset.univ) |>.trans
      (Finset.sum_apply _ _ _)
  rw [coordSum,coordSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,PiLp.smul_apply,PiLp.smul_apply]
  exact congrArg (fun a : ℝ => ⟪b j,y⟫_ℝ • a) (by rw [show b j = delta j from canon_eq _,k])

theorem transform_hom (k : Block) :
    HomOn Set.univ (T.induce A) (C.actions k) (C.transform k) := by
  intro f _ x
  apply PiLp.ext
  intro i
  change ∑ e, chi i.val.2 e * word A (T.tail f e) (x (T.next f e)) (C.localAt e i.val.1) =
    char (expand i.val.2) (C.sign f) * (C.transform k x (C.key f i))
  rw [transform_eval,Finset.mul_sum,← Equiv.sum_comp (C.pull f).symm
    (fun e => chi i.val.2 e * word A (T.tail f e) (x (T.next f e)) (C.localAt e i.val.1))]
  apply Finset.sum_congr rfl
  intro e _
  rw [C.next,C.table_apply,Equiv.apply_symm_apply,
    chi_move _ _ _ _ _ (C.flip f e),mul_assoc]
  rfl

theorem injective (x : Bundle) (hx : ∀ k, C.transform k x = 0) : x = 0 := by
  have aux (i : Mark) (z : Bits) : ∑ e, chi z e * (x e) (C.localAt e i) = 0 := by
    let k := label (edge i) (expand z)
    let j : Index k := ⟨(i,z),rfl⟩
    exact congrArg (fun v : Vec (Index k) => v j) (hx k)
  funext e
  apply PiLp.ext
  intro j
  have h := Fourier.inject (x:=fun u => x u (C.localAt u ((C.localAt e).symm j)))
    (aux ((C.localAt e).symm j)) e
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem exclusion (runs : ∀ k, SixColumns (C.actions k)) : NoGap (T.induce A) := by
  intro x _ l hl he
  apply C.injective
  intro k
  exact (runs k).missing _ Submodule.mem_top l hl ((C.transform_hom k).step.eig he)

end Chart
end
end Rubik.Fourier
