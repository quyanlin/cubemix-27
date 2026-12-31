import Cube.Extensions

/-!
# Relabeling faces

A reflection reverses a clockwise turn. We first prove this on the
individual stickers, then on the entire group of reachable states.
-/
namespace Rubik
noncomputable section

structure Mirror where
  π : Face → Face
  invol : ∀ f, π (π f) = f
  axes : ∀ a b, ax (π a) = ax (π b) ↔ ax a = ax b
  spin_inv : ∀ f a, spin (π f) (π (spin f a)) = π a

def flipX : Mirror where
  π := ![1,0,2,3,4,5]
  invol := by decide +kernel
  axes := by decide +kernel
  spin_inv := by decide +kernel

def flipY : Mirror where
  π := ![0,1,3,2,4,5]
  invol := by decide +kernel
  axes := by decide +kernel
  spin_inv := by decide +kernel

def swapXY : Mirror where
  π := ![2,3,0,1,4,5]
  invol := by decide +kernel
  axes := by decide +kernel
  spin_inv := by decide +kernel

def swapXZ : Mirror where
  π := ![4,5,2,3,0,1]
  invol := by decide +kernel
  axes := by decide +kernel
  spin_inv := by decide +kernel

def swapYZ : Mirror where
  π := ![0,1,4,5,2,3]
  invol := by decide +kernel
  axes := by decide +kernel
  spin_inv := by decide +kernel

namespace Mirror

variable (m : Mirror)

def slot (p : Slot) : Slot := (m.π p.1,m.π p.2.1,m.π p.2.2)

theorem slot_inv (p : Slot) : m.slot (m.slot p) = p := by simp [slot,m.invol]

def perm : Equiv.Perm Slot where
  toFun := m.slot
  invFun := m.slot
  left_inv := m.slot_inv
  right_inv := m.slot_inv

theorem eq_iff (a b : Face) : m.π a = m.π b ↔ a = b :=
  (Function.LeftInverse.injective m.invol).eq_iff

theorem on_layer (f : Face) (p : Slot) : onFace (m.π f) (m.slot p) = onFace f p := by
  apply Bool.eq_iff_iff.mpr
  simp [onFace,slot,valid, bne_iff_ne, ne_eq, m.axes,m.eq_iff]

theorem reverse (f : Face) (p : Slot) :
    turn (m.π f) (m.slot (turn f p)) = m.slot p := by
  have he : onFace (m.π f) (m.slot (turn f p)) = onFace f p :=
    (m.on_layer f _).trans (layer f p.1 p.2.1 p.2.2)
  rw [turn,he]
  split
  · next h => simp [turn,h,slot,m.spin_inv]
  · next h => rw [turn,if_neg h]

def conjugate : G →* Equiv.Perm Slot :=
  (MulAut.conj m.perm).toMonoidHom.comp moves.subtype

theorem on_q (f : Face) : m.conjugate (q f) = (quarter (m.π f))⁻¹ := by
  apply (inv_eq_of_mul_eq_one_right _).symm
  apply Equiv.ext
  intro p
  change turn (m.π f) (m.slot (turn f (m.slot p))) = p
  rw [m.reverse,m.slot_inv]

theorem closed (x : G) : m.conjugate x ∈ moves := by
  refine generated (fun y => m.conjugate y ∈ moves) ?_ ?_ ?_ ?_ x
  · change m.conjugate 1 ∈ moves
    rw [map_one]; exact moves.one_mem
  · intro f
    rw [m.on_q]
    exact moves.inv_mem (q (m.π f)).property
  · intro a b ha hb
    rw [map_mul]
    exact moves.mul_mem ha hb
  · intro a ha
    rw [map_inv]
    exact moves.inv_mem ha

def relabel : G →* G := m.conjugate.codRestrict moves m.closed

theorem relabel_q (f : Face) : m.relabel (q f) = (q (m.π f))⁻¹ :=
  Subtype.ext (m.on_q f)

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {s : Set Face} {R : G →* Op V} {A : Family W}

def modify (R : G →* Op V) := R.comp m.relabel

theorem change_face (R : G →* Op V) (f : Face) :
    faces R f = faces (m.modify R) (m.π f) * (faces (m.modify R) (m.π f) *
      faces (m.modify R) (m.π f)) := by
  unfold faces modify
  simp only [MonoidHom.comp_apply,m.relabel_q,m.invol,← map_mul,three_inverse]

theorem change_proj (R : G →* Op V) (f : Face) :
    proj (faces (m.modify R)) f = proj (faces R) (m.π f) := by
  unfold proj faces modify rotAvg
  simp only [MonoidHom.comp_apply,m.relabel_q,← map_mul]
  rw [three_inverse,two_inverse,q_inverse]
  module

theorem stable {Z : Submodule ℝ V} (hs : ∀ f ∈ s, m.π f ∈ s)
    (h : Stable s (faces (m.modify R)) Z) : Stable s (faces R) Z := by
  intro f hf x hx
  have k := h (m.π f) (hs f hf)
  rw [m.change_face R f]
  exact k _ (k _ (k _ hx))

/-- A symmetry of an auxiliary permutation action can be checked on its
generator matrices. -/
structure Transport (m : Mirror) (s : Set Face) (A : Family W) where
  map : W →ₗ[ℝ] W
  back : W →ₗ[ℝ] W
  left : ∀ x, back (map x) = x
  conjugate : ∀ f ∈ s, Matches map (A (m.π f) * (A (m.π f) * A (m.π f))) (A f)

theorem move_outside (hs : ∀ f ∈ s, m.π f ∈ s) (e : Transport m s A)
    {x : V} (hx : x ∈ outside s (faces R) A) :
    x ∈ outside s (faces (m.modify R)) A := by
  intro T ht
  have k : HomOn s (faces R) A (e.map.comp T) := by
    intro f hf v
    have a := ht (m.π f) (hs f hf)
    simp only [LinearMap.comp_apply,m.change_face R f,(a.mul (a.mul a)) v,e.conjugate f hf (T v)]
  have hz : e.map (T x) = 0 := hx _ k
  rw [← e.left (T x),hz,map_zero]

theorem unitary {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : G →* Op V} (h : Unitary R) : Unitary (m.modify R) :=
  fun g => h (m.relabel g)
end Mirror

def Lfaces := threeSet rl 2
def Mfaces := fourSet rl ud

theorem flipX_mem : ∀ f ∈ Lfaces, flipX.π f ∈ Lfaces := by
  simp only [Lfaces,threeSet,pairSet,Set.mem_union,Set.mem_setOf_eq,Set.mem_singleton_iff]
  decide +kernel

theorem flipY_mem : ∀ f ∈ Mfaces, flipY.π f ∈ Mfaces := by
  simp only [Mfaces,fourSet,pairSet,Set.mem_union,Set.mem_setOf_eq]
  decide +kernel

theorem swapXY_mem : ∀ f ∈ Mfaces, swapXY.π f ∈ Mfaces := by
  simp only [Mfaces,fourSet,pairSet,Set.mem_union,Set.mem_setOf_eq]
  decide +kernel

end
end Rubik
