import Cube.Columns

/-!
# Legitimate subtractions

A map from a module of labels into the coordinates of a run suffices.
The proof takes its adjoint, then uses the definition of the omitted
subspace. This also covers a function of just a few marked positions.
-/
namespace Rubik
noncomputable section
open RealInnerProductSpace
open scoped InnerProductSpace

variable {s : Set Face}
    {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {U : Family V} {A : Family W}

def IsometricOn (s : Set Face) (U : Family V) :=
  ∀ f ∈ s, ∀ x y, ⟪U f x,U f y⟫ = ⟪x,y⟫

theorem HomOn.reverse {S : W →ₗ[ℝ] V} (h : HomOn s A U S)
    (u : IsometricOn s U) (a : IsometricOn s A)
    (onto : ∀ f ∈ s, Function.Surjective (A f)) :
    HomOn s U A (LinearMap.adjoint S) := by
  intro f hf x
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z,rfl⟩ := onto f hf y
  rw [LinearMap.adjoint_inner_left,h f hf,u f hf,a f hf,LinearMap.adjoint_inner_left]

theorem HomOn.discard {S : W →ₗ[ℝ] V} (h : HomOn s A U S)
    (u : IsometricOn s U) (a : IsometricOn s A)
    (onto : ∀ f ∈ s, Function.Surjective (A f)) (v : W) :
    S v ∈ discarded s U A :=
  Submodule.subset_span ⟨LinearMap.adjoint S,h.reverse u a onto,v,
    fun x => (LinearMap.adjoint_inner_left S v x).symm⟩

namespace Labels

variable {I J : Type} [Fintype I] [Fintype J]

def pull (p : I → J) : Vec J →ₗ[ℝ] Vec I where
  toFun x := vec (fun i => x (p i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (p : Face → Equiv.Perm I) : Family (Vec I) := fun f => pull (p f)

theorem isometric (p : Face → Equiv.Perm I) (s : Set Face) :
    IsometricOn s (act p) := by
  intro f _ x y
  rw [inner_vec,inner_vec]
  exact Equiv.sum_comp (p f) (fun i => x i * y i)

theorem onto (p : Face → Equiv.Perm I) (f : Face) :
    Function.Surjective (act p f) := by
  intro x
  refine ⟨pull (p f).symm x,?_⟩
  apply PiLp.ext
  intro i
  change x ((p f).symm (p f i)) = x i
  rw [Equiv.symm_apply_apply]

/-- Equivariance on the generator tables is enough. The map of labels
may forget any number of coordinates, or place labels in one summand. -/
theorem discard {p : Face → Equiv.Perm I} {q : Face → Equiv.Perm J}
    (k : I → J) (h : ∀ f ∈ s, ∀ i, k (p f i) = q f (k i)) (v : Vec J) :
    pull k v ∈ discarded s (act p) (act q) := by
  have e : HomOn s (act q) (act p) (pull k) := by
    intro f hf x
    apply PiLp.ext
    intro i
    change x (q f (k i)) = x (k (p f i))
    rw [h f hf]
  exact e.discard (isometric p s) (isometric q s) (fun f _ => onto q f) v

end Labels
end
end Rubik
