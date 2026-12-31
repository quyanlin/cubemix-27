import Cube.Averages
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Restriction and induction without choosing irreducible decompositions

A vector is outside a test module if every intertwining map into that module
kills the vector. This definition also deals with repeated copies. A coset
table only has to give the multiplication identities used in the lift.
-/
namespace Rubik
noncomputable section

def pairSet (i : Pair) : Set Face := {f | f = i.pos ∨ f = i.neg}
def threeSet (i : Pair) (f : Face) : Set Face := pairSet i ∪ {f}
def fourSet (i j : Pair) : Set Face := pairSet i ∪ pairSet j
def twoSet (f g : Face) : Set Face := {x | x = f ∨ x = g}

variable {V W Y : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y]

def Matches (T : V →ₗ[ℝ] W) (a : Op V) (b : Op W) : Prop :=
  ∀ x, T (a x) = b (T x)

def HomOn (s : Set Face) (U : Family V) (A : Family W) (T : V →ₗ[ℝ] W) : Prop :=
  ∀ f ∈ s, Matches T (U f) (A f)

variable {T : V →ₗ[ℝ] W} {S : W →ₗ[ℝ] Y} {U : Family V}
    {A : Family W} {C : Family Y} {s : Set Face} {i j : Pair} {f g : Face}

namespace Matches
variable {a a' : Op V} {b b' : Op W}

theorem one (T : V →ₗ[ℝ] W) : Matches T 1 1 := fun _ => rfl

theorem add (h : Matches T a b) (h' : Matches T a' b') :
    Matches T (a+a') (b+b') := by
  intro x
  simp only [LinearMap.add_apply, map_add, h x, h' x]

theorem sub (h : Matches T a b) (h' : Matches T a' b') :
    Matches T (a-a') (b-b') := by
  intro x
  simp only [LinearMap.sub_apply, map_sub, h x, h' x]

theorem mul (h : Matches T a b) (h' : Matches T a' b') :
    Matches T (a*a') (b*b') := by
  intro x
  simp only [Module.End.mul_apply, h (a' x), h' x]

theorem smul (h : Matches T a b) (c : ℝ) : Matches T (c • a) (c • b) := by
  intro x
  simp only [LinearMap.smul_apply, map_smul, h x]

theorem mid (h : Matches T a b) (h' : Matches T a' b') :
    Matches T (Rubik.mid a a') (Rubik.mid b b') := (h.add h').smul _

theorem rot (h : Matches T a b) : Matches T (rotAvg a) (rotAvg b) :=
  ((((one T).add h).add (h.mul h)).add (h.mul (h.mul h))).smul _

theorem unlazy (h : Matches T a b) :
    Matches T (Rubik.unlazy a) (Rubik.unlazy b) :=
  ((h.smul _).sub (one T)).smul _

theorem defect (h : Matches T a b) (c : ℝ) :
    Matches T (Rubik.defect c a) (Rubik.defect c b) :=
  (h.smul _).sub (h.mul h)

theorem eig (h : Matches T a b) {x : V} {l : ℝ} (hx : a x = l • x) :
    b (T x) = l • T x := by rw [← h x, hx, map_smul]

end Matches

namespace HomOn

theorem comp (h : HomOn s A C S) (k : HomOn s U A T) :
    HomOn s U C (S.comp T) := by
  intro f hf x
  simp only [LinearMap.comp_apply, k f hf x, h f hf (T x)]

theorem axis (h : HomOn s U A T) (hi : pairSet i ⊆ s) :
    Matches T (Rubik.axis (proj U) i) (Rubik.axis (proj A) i) :=
  (h i.pos (hi (.inl rfl))).rot.mid (h i.neg (hi (.inr rfl))).rot

theorem triple (h : HomOn (threeSet i f) U A T) :
    Matches T (Rubik.triple (proj U) i f) (Rubik.triple (proj A) i f) :=
  (h.axis (fun _ hx => .inl hx)).mid (h f (.inr rfl)).rot

theorem four (h : HomOn (fourSet i j) U A T) :
    Matches T (Rubik.four (proj U) i j) (Rubik.four (proj A) i j) :=
  (h.axis (fun _ hx => .inl hx)).mid (h.axis (fun _ hx => .inr hx))

theorem test4 (h : HomOn (fourSet i j) U A T) :
    Matches T (Rubik.test4 (proj U) i j) (Rubik.test4 (proj A) i j) := by
  have a := h.axis (i:=i) (fun _ hx => .inl hx)
  have b := h.axis (i:=j) (fun _ hx => .inr hx)
  exact (h.four.defect _).sub (((a.sub (a.mul a)).add (b.sub (b.mul b))).smul _)

theorem step (h : HomOn Set.univ U A T) :
    Matches T (Rubik.step U) (Rubik.step A) :=
  ((((h.axis (i:=rl) (Set.subset_univ _)).add (h.axis (i:=ud) (Set.subset_univ _))).add
    (h.axis (i:=fb) (Set.subset_univ _))).smul _).unlazy

end HomOn

def outside (s : Set Face) (U : Family V) (A : Family W) : Submodule ℝ V where
  carrier := {x | ∀ T : V →ₗ[ℝ] W, HomOn s U A T → T x = 0}
  zero_mem' := fun T _ => map_zero T
  add_mem' := by
    intro x y hx hy T h
    rw [map_add, hx T h, hy T h, add_zero]
  smul_mem' := by
    intro c x hx T h
    rw [map_smul, hx T h, smul_zero]

theorem outside_map {x : V} (hx : x ∈ outside s U C) (h : HomOn s U A T) :
    T x ∈ outside s A C := fun S k => hx (S.comp T) (k.comp h)

def Stable (s : Set Face) (U : Family V) (Z : Submodule ℝ V) : Prop :=
  ∀ f ∈ s, ∀ x ∈ Z, U f x ∈ Z

theorem outside_stable (s : Set Face) (U : Family V) (A : Family W) :
    Stable s U (outside s U A) := by
  intro f hf x hx T h
  rw [h f hf x, hx T h, map_zero]

theorem Stable.inf {Z Z' : Submodule ℝ V} (h : Stable s U Z) (k : Stable s U Z') :
    Stable s U (Z ⊓ Z') :=
  fun f hf x hx => ⟨h f hf x hx.1, k f hf x hx.2⟩

/-- The face action obtained from a representation of the cube group. -/
def faces (R : G →* Op V) : Family V := fun f => R (q f)

def word {M : Type} [Monoid M] (a : Face → M) : List Face → M
  | [] => 1
  | f :: l => a f * word a l

theorem word_hom (R : G →* Op V) (h : HomOn s (faces R) A T)
    (l : List Face) (hl : ∀ f ∈ l, f ∈ s) :
    Matches T (R (word q l)) (word A l) := by
  induction l with
  | nil => rw [word,word,map_one]; exact Matches.one _
  | cons f l ih =>
    rw [word,word,map_mul]
    exact (h f (hl f (List.mem_cons_self))).mul
      (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))

/-- Right coset representatives. Redundant rows are harmless. -/
structure Table (big small : Set Face) (I : Type) where
  rep : I → G
  base : I
  unit : rep base = 1
  next : Face → I → I
  tail : Face → I → List Face
  letters : ∀ f ∈ big, ∀ i, ∀ g ∈ tail f i, g ∈ small
  law : ∀ f ∈ big, ∀ i, rep i * q f = word q (tail f i) * rep (next f i)

namespace Table
variable {I : Type} {big small : Set Face} (D : Table big small I)

def induce (A : Family W) : Family (I → W) := fun f =>
  { toFun := fun y i => word A (D.tail f i) (y (D.next f i))
    map_add' := by intro a b; funext i; simp
    map_smul' := by intro a b; funext i; simp }

def lift (R : G →* Op V) (T : V →ₗ[ℝ] W) : V →ₗ[ℝ] (I → W) where
  toFun := fun x i => T (R (D.rep i) x)
  map_add' := by intro x y; funext i; simp
  map_smul' := by intro x y; funext i; simp

theorem lift_base (R : G →* Op V) (T : V →ₗ[ℝ] W) (x : V) :
    D.lift R T x D.base = T x := by
  change T (R (D.rep D.base) x) = T x
  rw [D.unit, map_one, Module.End.one_apply]

theorem lift_hom (R : G →* Op V) (h : HomOn small (faces R) A T) :
    HomOn big (faces R) (D.induce A) (D.lift R T) := by
  intro f hf x
  funext i
  change T ((R (D.rep i) * R (q f)) x) =
    word A (D.tail f i) (T (R (D.rep (D.next f i)) x))
  rw [← map_mul, D.law f hf, map_mul, Module.End.mul_apply]
  exact word_hom R h _ (D.letters f hf i) _

theorem restrict_outside (R : G →* Op V) {x : V}
    (hx : x ∈ outside big (faces R) (D.induce A)) :
    x ∈ outside small (faces R) A := by
  intro T h
  rw [← D.lift_base R T x, hx _ (D.lift_hom R h)]
  rfl

end Table
end
end Rubik
