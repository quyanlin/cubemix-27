import Std.Tactic

/-!
# Signed face geometry

Face numbers are R,L,U,D,F,B. The normal has axis i/2 and sign (-1)^(i%2).
An ordered triple encodes the sticker on the first face. Repeat the second
face for an edge. For corners both orders of the other two faces are allowed,
so the action carries a redundant copy of each corner. Invalid triples stay
fixed. No transition probabilities are supplied to this module.
-/
namespace Rubik

abbrev Face := Fin 6
abbrev Slot := Face × Face × Face

def ax (a : Face) : Nat := a.val / 2
def side (a : Face) : Nat := a.val % 2

def opp (a : Face) : Face :=
  ⟨(2 * ax a + (1 - side a)) % 6, Nat.mod_lt _ (by decide)⟩

/-- On a face of normal ±e_i, a clockwise turn sends e_{i+1} to ∓e_{i+2}
and e_{i+2} to ±e_{i+1}, with indices taken cyclically. -/
def spin (f a : Face) : Face :=
  if ax f = ax a then a else
  let minus := if ax a = (ax f + 1) % 3 then 1 else 0
  ⟨(2 * (3 - ax f - ax a) + (side f + side a + minus) % 2) % 6,
    Nat.mod_lt _ (by decide)⟩

def valid (p : Slot) : Bool :=
  ax p.1 != ax p.2.1 &&
    (p.2.1 == p.2.2 || (ax p.1 != ax p.2.2 && ax p.2.1 != ax p.2.2))

def onFace (f : Face) (p : Slot) : Bool :=
  valid p && (f == p.1 || f == p.2.1 || f == p.2.2)

def turn (f : Face) (p : Slot) : Slot :=
  if onFace f p then (spin f p.1, spin f p.2.1, spin f p.2.2) else p

def faceScore (i : Nat) (p : Slot) : Int :=
  if valid p && p.2.1 == p.2.2 then
    if ax p.1 = i then 1 else if ax p.2.1 = i then -1 else 0
  else 0

def home : Slot := (2,4,4)
def edgeScore := faceScore 1

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem opposite_involution : ∀ f : Face, opp (opp f) = f := by decide +kernel

theorem spin_four : ∀ f a : Face, spin f (spin f (spin f (spin f a))) = a := by
  decide +kernel

theorem layer : ∀ f a b c : Face,
    onFace f (turn f (a,b,c)) = onFace f (a,b,c) := by decide +kernel

theorem disjoint : ∀ f a b c : Face,
    onFace f (a,b,c) = true →
    onFace (opp f) (a,b,c) = false ∧ onFace (opp f) (turn f (a,b,c)) = false := by
  decide +kernel

theorem order_four (f : Face) (p : Slot) : turn f (turn f (turn f (turn f p))) = p := by
  have layer' (q : Slot) : onFace f (turn f q) = onFace f q := layer f q.1 q.2.1 q.2.2
  by_cases h : onFace f p = true
  · have h1 : onFace f (turn f p) = true := (layer' p).trans h
    have h2 : onFace f (turn f (turn f p)) = true := (layer' _).trans h1
    have h3 : onFace f (turn f (turn f (turn f p))) = true := (layer' _).trans h2
    conv => lhs; rw [turn, if_pos h3]
    have good (q : Slot) (hq : onFace f q = true) :
        turn f q = (spin f q.1, spin f q.2.1, spin f q.2.2) := if_pos hq
    rw [good _ h2, good _ h1, good _ h]
    simp only [spin_four]
  · have stay : turn f p = p := if_neg h
    rw [stay, stay, stay, stay]

theorem opposite_commute (f : Face) (p : Slot) :
    turn f (turn (opp f) p) = turn (opp f) (turn f p) := by
  have fixed (a : Face) (x : Slot) (h : onFace a x = false) : turn a x = x := by
    simp [turn,h]
  by_cases h : onFace f p = true
  · obtain ⟨u,v⟩ := disjoint f p.1 p.2.1 p.2.2 h
    rw [fixed _ p u, fixed _ (turn f p) v]
  · have e : turn f p = p := if_neg h
    rw [e]
    by_cases k : onFace (opp f) p = true
    · have v := (disjoint (opp f) p.1 p.2.1 p.2.2 k).2
      rw [opposite_involution] at v
      exact fixed f _ v
    · have e' : turn (opp f) p = p := if_neg k
      rw [e',e]

def three (u : Slot → Int) (f : Face) (p : Slot) : Int :=
  u (turn f p) + u (turn f (turn f p)) + u (turn f (turn f (turn f p)))

def eighteen (u : Slot → Int) (p : Slot) : Int :=
  three u 0 p + three u 1 p + three u 2 p + three u 3 p + three u 4 p + three u 5 p

theorem score_sum : ∀ a b c : Face,
    eighteen edgeScore (a,b,c) = 16 * edgeScore (a,b,c) := by decide +kernel

theorem score_bound : ∀ a b c : Face, (edgeScore (a,b,c)).natAbs ≤ 1 := by decide +kernel

theorem nonzero_score : edgeScore home = 1 := by decide +kernel

end Rubik
