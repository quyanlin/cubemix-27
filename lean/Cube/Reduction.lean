import Cube.Moves

/-!
# Reduction of move words by commuting opposite faces

The head of the stack is the most recent block. Its coordinates are the
axis and two exponents modulo four. Rendering restores chronological order.
-/
namespace Rubik.Reduction
noncomputable section

abbrev Axis := Fin 3
abbrev Block := Axis × Fin 4 × Fin 4
abbrev Stack := List Block

def first (a : Axis) : Face := ⟨2*a.val,by omega⟩
def second (a : Axis) : Face := opp (first a)
def which (f : Face) : Axis := ⟨f.val/2, by omega⟩

def atom (m : Move) : Block :=
  if m.1 = first (which m.1) then (which m.1,m.2.succ,0)
  else (which m.1,0,m.2.succ)

def merge (a b : Block) : Block := (a.1,a.2.1+b.2.1,a.2.2+b.2.2)

def empty (a : Block) : Bool := a.2.1 == 0 && a.2.2 == 0
def double (a : Block) : Bool := a.2.1 != 0 && a.2.2 != 0

def fresh (i : Axis) : Stack → Prop
  | [] => True
  | b::_ => i ≠ b.1

def normal : Stack → Prop
  | [] => True
  | b::w => empty b = false ∧ fresh b.1 w ∧ normal w

def insert (b : Block) (w : Stack) := if empty b then w else b :: w

def advance : Stack → Move → Stack
  | [],m => [atom m]
  | a::w,m => if (atom m).1 = a.1 then insert (merge (atom m) a) w else atom m::a::w

def reduce (u : Word) : Stack := u.foldl advance []

def factor (b : Block) : G := q (second b.1) ^ b.2.2.val * q (first b.1) ^ b.2.1.val

def value : Stack → G
  | [] => 1
  | b::w => factor b * value w

def target (w : Stack) := (value w)⁻¹

def emit (f : Face) (x : Fin 4) : Word :=
  if h : x.val = 0 then [] else [(f,⟨x.val-1,by omega⟩)]

def spell (b : Block) := emit (first b.1) b.2.1 ++ emit (second b.1) b.2.2

def render : Stack → Word
  | [] => []
  | b::w => render w ++ spell b

theorem atom_facts : ∀ m : Move, empty (atom m) = false ∧
    (atom m).1 = which m.1 ∧ (atom (undo m)).1 = (atom m).1 ∧
    empty (merge (atom (undo m)) (atom m)) = true := by decide +kernel

theorem axes : ∀ f : Face, f = first (which f) ∨ f = second (which f) := by decide +kernel

theorem atom_factor (m : Move) : factor (atom m) = move m := by
  unfold atom
  split
  · next h =>
    simp only [factor,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,move]
    exact congrArg (fun f => q f ^ (m.2.val + 1)) h.symm
  · next h =>
    simp only [factor,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,move]
    exact congrArg (fun f => q f ^ (m.2.val + 1)) ((axes _).resolve_left h).symm

theorem add_mod (f : Face) (a b : Fin 4) :
    q f ^ (a+b).val = q f ^ a.val * q f ^ b.val := by
  rw [Fin.val_add,← pow_add]
  let n := a.val + b.val
  calc
    q f ^ (n%4) = q f ^ (n%4) * (q f ^ 4) ^ (n/4) := by
      rw [q_pow_four,one_pow,mul_one]
    _ = q f ^ n := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem factor_merge (a b : Block) (h : a.1 = b.1) :
    factor (merge a b) = factor a * factor b := by
  have hc : Commute (q (first b.1)) (q (second b.1)) := q_opposite _
  simp only [factor,merge,h,add_mod]
  rw [mul_assoc,← mul_assoc (q (second b.1) ^ b.2.2.val),
    ← (hc.pow_pow a.2.1.val b.2.2.val).eq]
  simp only [mul_assoc]

theorem factor_empty (a : Block) (h : empty a = true) : factor a = 1 := by
  simp only [empty,Bool.and_eq_true,beq_iff_eq] at h
  simp [factor,h.1,h.2]

theorem insert_value (a : Block) (v : Stack) : value (insert a v) = factor a * value v := by
  unfold insert
  split
  · next h => rw [factor_empty _ h,one_mul]
  · rfl

theorem advance_value (v : Stack) (m : Move) :
    value (advance v m) = move m * value v := by
  cases v with
  | nil => simp only [advance,value,atom_factor]
  | cons a v =>
    rw [advance]
    split
    · next h => rw [insert_value,factor_merge _ _ h,atom_factor,value,mul_assoc]
    · rw [value,atom_factor]

theorem reduce_value (u : Word) (w : Stack) :
    value (u.foldl advance w) = product u * value w := by
  induction u generalizing w with
  | nil => simp [product]
  | cons m u ih => rw [List.foldl_cons,ih,advance_value,product,mul_assoc]

theorem target_reduce (u : Word) : target (reduce u) = solvedBy u := by
  rw [target,reduce,reduce_value,value,mul_one]; rfl

theorem emit_product (f : Face) (a : Fin 4) : product (emit f a) = q f ^ a.val := by
  unfold emit
  split
  · next h => rw [product,h,pow_zero]
  · next h =>
    simp only [product,one_mul,move]
    rw [show a.val-1+1 = a.val by omega]

theorem render_product (w : Stack) : product (render w) = value w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [render,append_product,ih,spell,append_product,emit_product,emit_product]; rfl

theorem target_render (w : Stack) : solvedBy (render w) = target w := by
  rw [solvedBy,render_product]; rfl

theorem norm_advance {w : Stack} (h : normal w) (m : Move) : normal (advance w m) := by
  cases w with
  | nil => exact ⟨(atom_facts m).1,trivial,trivial⟩
  | cons a w =>
    rw [advance]
    split
    · next he =>
      rw [normal] at h
      unfold insert
      split
      · exact h.2.2
      · next hn =>
        refine ⟨Bool.eq_false_iff.mpr hn,?_,h.2.2⟩
        simp only [merge,he]
        exact h.2.1
    · next he => exact ⟨(atom_facts m).1,he,h⟩

theorem norm_fold (u : Word) (w : Stack) (h : normal w) : normal (u.foldl advance w) := by
  induction u generalizing w with
  | nil => exact h
  | cons m u ih => rw [List.foldl_cons]; exact ih _ (norm_advance h _)

theorem norm_reduce (u : Word) : normal (reduce u) := norm_fold _ _ trivial

theorem advance_fresh {w : Stack} {m : Move} (h : fresh (atom m).1 w) :
    advance w m = atom m :: w := by
  cases w with
  | nil => rfl
  | cons a w => rw [advance,if_neg h]

set_option maxHeartbeats 2000000 in
theorem cancel_table : ∀ a : Block, ∀ m : Move, (atom m).1 = a.1 →
    (if empty (merge (atom m) a) then atom (undo m)
     else merge (atom (undo m)) (merge (atom m) a)) = a := by
  decide +kernel

theorem undo_advance {w : Stack} (h : normal w) (m : Move) :
    advance (advance w m) (undo m) = w := by
  have inv := (atom_facts m).2.2
  have push (v : Stack) : advance (atom m :: v) (undo m) = v := by
    rw [advance,if_pos inv.1,insert,if_pos inv.2]
  cases w with
  | nil => exact push []
  | cons a w =>
    rw [normal] at h
    rw [advance]
    split
    · next he =>
      have ht := cancel_table a m he
      rw [insert]
      split
      · next hk =>
        rw [if_pos hk] at ht
        rw [advance_fresh (by rw [ht]; exact h.2.1 : fresh (atom (undo m)).1 w),ht]
      · next hk =>
        rw [if_neg hk] at ht
        rw [advance,if_pos (show (atom (undo m)).1 = (merge (atom m) a).1 from inv.1),
          ht,insert,h.1]
        rfl
    · exact push _

end
end Rubik.Reduction
