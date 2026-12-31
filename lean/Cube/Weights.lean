import Cube.Reduction

/-!
# Exact transition table and per-word weights

A shape is a list of single/double indicators, most recent first. Reversing
the last move turns the outgoing multiplicities into incoming multiplicities.
-/
namespace Rubik.Reduction
noncomputable section

abbrev Shape := List Bool
def shape (w : Stack) := w.map double

/-- Delete, keep, change, start. -/
def event (a : Block) (m : Move) : Fin 4 :=
  if (atom m).1 ≠ a.1 then 3 else
  if empty (merge (atom m) a) then 0 else
  if double (merge (atom m) a) = double a then 1 else 2

def entries (d : Bool) : Fin 4 → ℕ :=
  if d then ![0,4,2,12] else ![1,2,3,12]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem table : ∀ a : Block, empty a = false → ∀ k : Fin 4,
    (Finset.univ.filter fun m => event a m = k).card = entries (double a) k := by
  decide +kernel

theorem single_atom : ∀ m : Move, double (atom m) = false := by decide +kernel

def nextShape (d : Bool) (s : Shape) (k : Fin 4) : Shape :=
  if k = 0 then s else if k = 1 then d :: s else
  if k = 2 then (!d) :: s else false :: d :: s

theorem event_shape (a : Block) (w : Stack) (m : Move) :
    shape (advance (a::w) m) = nextShape (double a) (shape w) (event a m) := by
  by_cases h : (atom m).1 = a.1
  · by_cases e : empty (merge (atom m) a) = true
    · simp [event,advance,insert,h,e,nextShape]
    by_cases g : double (merge (atom m) a) = double a
    · simp [event,advance,insert,h,e,g,nextShape,shape]
    have n : double (merge (atom m) a) = !(double a) := by
      cases h1 : double (merge (atom m) a) <;> cases h2 : double a <;> simp_all
    simp [event,advance,insert,h,e,g,nextShape,shape,n]
  · simp [advance,h,event,nextShape,shape,single_atom]

def tally (F : Shape → ℝ) : Shape → ℝ
  | [] => 18 * F [false]
  | d::s => ∑ k : Fin 4, (entries d k : ℝ) * F (nextShape d s k)

theorem tally_eq (F : Shape → ℝ) {w : Stack} (h : normal w) :
    ∑ m, F (shape (advance w m)) = tally F (shape w) := by
  cases w with
  | nil =>
    simp only [advance,shape,List.map_nil,List.map_cons,single_atom,tally,
      Finset.sum_const,Finset.card_univ,moves_card,nsmul_eq_mul]
    norm_num
  | cons a v =>
    let A : Fin 4 → ℝ := fun k => F (nextShape (double a) (shape v) k)
    simp only [event_shape]
    change ∑ m, A (event a m) = ∑ k : Fin 4, (entries (double a) k : ℝ) * A k
    calc
      _ = ∑ m, ∑ k, if event a m = k then A k else 0 := by
        simp only [Fintype.sum_ite_eq]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_filter,Finset.sum_const,table a h.1,nsmul_eq_mul]

def counts : ℕ → Shape → ℝ
  | 0 => fun s => if s = [] then 1 else 0
  | n+1 => tally (counts n)

def stackCount (n : ℕ) (w : Stack) : ℝ :=
  ∑ u : Raw n, if reduce (List.ofFn u) = w then 1 else 0

theorem advance_iff {w v : Stack} (h : normal w) (k : normal v) (m : Move) :
    advance w m = v ↔ w = advance v (undo m) := by
  constructor
  · intro e
    rw [← e,undo_advance h]
  · intro e
    rw [e]
    simpa only [undo_involution] using undo_advance k (undo m)

def reverseMove : Equiv.Perm Move := ⟨undo,undo,undo_involution,undo_involution⟩

theorem stack_succ (n : ℕ) {w : Stack} (hw : normal w) :
    stackCount (n+1) w = ∑ m, stackCount n (advance w m) := by
  let e : (Move × Raw n) ≃ Raw (n+1) := Fin.snocEquiv fun _ => Move
  unfold stackCount
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Fintype.sum_equiv reverseMove
  intro m
  apply Finset.sum_congr rfl
  intro u _
  have p : List.ofFn (e (m,u)) = List.ofFn u ++ [m] := by
    rw [List.ofFn_succ',List.concat_eq_append]
    change List.ofFn (fun i => Fin.snoc (α:=fun _ : Fin (n+1) => Move) u m i.castSucc) ++ [Fin.snoc (α:=fun _ : Fin (n+1) => Move) u m (Fin.last n)] = _
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
  have q : reduce (List.ofFn (e (m,u))) = advance (reduce (List.ofFn u)) m := by
    rw [p,reduce,List.foldl_append]; rfl
  rw [q]
  exact if_congr (advance_iff (norm_reduce _) hw m) rfl rfl

theorem per_word (n : ℕ) {w : Stack} (h : normal w) :
    stackCount n w = counts n (shape w) := by
  induction n generalizing w with
  | zero =>
    rw [stackCount,Fintype.sum_unique,List.ofFn_zero,counts]
    cases w <;> simp [reduce,shape]
  | succ n ih =>
    rw [stack_succ n h,counts,← tally_eq _ h]
    exact Finset.sum_congr rfl fun m _ => ih (norm_advance h m)

/-- A word has this weight even if the number of raw preimages is zero. -/
def weight (n : ℕ) (w : Stack) := (N / 18^n) * stackCount n w

theorem weight_eq (n : ℕ) {w : Stack} (hw : normal w) :
    weight n w = (N / 18^n) * counts n (shape w) := by rw [weight,per_word n hw]

theorem weight_nonneg (n : ℕ) (w : Stack) : 0 ≤ weight n w := by
  apply mul_nonneg (div_nonneg N_pos.le (by positivity))
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

end
end Rubik.Reduction
