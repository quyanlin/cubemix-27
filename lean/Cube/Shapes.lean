import Cube.Weights

/-! # Canonical words and the number of words with a given shape -/
namespace Rubik.Reduction
noncomputable section

def checkSpell (b : Block) : Bool :=
  match spell b with
  | [m] => atom m == b
  | [m,n] => (atom m).1 == b.1 && (atom n).1 == (atom m).1 && merge (atom n) (atom m) == b
  | _ => false

theorem spell_checked : ∀ b, empty b = false → checkSpell b = true := by decide +kernel

theorem append_block (b : Block) (w : Stack) (h : empty b = false) (k : fresh b.1 w) :
    (spell b).foldl advance w = b :: w := by
  have hv := spell_checked b h
  unfold checkSpell at hv
  split at hv
  · next m e =>
    rw [beq_iff_eq] at hv
    rw [e,List.foldl_cons,List.foldl_nil,advance_fresh (by rwa [hv]),hv]
  · next m n e =>
    simp only [Bool.and_eq_true,beq_iff_eq] at hv
    have q : fresh (atom m).1 w := by rw [hv.1.1]; exact k
    rw [e,List.foldl_cons,List.foldl_cons,List.foldl_nil,advance_fresh q,
      advance,if_pos hv.1.2,hv.2,insert,h]
    rfl
  · contradiction

theorem round_trip {w : Stack} (h : normal w) : reduce (render w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [normal] at h
    rw [render,reduce,List.foldl_append]
    change (spell a).foldl advance (reduce (render w)) = _
    rw [ih h.2.2,append_block a w h.1 h.2.1]

theorem unique_spelling {v w : Stack} (hv : normal v) (hw : normal w) (he : render v = render w) :
    v = w := by rw [← round_trip hv,← round_trip hw,he]

def avoid (v : Stack) := v.head?.map Prod.fst

theorem fresh_iff (i : Axis) (v : Stack) : fresh i v ↔ some i ≠ avoid v := by
  cases v with
  | nil => exact iff_of_true trivial (by simp [avoid])
  | cons b w =>
    change i ≠ b.1 ↔ some i ≠ some b.1
    simp

def choices (d : Bool) (i : Option Axis) :=
  Finset.univ.filter fun b : Block => empty b = false ∧ double b = d ∧ some b.1 ≠ i

def options (d : Bool) : ℕ := if d then 9 else 6

theorem choice_card : ∀ d : Bool, ∀ i : Option Axis,
    (choices d i).card = (if i = none then 3 else 2) * options d := by decide +kernel

def extend (d : Bool) (v : Stack) := (choices d (avoid v)).image (fun b => b::v)

theorem extend_iff (d : Bool) (v w : Stack) : w ∈ extend d v ↔
    ∃ b, (empty b = false ∧ double b = d ∧ fresh b.1 v) ∧ b::v = w := by
  simp [extend,choices,fresh_iff]

def words : Shape → Finset Stack
  | [] => {[]}
  | d::s => (words s).biUnion (extend d)

theorem words_iff (s : Shape) (v : Stack) :
    v ∈ words s ↔ normal v ∧ shape v = s := by
  induction s generalizing v with
  | nil => cases v <;> simp [words,shape,normal]
  | cons d s ih =>
    rw [words,Finset.mem_biUnion]
    cases v with
    | nil => simp [extend_iff,shape]
    | cons a w =>
      simp only [extend_iff,List.cons.injEq,ih, normal,shape,List.map_cons]
      constructor
      · rintro ⟨u,⟨hu,hv⟩,b,⟨eb,db,fb⟩,rfl,rfl⟩
        exact ⟨⟨eb,fb,hu⟩,db,hv⟩
      · rintro ⟨⟨ea,fa,hw⟩,da,hs⟩
        exact ⟨w,⟨hw,hs⟩,a,⟨ea,da,fa⟩,rfl,rfl⟩

theorem words_card_step (d : Bool) (s : Shape) :
    (words (d::s)).card = (words s).card * ((if s = [] then 3 else 2) * options d) := by
  have hd : (↑(words s) : Set Stack).PairwiseDisjoint (extend d) := by
    intro v _ w _ ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := (extend_iff d v x).mp hx
    obtain ⟨b,_,he⟩ := (extend_iff d w (a::v)).mp hy
    exact ne (List.cons.inj he).2.symm
  rw [words,Finset.card_biUnion hd]
  have he (v : Stack) (hv : v ∈ words s) :
      (extend d v).card = (if s = [] then 3 else 2) * options d := by
    rw [extend,Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1),
      choice_card,← ((words_iff _ _).mp hv).2]
    cases v <;> simp [avoid,shape]
  rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul]

theorem words_card (s : Shape) (h : s ≠ []) :
    (words s).card = 3 * 2^(s.length-1) * 6^(s.count false) * 9^(s.count true) := by
  induction s with
  | nil => contradiction
  | cons d s ih =>
    rw [words_card_step]
    by_cases hs : s = []
    · subst s
      cases d <;> simp [options,words]
    · rw [if_neg hs,ih hs,List.length_cons,Nat.add_sub_cancel]
      have hlen : s.length = s.length - 1 + 1 := by
        have hx : 0 < s.length := List.length_pos_of_ne_nil hs
        omega
      conv => rhs; arg 1; arg 1; arg 2; arg 2; rw [hlen]
      cases d <;> simp only [List.count_cons,options,Bool.false_eq_true,↓reduceIte,
        Bool.true_eq_false,beq_iff_eq,
        add_zero,pow_succ] <;> ring

def shapeCount (n : ℕ) (s : Shape) : ℝ :=
  ∑ u : Raw n, if shape (reduce (List.ofFn u)) = s then 1 else 0

theorem shape_mass (n : ℕ) (s : Shape) :
    shapeCount n s = (words s).card * counts n s := by
  have e : shapeCount n s = ∑ w ∈ words s, stackCount n w := by
    rw [shapeCount]
    unfold stackCount
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_ite_eq]
    simp only [words_iff,norm_reduce,true_and]
  rw [e]
  have h (v : Stack) (hv : v ∈ words s) : stackCount n v = counts n s := by
    obtain ⟨hn,he⟩ := (words_iff _ _).mp hv
    rw [per_word n hn,he]
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul]

theorem weight_from_shape (n : ℕ) {w : Stack} (h : normal w) :
    weight n w = N * (shapeCount n (shape w) / 18^n) / (words (shape w)).card := by
  have hc : 0 < ((words (shape w)).card : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨w,(words_iff _ _).mpr ⟨h,rfl⟩⟩)
  rw [weight_eq n h,shape_mass]
  field_simp [hc.ne']
  ring

end
end Rubik.Reduction
