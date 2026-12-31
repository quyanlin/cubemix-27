import Cube.StickerTables

/-!
# Equivalence with the 48 moving stickers

The redundant copies used for simple face geometry induce exactly the
permutations in the computational model. Equality on moving stickers
implies equality on every slot, even before knowing the group order.
-/
namespace Rubik.Stickers

abbrev Triple := Sticker × Sticker × Sticker

def pack (p : Slot) : Triple :=
  let (a,b,c) := p
  (toSticker p,
   toSticker (b,a,if b = c then a else c),
   toSticker (c,a,if b = c then a else b))

def unpack (z : Triple) : Slot := (first z.1,first z.2.1,first z.2.2)

def carry (r : Sticker → Sticker) (p : Triple) : Triple :=
  (r p.1,r p.2.1,r p.2.2)

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem usable : ∀ i, valid (witness i) = true ∧ (pack (witness i)).1 = i := by
  decide +kernel

theorem recover : ∀ a b c : Face, valid (a,b,c) = true →
    unpack (pack (a,b,c)) = (a,b,c) := by decide +kernel

theorem cycle : ∀ f i, next f (next f (next f (next f i))) = i := by decide +kernel

def action (f : Face) : Equiv.Perm Sticker where
  toFun := next f
  invFun i := next f (next f (next f i))
  left_inv := cycle f
  right_inv := cycle f

theorem step_table : ∀ f a b c : Face, valid (a,b,c) = true →
    valid (turn f (a,b,c)) = true ∧
    pack (turn f (a,b,c)) = carry (next f) (pack (a,b,c)) := by decide +kernel

def Follows (g : G) (r : Equiv.Perm Sticker) :=
  (∀ p, valid p = true → valid (g.val p) = true ∧ pack (g.val p) = carry r (pack p)) ∧
  (∀ p, valid p = false → g.val p = p)

theorem follows_one : Follows 1 1 :=
  ⟨fun _ h => ⟨h,rfl⟩,fun _ _ => rfl⟩

theorem follows_step (f : Face) : Follows (q f) (action f) := by
  constructor
  · intro p
    exact step_table f p.1 p.2.1 p.2.2
  · intro p h
    change turn f p = p
    simp [turn,onFace,h]

variable {g h : G} {r s : Equiv.Perm Sticker}

theorem Follows.mul (a : Follows g r) (b : Follows h s) : Follows (g*h) (r*s) := by
  constructor
  · intro p hp
    obtain ⟨hy,he⟩ := b.1 p hp
    obtain ⟨hz,hf⟩ := a.1 _ hy
    refine ⟨hz,?_⟩
    change pack (g.val (h.val p)) = _
    rw [hf,he]
    rfl
  · intro p hp
    change g.val (h.val p) = p
    rw [b.2 _ hp,a.2 _ hp]

theorem Follows.inv (a : Follows g r) : Follows g⁻¹ r⁻¹ := by
  constructor
  · intro p hp
    have hv : valid (g.val.symm p) = true := by
      cases t : valid (g.val.symm p) with
      | true => rfl
      | false =>
        have e := a.2 _ t
        rw [Equiv.apply_symm_apply] at e
        rw [← e] at t
        simp [hp] at t
    have e := (a.1 _ hv).2
    rw [Equiv.apply_symm_apply] at e
    refine ⟨hv,?_⟩
    change pack (g.val.symm p) = carry r.symm (pack p)
    rw [e]
    simp [carry]
  · intro p hp
    change g.val.symm p = p
    exact g.val.symm_apply_eq.mpr (a.2 p hp).symm

theorem Follows.unique (a : Follows g r) (b : Follows g s) : r = s := by
  apply Equiv.ext
  intro i
  obtain ⟨h,e⟩ := usable i
  have h1 := congrArg Prod.fst (((a.1 _ h).2).symm.trans (b.1 _ h).2)
  change r (pack (witness i)).1 = s (pack (witness i)).1 at h1
  rwa [e] at h1

theorem Follows.faithful (a : Follows g r) (b : Follows h r) : g = h := by
  apply Subtype.ext
  apply Equiv.ext
  intro p
  cases t : valid p with
  | false => exact (a.2 p t).trans (b.2 p t).symm
  | true =>
    have u := a.1 p t
    have v := b.1 p t
    have k (z : Slot) (hz : valid z = true) : unpack (pack z) = z :=
      recover z.1 z.2.1 z.2.2 hz
    exact (k _ u.1).symm.trans ((congrArg unpack (u.2.trans v.2.symm)).trans (k _ v.1))

theorem exists_perm (g : G) : ∃ r, Follows g r := by
  apply generated (fun g => ∃ r, Follows g r) ⟨_,follows_one⟩
    (fun f => ⟨_,follows_step f⟩) _ _ g
  · rintro _ _ ⟨r,a⟩ ⟨s,b⟩
    exact ⟨_,a.mul b⟩
  · rintro _ ⟨r,a⟩
    exact ⟨_,a.inv⟩

noncomputable def actual : G →* Equiv.Perm Sticker where
  toFun g := (exists_perm g).choose
  map_one' := (exists_perm 1).choose_spec.unique follows_one
  map_mul' g h := (exists_perm (g*h)).choose_spec.unique
    ((exists_perm g).choose_spec.mul (exists_perm h).choose_spec)

theorem actual_follows (g : G) : Follows g (actual g) := (exists_perm g).choose_spec

theorem actual_q (f : Face) : actual (q f) = action f :=
  (actual_follows _).unique (follows_step f)

theorem faithful : Function.Injective actual := by
  intro g h eq
  exact (actual_follows g).faithful (eq.symm ▸ actual_follows h)

/-- The image is exactly the group used for the external order check. -/
theorem generated_range :
    actual.range = Subgroup.closure (Set.range action) := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    refine generated (fun g => actual g ∈ Subgroup.closure (Set.range action)) ?_ ?_ ?_ ?_ g
    · change actual 1 ∈ _
      rw [map_one]; exact Subgroup.one_mem _
    · intro f
      rw [actual_q]
      exact Subgroup.subset_closure (Set.mem_range_self f)
    · intro x y hx hy
      rw [map_mul]
      exact Subgroup.mul_mem _ hx hy
    · intro x hx
      rw [map_inv]
      exact Subgroup.inv_mem _ hx
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨f,rfl⟩
    exact ⟨q f,actual_q f⟩

end Rubik.Stickers
