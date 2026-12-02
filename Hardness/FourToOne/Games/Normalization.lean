import UniqueGames.DKKMS.Weighted.Game
import Games.LabelCover.Basic

/-!
# Turning an "at most `4`-to-`1`" game into a **total, exactly `4`-to-`1`** game

Game 3 of TR26-179 (Fei, Minzer and Wang, "On the Hardness of 4-to-1 Games with Perfect
Completeness", Definition 6.29) has, on each edge, a relation that is a **partial projection
from Bob to Alice with fibres of size at most four**: at most four Bob labels are compatible with
each Alice label, each Bob label has at most one compatible Alice label, and the projection may be
undefined on some Bob labels.  Definition 1.1, by contrast, demands a **total, exactly `4`-to-`1`**
map.  The paper defers the conversion to its full version; this file constructs it, for an
**arbitrary** game with that structure; nothing here depends on the particular game.

## The statement

`Hardness.FourToOne.Normalization.exists_fourToOne_normalization`: let `G` be a game whose two
alphabets `Σ_B`, `Σ_A` are nonempty of size at most `K`, each of whose edge relations is a partial
projection from Bob to Alice with fibres of size at most four.  For every `η ∈ (0,1)` there is a
game `Ĝ` with common alphabets `Σ̂_B = [4M]`, `Σ̂_A = [M]` for `M = K + ⌈1/η⌉`, every constraint a
total exactly-`4`-to-`1` map, played on the *same vertex sets* and *the same question pairs*, with

  `val(G) ≤ val(Ĝ) ≤ val(G) + η`,

and hence perfect completeness preserved exactly (`val(G) = 1 ⟹ val(Ĝ) = 1`).

## The construction

Fix an original edge `e`.  Associate four **slots** `(a,1),(a,2),(a,3),(a,4)` to each enlarged
Alice label `a ∈ [M]` (so `Slot M = Fin M × Fin 4`, of size `4M`).  For each originally accepted
pair `(b,a)` reserve a distinct slot belonging to `a` and send `b` to it; this is possible because
each fibre has at most four elements, and no Bob label needs two reserved slots because the
original relation is a partial *function*.  Write `r_e` for the number of reserved slots and
`q_e = 4M − r_e`; there are exactly `q_e` unreserved Bob labels and `q_e` unfilled slots.  For each
shift `h ∈ [q_e]` the cyclic completion `b_i ↦ s_{i+h}` extends the reservation to a **bijection**
`[4M] ≃ [M] × [4]`; composing with the first projection gives a total map `π_{e,h} : [4M] → [M]`
with **exactly four preimages of every Alice label** (`card_fibre_slotProj`).  The edge `e` is
replaced by the uniformly weighted family of the `q_e` constraints `π_{e,h}`.

## Soundness

Fix an unreserved Bob label `x` and an Alice label `y`.  As `h` ranges over `[q_e]` the label `x`
visits every unfilled slot exactly once (`card_shift_le_four`, which is the composite of a
translation equivalence and the slot enumeration), and at most four unfilled slots belong to `y`,
so `P_h[π_{e,h}(x) = y] ≤ 4/q_e`.  Since `r_e ≤ K` we have `q_e ≥ 4M − K ≥ 4/η`, whence
`P_h[π_{e,h}(x) = y] ≤ 𝟙[(x,y) ∈ R_e] + η` for every pair of enlarged labels
(`edge_shift_bound`).  Averaging over original edges and decoding padding labels to a fixed legal
original label gives `val(Ĝ) ≤ val(G) + η`.  The lower bound and perfect completeness hold because
every originally accepted pair is preserved in **every** completion (`slotProj_eq_of_rel`).

## The completion shift must not leak into the questions

If the shift `h` were part of either prover's question, the provers could answer differently for
different completions of the same original edge, and the averaging argument above would be
invalid; the theorem would become false.

The formal model enforces invisibility structurally, not by a side condition:

* `Ĝ` is a `UniqueGames.DKKMS.WeightedGame L R Ed' (fun _ => Fin (4*M)) (fun _ => Fin M)` over
  **the same vertex types `L` and `R` as `G`**, and its endpoint maps are `left ⟨e,h⟩ = G.left e`,
  `right ⟨e,h⟩ = G.right e` (`normalize_left`, `normalize_right`): the shift changes neither
  question.
* A `UniqueGames.DKKMS.WeightedGame.Assignment` is a pair of functions **on the vertices**,
  `labelA : L → _` and `labelB : R → _`.  It is not indexed by the edge, let alone by the shift.
  So all `q_e` parallel constraints sitting over one original edge necessarily receive one and the
  same pair of labels (`satisfies_normalize_iff` displays this), which is exactly what the
  averaging argument needs.

This is why the intermediate model is a **weighted family of parallel constraints** rather than a
`Games.LabelCover`: `Games.LabelCover.edges : Finset (A × B)` is a *set of endpoint pairs* and
cannot carry `q_e` distinct constraints over one pair, so realizing the family inside a
`LabelCover` would force the shift into a vertex, which is exactly the leak.  The reduction
of §7 of the paper also ends with weighted parallel constraints.  The model is
`UniqueGames.DKKMS.WeightedGame` (edge index with multiplicity, explicit weights, `left`/`right`
endpoint maps); the `4`-to-`1` conclusion is stated as `Games.LabelCover.IsDTo1Constraint 4` of
each edge's constraint set (`isDTo1Constraint_normalize`), as well as in
`UniqueGames.DKKMS.WeightedGame.IsDTo1` form (`isDTo1_normalize`).
-/

namespace Hardness.FourToOne.Normalization

open Finset Function UniqueGames.DKKMS
open scoped BigOperators Classical

noncomputable section

/-! ## Generic counting helpers -/

/-- Filtering along an equivalence does not change cardinality. -/
lemma card_filter_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (E : α ≃ β)
    (P : β → Prop) [DecidablePred P] :
    (univ.filter fun a => P (E a)).card = (univ.filter P).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (E.subtypeEquiv fun _ => Iff.rfl)

/-- Filtering a predicate on a subtype counts at most as much as filtering it on the whole type. -/
lemma card_filter_subtype_le {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun s : {a // p a} => P (s : α)).card ≤ (univ.filter P).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_le_of_injective (fun t => ⟨(t.1 : α), t.2⟩) ?_
  intro a b hab
  have h1 : ((a.1 : α)) = ((b.1 : α)) := by simpa using congrArg Subtype.val hab
  exact Subtype.ext (Subtype.ext h1)

/-- The slots: each enlarged Alice label `a ∈ [M]` owns the four slots `(a, j)`, `j : Fin 4`, so
`Slot M = [M] × [4]` has `4M` elements. -/
abbrev Slot (M : ℕ) : Type := Fin M × Fin 4

/-- Exactly four slots belong to any given enlarged Alice label. -/
lemma card_slots_over {M : ℕ} (y : Fin M) :
    (univ.filter fun s : Slot M => s.1 = y).card = 4 := by
  have h : (univ.filter fun s : Slot M => s.1 = y)
      = (univ : Finset (Fin 4)).image (fun k => (y, k)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hs
      exact ⟨s.2, by rw [← hs]⟩
    · rintro ⟨k, -, rfl⟩
      rfl
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]
  simp

/-- The cardinality of the slot type. -/
lemma card_slot (M : ℕ) : Fintype.card (Slot M) = 4 * M := by
  simp [Slot, Nat.mul_comm]

/-! ### Shifts

`Fin n` is an additive group as soon as `n ≠ 0`, and an element `h : Fin n` witnesses `n ≠ 0`, so
the shift by `h` is definable with no side condition at all. -/

/-- Translation of `Fin n` by `h`.  Total: the existence of `h : Fin n` already gives `n ≠ 0`. -/
def shiftEquiv {n : ℕ} (h : Fin n) : Fin n ≃ Fin n :=
  letI : NeZero n := NeZero.of_pos (Nat.lt_of_le_of_lt (Nat.zero_le h.val) h.isLt)
  Equiv.addRight h

lemma shiftEquiv_apply {n : ℕ} (h i : Fin n) : shiftEquiv h i = i + h := rfl

/-- **As the shift ranges over `Fin n`, a fixed point visits every position exactly once.**  This
is the combinatorial heart of the soundness argument. -/
lemma card_filter_shift {n : ℕ} (i : Fin n) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun h : Fin n => P (shiftEquiv h i)).card = (univ.filter P).card := by
  letI : NeZero n := NeZero.of_pos (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  have hrw : ∀ h : Fin n, shiftEquiv h i = (Equiv.addLeft i) h := fun _ => rfl
  simp only [hrw]
  exact card_filter_comp_equiv (Equiv.addLeft i) P

/-! ## Partial projections with fibres of size at most four -/

/-- **The input structure.**  A relation `rel` between Bob labels and Alice labels which is a
*partial projection from Bob to Alice with fibres of size at most four*: every Bob label has at
most one compatible Alice label, and every Alice label has at most four compatible Bob labels. -/
structure IsPartialProjFour {SB SA : Type*} (rel : SB → SA → Prop) : Prop where
  /-- Each Bob label has at most one compatible Alice label. -/
  unique : ∀ x y y', rel x y → rel x y' → y = y'
  /-- Each Alice label has at most four compatible Bob labels. -/
  fibre : ∀ y, Nat.card {x // rel x y} ≤ 4

/-- The empty relation is a partial projection with fibres of size at most four. -/
lemma isPartialProjFour_bot {SB SA : Type*} : IsPartialProjFour (fun (_ : SB) (_ : SA) => False) :=
  { unique := fun _ _ _ h _ => h.elim
    fibre := fun _ => by simp }

/-! ## The core construction

Throughout this section `rel` is a partial projection with fibres of size at most four between the
enlarged alphabets `Fin (4*M)` (Bob) and `Fin M` (Alice). -/

section Core

variable {M : ℕ} (rel : Fin (4 * M) → Fin M → Prop) (hrel : IsPartialProjFour rel)

/-- An injective indexing of the fibre of `y` by `Fin 4`; it exists because the fibre has at most
four elements.  This is what lets each accepted pair reserve its **own** slot. -/
def fibreIndex (y : Fin M) : {x : Fin (4 * M) // rel x y} ↪ Fin 4 := by
  letI : Fintype {x : Fin (4 * M) // rel x y} := Fintype.ofFinite _
  refine (Function.Embedding.nonempty_of_card_le ?_).some
  have h := hrel.fibre y
  rw [Nat.card_eq_fintype_card] at h
  simpa using h

/-- The slot index, inside `y`'s block of four slots, reserved for the Bob label `x`.  Total, with
an arbitrary value off the fibre of `y`. -/
def fibreSlot (y : Fin M) (x : Fin (4 * M)) : Fin 4 :=
  if h : rel x y then fibreIndex rel hrel y ⟨x, h⟩ else 0

lemma fibreSlot_inj {y : Fin M} {x x' : Fin (4 * M)} (hx : rel x y) (hx' : rel x' y)
    (h : fibreSlot rel hrel y x = fibreSlot rel hrel y x') : x = x' := by
  rw [fibreSlot, dif_pos hx, fibreSlot, dif_pos hx'] at h
  exact congrArg Subtype.val ((fibreIndex rel hrel y).injective h)

/-- **The reservation map**: the slot reserved for the Bob label `x`, if `x` has a partner. -/
def resSlot (x : Fin (4 * M)) : Option (Slot M) :=
  if h : ∃ y, rel x y then some (h.choose, fibreSlot rel hrel h.choose x) else none

lemma resSlot_eq_some_iff {x : Fin (4 * M)} {s : Slot M} :
    resSlot rel hrel x = some s ↔ rel x s.1 ∧ s.2 = fibreSlot rel hrel s.1 x := by
  constructor
  · intro hs
    by_cases h : ∃ y, rel x y
    · rw [resSlot, dif_pos h] at hs
      obtain ⟨y, k⟩ := s
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨h.choose_spec, rfl⟩
    · rw [resSlot, dif_neg h] at hs
      exact absurd hs (by simp)
  · rintro ⟨h1, h2⟩
    have hex : ∃ y, rel x y := ⟨s.1, h1⟩
    have hch : hex.choose = s.1 := hrel.unique x _ _ hex.choose_spec h1
    rw [resSlot, dif_pos hex, hch, ← h2]

lemma rel_of_resSlot {x : Fin (4 * M)} {s : Slot M} (hs : resSlot rel hrel x = some s) :
    rel x s.1 := ((resSlot_eq_some_iff rel hrel).1 hs).1

lemma resSlot_inj {x x' : Fin (4 * M)} {s : Slot M} (h : resSlot rel hrel x = some s)
    (h' : resSlot rel hrel x' = some s) : x = x' := by
  rw [resSlot_eq_some_iff] at h h'
  exact fibreSlot_inj rel hrel h.1 h'.1 (by rw [← h.2, ← h'.2])

/-- A Bob label is **reserved** when it has a partner, hence a reserved slot. -/
abbrev IsReserved (x : Fin (4 * M)) : Prop := (resSlot rel hrel x).isSome = true

/-- A slot is **filled** when it is the reserved slot of some Bob label. -/
abbrev IsFilled (s : Slot M) : Prop := ∃ x, resSlot rel hrel x = some s

lemma isReserved_of_rel {x : Fin (4 * M)} {y : Fin M} (hxy : rel x y) :
    IsReserved rel hrel x := by
  have hex : ∃ y, rel x y := ⟨y, hxy⟩
  rw [IsReserved, resSlot, dif_pos hex]
  rfl

/-- A Bob label is reserved exactly when it has a partner. -/
lemma isReserved_iff (x : Fin (4 * M)) : IsReserved rel hrel x ↔ ∃ y, rel x y := by
  rw [IsReserved, resSlot]
  by_cases h : ∃ y, rel x y
  · rw [dif_pos h]
    simp [h]
  · rw [dif_neg h]
    simp [h]

/-- The reserved Bob labels correspond bijectively to the filled slots. -/
def resEquiv : {x : Fin (4 * M) // IsReserved rel hrel x} ≃ {s : Slot M // IsFilled rel hrel s} :=
  Equiv.ofBijective (fun x => ⟨(resSlot rel hrel x.1).get x.2, ⟨x.1, (Option.some_get x.2).symm⟩⟩)
    (by
      constructor
      · rintro ⟨x, hx⟩ ⟨x', hx'⟩ hxx
        have h1 : resSlot rel hrel x = some ((resSlot rel hrel x).get hx) :=
          (Option.some_get hx).symm
        have h2 : resSlot rel hrel x' = some ((resSlot rel hrel x').get hx') :=
          (Option.some_get hx').symm
        have heq : (resSlot rel hrel x).get hx = (resSlot rel hrel x').get hx' :=
          congrArg Subtype.val hxx
        rw [heq] at h1
        exact Subtype.ext (resSlot_inj rel hrel h1 h2)
      · rintro ⟨s, x, hx⟩
        have hxs : IsReserved rel hrel x := by rw [IsReserved, hx]; rfl
        refine ⟨⟨x, hxs⟩, Subtype.ext ?_⟩
        have : some ((resSlot rel hrel x).get hxs) = some s := by
          rw [Option.some_get, hx]
        exact Option.some_inj.1 this)

/-- The number of completions of the reservation map: `q_e = 4M − r_e`. -/
def shiftCount : ℕ := 4 * M - Fintype.card {x : Fin (4 * M) // IsReserved rel hrel x}

lemma card_unreserved :
    Fintype.card {x : Fin (4 * M) // ¬ IsReserved rel hrel x} = shiftCount rel hrel := by
  rw [Fintype.card_subtype_compl, shiftCount, Fintype.card_fin]

lemma card_unfilled :
    Fintype.card {s : Slot M // ¬ IsFilled rel hrel s} = shiftCount rel hrel := by
  rw [Fintype.card_subtype_compl, card_slot, shiftCount,
    Fintype.card_congr (resEquiv rel hrel)]

/-- An enumeration of the unreserved Bob labels. -/
def unreservedEquiv :
    {x : Fin (4 * M) // ¬ IsReserved rel hrel x} ≃ Fin (shiftCount rel hrel) :=
  Fintype.equivFinOfCardEq (card_unreserved rel hrel)

/-- An enumeration of the unfilled slots. -/
def unfilledEquiv :
    {s : Slot M // ¬ IsFilled rel hrel s} ≃ Fin (shiftCount rel hrel) :=
  Fintype.equivFinOfCardEq (card_unfilled rel hrel)

/-- **The `h`-th completion of the reservation map**, as a bijection `[4M] ≃ [M] × [4]`:
reserved labels go to their reserved slot, and the unreserved ones are matched with the unfilled
slots by the cyclic shift `b_i ↦ s_{i+h}`. -/
def slotEquiv (h : Fin (shiftCount rel hrel)) : Fin (4 * M) ≃ Slot M :=
  (Equiv.sumCompl (IsReserved rel hrel)).symm.trans
    (((resEquiv rel hrel).sumCongr
        (((unreservedEquiv rel hrel).trans (shiftEquiv h)).trans
          (unfilledEquiv rel hrel).symm)).trans
      (Equiv.sumCompl (IsFilled rel hrel)))

lemma slotEquiv_of_reserved {x : Fin (4 * M)} (hx : IsReserved rel hrel x)
    (h : Fin (shiftCount rel hrel)) :
    slotEquiv rel hrel h x = (resSlot rel hrel x).get hx := by
  rw [slotEquiv]
  simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl, resEquiv]
  rfl

lemma slotEquiv_of_unreserved {x : Fin (4 * M)} (hx : ¬ IsReserved rel hrel x)
    (h : Fin (shiftCount rel hrel)) :
    slotEquiv rel hrel h x =
      ((unfilledEquiv rel hrel).symm (shiftEquiv h (unreservedEquiv rel hrel ⟨x, hx⟩)) :
        Slot M) := by
  rw [slotEquiv]
  simp [Equiv.sumCompl_symm_apply_of_neg hx]

/-- **Every completion extends the original relation.**  If `rel x y` then every `π_{e,h}` sends
`x` to `y`; this is what preserves the value from below and gives perfect completeness. -/
lemma slotProj_eq_of_rel {x : Fin (4 * M)} {y : Fin M} (hxy : rel x y)
    (h : Fin (shiftCount rel hrel)) : (slotEquiv rel hrel h x).1 = y := by
  have hx : IsReserved rel hrel x := isReserved_of_rel rel hrel hxy
  rw [slotEquiv_of_reserved rel hrel hx h]
  have hs : resSlot rel hrel x = some ((resSlot rel hrel x).get hx) := (Option.some_get hx).symm
  exact hrel.unique x _ _ (rel_of_resSlot rel hrel hs) hxy

/-- **Every completion only accepts originally accepted pairs on reserved labels.**  For a reserved
`x`, the value `π_{e,h}(x)` is a genuine partner of `x`. -/
lemma rel_slotProj_of_reserved {x : Fin (4 * M)} (hx : IsReserved rel hrel x)
    (h : Fin (shiftCount rel hrel)) : rel x (slotEquiv rel hrel h x).1 := by
  rw [slotEquiv_of_reserved rel hrel hx h]
  exact rel_of_resSlot rel hrel ((Option.some_get hx).symm)

/-- **Exact `4`-to-`1`.**  The map `π_{e,h} = fst ∘ slotEquiv` has exactly four preimages of every
enlarged Alice label, because `slotEquiv` is a bijection onto the slots and every Alice label owns
exactly four slots. -/
lemma card_fibre_slotProj (h : Fin (shiftCount rel hrel)) (y : Fin M) :
    (univ.filter fun x : Fin (4 * M) => (slotEquiv rel hrel h x).1 = y).card = 4 := by
  rw [card_filter_comp_equiv (slotEquiv rel hrel h) (fun s : Slot M => s.1 = y)]
  exact card_slots_over y

/-- **The averaging bound.**  For an *unreserved* Bob label `x`, at most four of the `q_e` shifts
send `x` into `y`'s block of slots: as `h` varies, `x` visits each unfilled slot exactly once. -/
lemma card_shift_le_four {x : Fin (4 * M)} (hx : ¬ IsReserved rel hrel x) (y : Fin M) :
    (univ.filter fun h : Fin (shiftCount rel hrel) => (slotEquiv rel hrel h x).1 = y).card ≤ 4 := by
  have hrw : (univ.filter fun h : Fin (shiftCount rel hrel) => (slotEquiv rel hrel h x).1 = y)
      = univ.filter fun h : Fin (shiftCount rel hrel) =>
          (((unfilledEquiv rel hrel).symm
            (shiftEquiv h (unreservedEquiv rel hrel ⟨x, hx⟩)) : Slot M)).1 = y := by
    refine Finset.filter_congr fun h _ => ?_
    rw [slotEquiv_of_unreserved rel hrel hx h]
  rw [hrw,
    card_filter_shift (unreservedEquiv rel hrel ⟨x, hx⟩)
      (fun j => (((unfilledEquiv rel hrel).symm j : Slot M)).1 = y),
    card_filter_comp_equiv (unfilledEquiv rel hrel).symm
      (fun s : {s : Slot M // ¬ IsFilled rel hrel s} => ((s : Slot M)).1 = y)]
  calc
    (univ.filter fun s : {s : Slot M // ¬ IsFilled rel hrel s} => ((s : Slot M)).1 = y).card
        ≤ (univ.filter fun s : Slot M => s.1 = y).card :=
          card_filter_subtype_le (fun s : Slot M => ¬ IsFilled rel hrel s)
            (fun s : Slot M => s.1 = y)
    _ = 4 := card_slots_over y

end Core

/-! ## The optimal value of a weighted game

`UniqueGames.DKKMS.WeightedGame` carries `value` (the value of one assignment) but no optimum; we
add it here, as the supremum over assignments, as `Games.LabelCover.optValue` does. -/

/-- **`val(G)`**: the supremum of `WeightedGame.value` over all assignments. -/
def optVal {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
    (G : WeightedGame A B Ed LA LB) : ℝ :=
  ⨆ c : G.Assignment, G.value c

/-- A game has an assignment as soon as every alphabet is nonempty. -/
lemma nonempty_assignment {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
    (G : WeightedGame A B Ed LA LB) [∀ a, Nonempty (LA a)] [∀ b, Nonempty (LB b)] :
    Nonempty G.Assignment :=
  ⟨⟨fun a => Classical.arbitrary (LA a), fun b => Classical.arbitrary (LB b)⟩⟩

lemma bddAbove_value {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
    (G : WeightedGame A B Ed LA LB) :
    BddAbove (Set.range fun c : G.Assignment => G.value c) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact G.value_le_one c

lemma value_le_optVal {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
    (G : WeightedGame A B Ed LA LB) (c : G.Assignment) : G.value c ≤ optVal G :=
  le_ciSup (bddAbove_value G) c

lemma optVal_le {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
    (G : WeightedGame A B Ed LA LB) [Nonempty G.Assignment] {b : ℝ}
    (h : ∀ c, G.value c ≤ b) : optVal G ≤ b :=
  ciSup_le h

lemma optVal_le_one {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
    (G : WeightedGame A B Ed LA LB) [Nonempty G.Assignment] : optVal G ≤ 1 :=
  optVal_le G G.value_le_one

/-- `WeightedGame.value` written out as a weighted sum of indicators. -/
lemma value_eq_sum {A B Ed : Type*} {LA : A → Type*} {LB : B → Type*}
    (G : WeightedGame A B Ed LA LB) (c : G.Assignment) :
    G.value c = ∑ e ∈ G.edges, G.weight e * (if G.Satisfies c e then (1 : ℝ) else 0) := rfl

/-! ## The normalized game -/

section Game

universe u

variable {L R SB SA : Type*} {Ed : Type u} [Fintype SB] [Fintype SA] [Nonempty SB] [Nonempty SA]
  (G : WeightedGame L R Ed (fun _ => SB) (fun _ => SA)) {M : ℕ}
  (iB : SB ↪ Fin (4 * M)) (iA : SA ↪ Fin M)

/-- The hypothesis on the input game: every edge relation is a partial projection from the
`L`-prover's alphabet to the `R`-prover's, with fibres of size at most four. -/
abbrev IsAtMostFourToOne : Prop :=
  ∀ e ∈ G.edges, IsPartialProjFour (fun (b : SB) (a : SA) => G.accepts e b a)

/-- The edge relation of `G`, transported along the alphabet embeddings to the enlarged alphabets
`[4M]` (Bob) and `[M]` (Alice), and guarded so that it is empty off `G.edges`.  Enlarged labels
outside the images of the embeddings are the padding symbols, and are related to nothing. -/
def relOf (e : Ed) : Fin (4 * M) → Fin M → Prop := fun x y =>
  x ∈ Set.range iB ∧ y ∈ Set.range iA ∧ e ∈ G.edges ∧
    G.accepts e (Function.invFun iB x) (Function.invFun iA y)

/-- Originally accepted pairs are accepted by the transported relation. -/
lemma relOf_of_accepts {e : Ed} (he : e ∈ G.edges) {b : SB} {a : SA}
    (hab : G.accepts e b a) : relOf G iB iA e (iB b) (iA a) := by
  refine ⟨⟨b, rfl⟩, ⟨a, rfl⟩, he, ?_⟩
  rw [Function.leftInverse_invFun iB.injective b, Function.leftInverse_invFun iA.injective a]
  exact hab

/-- The transported relation only accepts *decodings* of originally accepted pairs. -/
lemma accepts_of_relOf {e : Ed} {x : Fin (4 * M)} {y : Fin M} (h : relOf G iB iA e x y) :
    G.accepts e (Function.invFun iB x) (Function.invFun iA y) := h.2.2.2

/-- The transported relation is again a partial projection with fibres of size at most four. -/
lemma isPartialProjFour_relOf (hproj : IsAtMostFourToOne G) (e : Ed) :
    IsPartialProjFour (relOf G iB iA e) := by
  constructor
  · intro x y y' h h'
    have hy : iA (Function.invFun iA y) = y := Function.invFun_eq h.2.1
    have hy' : iA (Function.invFun iA y') = y' := Function.invFun_eq h'.2.1
    have hu := (hproj e h.2.2.1).unique _ _ _ h.2.2.2 h'.2.2.2
    rw [← hy, ← hy', hu]
  · intro y
    by_cases hy : y ∈ Set.range iA
    · by_cases he : e ∈ G.edges
      · refine le_trans (Nat.card_le_card_of_injective
          (fun t : {x : Fin (4 * M) // relOf G iB iA e x y} =>
            (⟨Function.invFun iB t.1, t.2.2.2.2⟩ :
              {b : SB // G.accepts e b (Function.invFun iA y)})) ?_) ((hproj e he).fibre _)
        intro a b hab
        have h' : Function.invFun iB (a : Fin (4 * M)) = Function.invFun iB (b : Fin (4 * M)) :=
          congrArg Subtype.val hab
        have h2 : iB (Function.invFun iB (a : Fin (4 * M))) = (a : Fin (4 * M)) :=
          Function.invFun_eq a.2.1
        have h3 : iB (Function.invFun iB (b : Fin (4 * M))) = (b : Fin (4 * M)) :=
          Function.invFun_eq b.2.1
        exact Subtype.ext (by rw [← h2, ← h3, h'])
      · haveI : IsEmpty {x : Fin (4 * M) // relOf G iB iA e x y} := ⟨fun t => he t.2.2.2.1⟩
        simp
    · haveI : IsEmpty {x : Fin (4 * M) // relOf G iB iA e x y} := ⟨fun t => hy t.2.2.1⟩
      simp

/-- A reserved enlarged Bob label is the image of an original Bob label. -/
lemma mem_range_of_isReserved (hproj : IsAtMostFourToOne G) (e : Ed) {x : Fin (4 * M)}
    (hx : IsReserved (relOf G iB iA e) (isPartialProjFour_relOf G iB iA hproj e) x) :
    x ∈ Set.range iB := by
  rw [isReserved_iff] at hx
  obtain ⟨y, hy⟩ := hx
  exact hy.1

/-- `q_e = 4M − r_e`: the number of parallel completions attached to the original edge `e`. -/
abbrev qOf (hproj : IsAtMostFourToOne G) (e : Ed) : ℕ :=
  shiftCount (relOf G iB iA e) (isPartialProjFour_relOf G iB iA hproj e)

/-- `π_{e,h}`: the `h`-th completion of the edge `e`, a total map `[4M] → [M]`. -/
abbrev projOf (hproj : IsAtMostFourToOne G) (e : Ed) (h : Fin (qOf G iB iA hproj e))
    (x : Fin (4 * M)) : Fin M :=
  (slotEquiv (relOf G iB iA e) (isPartialProjFour_relOf G iB iA hproj e) h x).1

/-- **The normalized game `Ĝ`.**  Each original edge `e` is replaced by the uniformly weighted
family of its `q_e` completions.  The shift `h` indexes the *edge*, never a question: `left` and
`right` forget it, and an assignment is a pair of functions on the unchanged vertex sets. -/
def normalize (hproj : IsAtMostFourToOne G) (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e) :
    WeightedGame L R (Σ e : Ed, Fin (qOf G iB iA hproj e))
      (fun _ => Fin (4 * M)) (fun _ => Fin M) where
  edges := G.edges.sigma fun _ => Finset.univ
  weight p := G.weight p.1 / (qOf G iB iA hproj p.1 : ℝ)
  left p := G.left p.1
  right p := G.right p.1
  accepts p x y := projOf G iB iA hproj p.1 p.2 x = y
  weight_nonneg := by
    intro p hp
    rw [Finset.mem_sigma] at hp
    exact div_nonneg (G.weight_nonneg _ hp.1) (Nat.cast_nonneg _)
  weight_total := by
    rw [Finset.sum_sigma, ← G.weight_total]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : ((qOf G iB iA hproj e : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (hq e he).ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

variable (hproj : IsAtMostFourToOne G)

@[simp] lemma normalize_edges (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e) :
    (normalize G iB iA hproj hq).edges = G.edges.sigma fun _ => Finset.univ := rfl

@[simp] lemma normalize_weight (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    (p : Σ e : Ed, Fin (qOf G iB iA hproj e)) :
    (normalize G iB iA hproj hq).weight p = G.weight p.1 / (qOf G iB iA hproj p.1 : ℝ) := rfl

/-- `π_{e,h}` is the first coordinate of the `h`-th completion. -/
lemma projOf_apply (e : Ed) (h : Fin (qOf G iB iA hproj e)) (x : Fin (4 * M)) :
    projOf G iB iA hproj e h x
      = (slotEquiv (relOf G iB iA e) (isPartialProjFour_relOf G iB iA hproj e) h x).1 := rfl

/-- On a *reserved* enlarged Bob label the completion does not depend on the shift. -/
lemma projOf_reserved_const {e : Ed} {x : Fin (4 * M)}
    (hx : IsReserved (relOf G iB iA e) (isPartialProjFour_relOf G iB iA hproj e) x)
    (h h' : Fin (qOf G iB iA hproj e)) :
    projOf G iB iA hproj e h x = projOf G iB iA hproj e h' x := by
  rw [projOf_apply, projOf_apply, slotEquiv_of_reserved _ _ hx h,
    slotEquiv_of_reserved _ _ hx h']

/-- On a *reserved* enlarged Bob label the completion produces a genuine partner. -/
lemma relOf_projOf_of_reserved {e : Ed} {x : Fin (4 * M)}
    (hx : IsReserved (relOf G iB iA e) (isPartialProjFour_relOf G iB iA hproj e) x)
    (h : Fin (qOf G iB iA hproj e)) :
    relOf G iB iA e x (projOf G iB iA hproj e h x) := by
  rw [projOf_apply]
  exact rel_slotProj_of_reserved _ _ hx h

/-- **The shift is invisible to the `L`-prover**: the completion index does not change the
question. -/
@[simp] lemma normalize_left (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    (p : Σ e : Ed, Fin (qOf G iB iA hproj e)) :
    (normalize G iB iA hproj hq).left p = G.left p.1 := rfl

/-- **The shift is invisible to the `R`-prover**: the completion index does not change the
question. -/
@[simp] lemma normalize_right (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    (p : Σ e : Ed, Fin (qOf G iB iA hproj e)) :
    (normalize G iB iA hproj hq).right p = G.right p.1 := rfl

lemma normalize_accepts (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    (p : Σ e : Ed, Fin (qOf G iB iA hproj e)) (x : Fin (4 * M)) (y : Fin M) :
    (normalize G iB iA hproj hq).accepts p x y ↔ projOf G iB iA hproj p.1 p.2 x = y := Iff.rfl

lemma mem_edges_normalize (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    {p : Σ e : Ed, Fin (qOf G iB iA hproj e)} (hp : p ∈ (normalize G iB iA hproj hq).edges) :
    p.1 ∈ G.edges := by
  rw [normalize, Finset.mem_sigma] at hp
  exact hp.1

/-- **All `q_e` parallel constraints over one original edge see one and the same pair of labels.**
An assignment is a pair of functions on the vertex sets `L` and `R`; it is not indexed by the edge,
so it cannot depend on the shift.  This is what makes the averaging argument of
`value_normalize_le` valid. -/
lemma satisfies_normalize_iff (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    (c : (normalize G iB iA hproj hq).Assignment)
    (p : Σ e : Ed, Fin (qOf G iB iA hproj e)) :
    (normalize G iB iA hproj hq).Satisfies c p ↔
      projOf G iB iA hproj p.1 p.2 (c.labelA (G.left p.1)) = c.labelB (G.right p.1) := Iff.rfl

/-! ### The output is a total, exactly `4`-to-`1` game -/

/-- **Every constraint of `Ĝ` is a total, exactly `4`-to-`1` map**, as
`Games.LabelCover.IsDTo1Constraint 4`. -/
theorem isDTo1Constraint_normalize (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    (p : Σ e : Ed, Fin (qOf G iB iA hproj e)) :
    Games.LabelCover.IsDTo1Constraint 4
      ((univ : Finset (Fin (4 * M) × Fin M)).filter
        fun z => (normalize G iB iA hproj hq).accepts p z.1 z.2) := by
  refine ⟨projOf G iB iA hproj p.1 p.2, ?_, ?_⟩
  · intro a b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact normalize_accepts G iB iA hproj hq p a b
  · intro b
    exact card_fibre_slotProj _ _ _ _

/-- **`Ĝ` is a `4`-to-`1` game**, in `UniqueGames.DKKMS.WeightedGame.IsDTo1` form. -/
theorem isDTo1_normalize (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e) :
    (normalize G iB iA hproj hq).IsDTo1 4 := by
  intro p _
  refine ⟨projOf G iB iA hproj p.1 p.2, fun σ σ' => Iff.rfl, fun σ' => ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_fibre_slotProj _ _ _ _

/-! ### Encoding and decoding assignments -/

/-- Encode an assignment of `G` into one of `Ĝ` by pushing labels along the embeddings. -/
def encode (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e) (c : G.Assignment) :
    (normalize G iB iA hproj hq).Assignment where
  labelA u := iB (c.labelA u)
  labelB v := iA (c.labelB v)

/-- Decode an assignment of `Ĝ` into one of `G`: keep the original label if the enlarged label is
one, and otherwise replace the padding symbol by a fixed legal original label. -/
def decode (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    (c : (normalize G iB iA hproj hq).Assignment) : G.Assignment where
  labelA u := Function.invFun iB (c.labelA u)
  labelB v := Function.invFun iA (c.labelB v)

/-! ### The value identity for the normalized game -/

/-- `val_Ĝ` resolved as an average, over the original edges, of the fraction of shifts that
accept. -/
lemma value_normalize (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    (c : (normalize G iB iA hproj hq).Assignment) :
    (normalize G iB iA hproj hq).value c
      = ∑ e ∈ G.edges, G.weight e *
          ((qOf G iB iA hproj e : ℝ)⁻¹ *
            (((univ : Finset (Fin (qOf G iB iA hproj e))).filter fun h =>
                projOf G iB iA hproj e h (c.labelA (G.left e)) = c.labelB (G.right e)).card :
              ℝ)) := by
  rw [value_eq_sum, normalize_edges, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hite : ∀ h : Fin (qOf G iB iA hproj e),
      (normalize G iB iA hproj hq).weight ⟨e, h⟩ *
          (if (normalize G iB iA hproj hq).Satisfies c ⟨e, h⟩ then (1 : ℝ) else 0)
        = (G.weight e / (qOf G iB iA hproj e : ℝ)) *
          (if projOf G iB iA hproj e h (c.labelA (G.left e)) = c.labelB (G.right e) then
            (1 : ℝ) else 0) := by
    intro h
    by_cases hs : projOf G iB iA hproj e h (c.labelA (G.left e)) = c.labelB (G.right e)
    · have hsat : (normalize G iB iA hproj hq).Satisfies c ⟨e, h⟩ := hs
      rw [if_pos hs, if_pos hsat]
      rfl
    · have hsat : ¬ (normalize G iB iA hproj hq).Satisfies c ⟨e, h⟩ := hs
      rw [if_neg hs, if_neg hsat]
      rfl
  rw [Finset.sum_congr rfl (fun h _ => hite h), ← Finset.mul_sum, Finset.sum_boole,
    div_eq_mul_inv, mul_assoc]

/-! ### The lower bound -/

/-- **Every original accepting pair survives in every completion**, so the encoded assignment does
at least as well in `Ĝ` as the original did in `G`. -/
lemma value_le_value_encode (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e) (c : G.Assignment) :
    G.value c ≤ (normalize G iB iA hproj hq).value (encode G iB iA hproj hq c) := by
  rw [value_eq_sum, value_normalize]
  refine Finset.sum_le_sum fun e he => ?_
  have hqe : (0 : ℝ) < (qOf G iB iA hproj e : ℝ) := by exact_mod_cast hq e he
  by_cases hs : G.Satisfies c e
  · have hfilter : ((univ : Finset (Fin (qOf G iB iA hproj e))).filter fun h =>
        projOf G iB iA hproj e h ((encode G iB iA hproj hq c).labelA (G.left e))
          = (encode G iB iA hproj hq c).labelB (G.right e)) = univ := by
      refine Finset.filter_true_of_mem fun h _ => ?_
      exact slotProj_eq_of_rel _ _ (relOf_of_accepts G iB iA he hs) h
    rw [hfilter, Finset.card_univ, Fintype.card_fin, if_pos hs,
      inv_mul_cancel₀ (ne_of_gt hqe)]
  · rw [if_neg hs, mul_zero]
    refine mul_nonneg (G.weight_nonneg e he) (mul_nonneg (by positivity) (by positivity))

/-! ### The soundness bound -/

/-- **The per-edge averaging bound.**  For a reserved enlarged Bob label the completion is constant
and only ever produces a genuine partner; for an unreserved one, at most four of the `q_e` shifts
land in the block of a given Alice label. -/
lemma edge_shift_bound (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    {η : ℝ} (hη0 : 0 ≤ η) {e : Ed} (he : e ∈ G.edges)
    (hηe : 4 ≤ η * (qOf G iB iA hproj e : ℝ)) (x : Fin (4 * M)) (y : Fin M) :
    ((qOf G iB iA hproj e : ℝ))⁻¹ *
        (((univ : Finset (Fin (qOf G iB iA hproj e))).filter fun h =>
            projOf G iB iA hproj e h x = y).card : ℝ)
      ≤ (if G.accepts e (Function.invFun iB x) (Function.invFun iA y) then (1 : ℝ) else 0) + η := by
  have hqe : (0 : ℝ) < (qOf G iB iA hproj e : ℝ) := by exact_mod_cast hq e he
  have hite : (0 : ℝ) ≤ (if G.accepts e (Function.invFun iB x) (Function.invFun iA y) then
      (1 : ℝ) else 0) := by positivity
  by_cases hx : IsReserved (relOf G iB iA e) (isPartialProjFour_relOf G iB iA hproj e) x
  · by_cases hy : projOf G iB iA hproj e ⟨0, hq e he⟩ x = y
    · have hrel : relOf G iB iA e x y := by
        have hr := relOf_projOf_of_reserved G iB iA hproj hx ⟨0, hq e he⟩
        rwa [hy] at hr
      have hfilter : ((univ : Finset (Fin (qOf G iB iA hproj e))).filter fun h =>
          projOf G iB iA hproj e h x = y) = univ :=
        Finset.filter_true_of_mem fun h _ => slotProj_eq_of_rel _ _ hrel h
      rw [hfilter, Finset.card_univ, Fintype.card_fin, inv_mul_cancel₀ (ne_of_gt hqe),
        if_pos (accepts_of_relOf G iB iA hrel)]
      linarith
    · have hfilter : ((univ : Finset (Fin (qOf G iB iA hproj e))).filter fun h =>
          projOf G iB iA hproj e h x = y) = ∅ := by
        refine Finset.filter_false_of_mem fun h _ hh => hy ?_
        rw [projOf_reserved_const G iB iA hproj hx ⟨0, hq e he⟩ h]
        exact hh
      rw [hfilter, Finset.card_empty]
      push_cast
      linarith
  · have hcard : (((univ : Finset (Fin (qOf G iB iA hproj e))).filter fun h =>
        projOf G iB iA hproj e h x = y).card : ℝ) ≤ 4 := by
      exact_mod_cast card_shift_le_four (relOf G iB iA e)
        (isPartialProjFour_relOf G iB iA hproj e) hx y
    have hstep : ((qOf G iB iA hproj e : ℝ))⁻¹ *
        (((univ : Finset (Fin (qOf G iB iA hproj e))).filter fun h =>
            projOf G iB iA hproj e h x = y).card : ℝ) ≤ ((qOf G iB iA hproj e : ℝ))⁻¹ * 4 :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    have hfour : ((qOf G iB iA hproj e : ℝ))⁻¹ * 4 ≤ η := by
      rw [inv_mul_eq_div, div_le_iff₀ hqe]
      linarith
    linarith

/-- **Soundness**: any assignment of `Ĝ` decodes to an assignment of `G` losing at most `η`. -/
lemma value_normalize_le (hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e)
    {η : ℝ} (hη0 : 0 ≤ η) (hηe : ∀ e ∈ G.edges, 4 ≤ η * (qOf G iB iA hproj e : ℝ))
    (c : (normalize G iB iA hproj hq).Assignment) :
    (normalize G iB iA hproj hq).value c ≤ G.value (decode G iB iA hproj hq c) + η := by
  rw [value_normalize]
  have hstep : ∑ e ∈ G.edges, G.weight e *
      ((qOf G iB iA hproj e : ℝ)⁻¹ *
        (((univ : Finset (Fin (qOf G iB iA hproj e))).filter fun h =>
            projOf G iB iA hproj e h (c.labelA (G.left e)) = c.labelB (G.right e)).card : ℝ))
      ≤ ∑ e ∈ G.edges, (G.weight e *
          (if G.Satisfies (decode G iB iA hproj hq c) e then (1 : ℝ) else 0)
        + G.weight e * η) := by
    refine Finset.sum_le_sum fun e he => ?_
    have hb := edge_shift_bound G iB iA hproj hq hη0 he (hηe e he)
      (c.labelA (G.left e)) (c.labelB (G.right e))
    have hm := mul_le_mul_of_nonneg_left hb (G.weight_nonneg e he)
    rw [mul_add] at hm
    exact hm
  refine le_trans hstep ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, G.weight_total, one_mul, ← value_eq_sum]

/-! ### The parameter bookkeeping -/

/-- **`r_e ≤ K`**: only enlarged Bob labels in the image of the embedding can be reserved, so at
most `|Σ_B|` of them are. -/
lemma card_reserved_le (hproj : IsAtMostFourToOne G) (e : Ed) :
    Fintype.card {x : Fin (4 * M) //
        IsReserved (relOf G iB iA e) (isPartialProjFour_relOf G iB iA hproj e) x}
      ≤ Fintype.card SB := by
  refine Fintype.card_le_of_injective (fun t => Function.invFun iB (t : Fin (4 * M))) ?_
  intro a b hab
  have h' : Function.invFun iB (a : Fin (4 * M)) = Function.invFun iB (b : Fin (4 * M)) := hab
  have h2 : iB (Function.invFun iB (a : Fin (4 * M))) = (a : Fin (4 * M)) :=
    Function.invFun_eq (mem_range_of_isReserved G iB iA hproj e a.2)
  have h3 : iB (Function.invFun iB (b : Fin (4 * M))) = (b : Fin (4 * M)) :=
    Function.invFun_eq (mem_range_of_isReserved G iB iA hproj e b.2)
  exact Subtype.ext (by rw [← h2, ← h3, h'])

/-- **`q_e ≥ 4M − K`**. -/
lemma le_qOf (hproj : IsAtMostFourToOne G) {K : ℕ} (hB : Fintype.card SB ≤ K) (e : Ed) :
    4 * M - K ≤ qOf G iB iA hproj e :=
  Nat.sub_le_sub_left (le_trans (card_reserved_le G iB iA hproj e) hB) _

end Game

/-! ## Non-vacuity

The hypotheses of `exists_fourToOne_normalization` are satisfiable: a one-edge game over singleton
alphabets has a single edge relation that is (trivially) a partial projection with fibres of size
at most four. -/

/-- A one-edge game over singleton alphabets. -/
def trivialGame : WeightedGame Unit Unit Unit (fun _ => Unit) (fun _ => Unit) where
  edges := {()}
  weight _ := 1
  left _ := ()
  right _ := ()
  accepts _ _ _ := True
  weight_nonneg := by intro e _; norm_num
  weight_total := by simp

/-- **Non-vacuity**: the hypotheses of `exists_fourToOne_normalization` are satisfiable. -/
lemma isAtMostFourToOne_trivialGame : IsAtMostFourToOne trivialGame := by
  intro e _
  refine ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun y => ?_⟩
  have h1 : Nat.card {x : Unit // trivialGame.accepts e x y} ≤ Nat.card Unit :=
    Nat.card_le_card_of_injective (fun t => t.1) (fun a b h => Subtype.ext h)
  have h2 : Nat.card Unit ≤ 4 := by
    rw [Nat.card_eq_fintype_card]
    norm_num
  exact le_trans h1 h2

/-! ## The normalization theorem -/

/-- **The normalization theorem for at-most-`4`-to-`1` games.**

Let `G` be a two-prover game whose alphabets `Σ_B` (the `L`-prover's) and `Σ_A` (the `R`-prover's)
are nonempty of size at most `K`, and each of whose edge relations is a *partial projection from
Bob to Alice with fibres of size at most four* (`IsPartialProjFour`: every Bob label has at most
one compatible Alice label, every Alice label at most four compatible Bob labels; the projection
may be undefined).  Then for every `η ∈ (0,1)` there exist `M`, an edge type `Ed'`, a game `Ĝ` and
a map `π : Ed' → Ed` with

* common alphabets `Σ̂_B = [4M]`, `Σ̂_A = [M]` for `M = K + ⌈1/η⌉`;
* every constraint a total, exactly `4`-to-`1` map, both as
  `Games.LabelCover.IsDTo1Constraint 4` and as `UniqueGames.DKKMS.WeightedGame.IsDTo1 4`;
* the same vertex sets as `G`, and each edge `p` of `Ĝ` lying over the edge `π p` of `G` with the
  same two endpoints, so that the completion shift is invisible to both provers;
* `val(G) ≤ val(Ĝ) ≤ val(G) + η`, and hence perfect completeness preserved exactly. -/
theorem exists_fourToOne_normalization
    {L R SB SA : Type*} {Ed : Type u} [Fintype SB] [Fintype SA] [Nonempty SB] [Nonempty SA]
    (G : WeightedGame L R Ed (fun _ => SB) (fun _ => SA))
    (K : ℕ) (hB : Fintype.card SB ≤ K) (hA : Fintype.card SA ≤ K)
    (hproj : ∀ e ∈ G.edges, IsPartialProjFour (fun (b : SB) (a : SA) => G.accepts e b a))
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (M : ℕ) (Ed' : Type u) (Ĝ : WeightedGame L R Ed' (fun _ => Fin (4 * M)) (fun _ => Fin M))
      (π : Ed' → Ed),
      M = K + ⌈(1 : ℝ) / η⌉₊ ∧
      (∀ p ∈ Ĝ.edges, π p ∈ G.edges ∧ Ĝ.left p = G.left (π p) ∧ Ĝ.right p = G.right (π p)) ∧
      (∀ p, Games.LabelCover.IsDTo1Constraint 4
        ((univ : Finset (Fin (4 * M) × Fin M)).filter fun z => Ĝ.accepts p z.1 z.2)) ∧
      Ĝ.IsDTo1 4 ∧
      optVal G ≤ optVal Ĝ ∧ optVal Ĝ ≤ optVal G + η ∧ (optVal G = 1 → optVal Ĝ = 1) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = K + ⌈(1 : ℝ) / η⌉₊ := ⟨_, rfl⟩
  have hcpos : 0 < ⌈(1 : ℝ) / η⌉₊ := Nat.ceil_pos.2 (div_pos one_pos hη0)
  have hMpos : 0 < M := by omega
  have hcardA : Fintype.card SA ≤ Fintype.card (Fin M) := by
    rw [Fintype.card_fin]; omega
  have hcardB : Fintype.card SB ≤ Fintype.card (Fin (4 * M)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨iA⟩ := Function.Embedding.nonempty_of_card_le hcardA
  obtain ⟨iB⟩ := Function.Embedding.nonempty_of_card_le hcardB
  -- `q_e ≥ 4M − K = 3K + 4⌈1/η⌉ ≥ 4⌈1/η⌉ ≥ 4/η`.
  have hqlb : ∀ e : Ed, 4 * ⌈(1 : ℝ) / η⌉₊ ≤ qOf G iB iA hproj e := by
    intro e
    have h1 := le_qOf G iB iA hproj hB e
    omega
  have hq : ∀ e ∈ G.edges, 0 < qOf G iB iA hproj e := by
    intro e _
    have := hqlb e
    omega
  have hqe : ∀ e ∈ G.edges, 4 ≤ η * (qOf G iB iA hproj e : ℝ) := by
    intro e _
    have h1 : ((4 * ⌈(1 : ℝ) / η⌉₊ : ℕ) : ℝ) ≤ (qOf G iB iA hproj e : ℝ) := by
      exact_mod_cast hqlb e
    have h2 : (1 : ℝ) / η ≤ (⌈(1 : ℝ) / η⌉₊ : ℝ) := Nat.le_ceil _
    push_cast at h1
    have h3 : (4 : ℝ) / η ≤ (qOf G iB iA hproj e : ℝ) := by
      have : (4 : ℝ) / η = 4 * ((1 : ℝ) / η) := by ring
      rw [this]
      linarith
    have h4 : (4 : ℝ) ≤ (qOf G iB iA hproj e : ℝ) * η := (div_le_iff₀ hη0).mp h3
    linarith [mul_comm ((qOf G iB iA hproj e : ℝ)) η]
  haveI : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  haveI : Nonempty (Fin (4 * M)) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty G.Assignment := nonempty_assignment G
  haveI : Nonempty (normalize G iB iA hproj hq).Assignment := nonempty_assignment _
  have hlow : optVal G ≤ optVal (normalize G iB iA hproj hq) :=
    optVal_le G fun cG =>
      le_trans (value_le_value_encode G iB iA hproj hq cG) (value_le_optVal _ _)
  refine ⟨M, (Σ e : Ed, Fin (qOf G iB iA hproj e)), normalize G iB iA hproj hq, fun p => p.1,
    hM, ?_, isDTo1Constraint_normalize G iB iA hproj hq, isDTo1_normalize G iB iA hproj hq,
    hlow, ?_, ?_⟩
  · exact fun p hp => ⟨mem_edges_normalize G iB iA hproj hq hp, rfl, rfl⟩
  · refine optVal_le _ fun cH => ?_
    exact le_trans (value_normalize_le G iB iA hproj hq (le_of_lt hη0) hqe cH)
      (by linarith [value_le_optVal G (decode G iB iA hproj hq cH)])
  · intro h1
    have h6 : optVal (normalize G iB iA hproj hq) ≤ 1 := optVal_le_one _
    linarith

end

end Hardness.FourToOne.Normalization
