import Mathlib

/-!
# Alternation numbers of sign vectors

A *sign vector* is a function `f : ℕ → SignType`; we only ever look at it on an initial segment
`{0, 1, …, m-1}`.  Reading the nonzero entries of `f` in increasing order of position gives a word
in `{+, -}`; this file counts its *blocks* (maximal constant runs) and records the sign of the
first and of the last letter.  The number of blocks is the **alternation number** `alt(f)`: the
length of a longest alternating subsequence of the nonzero entries.

The facts proved here are the combinatorial inputs of the Tucker-lemma proof of the almost-stable
Kneser theorem in `Hardness.DRS.Tucker` and of its cyclic (Schrijver) form in
`Hardness.DRS.CyclicStable`:

* `blocks_add_penalties_le` — if `f` is *contained* in `g` (`f i ≠ 0 → g i = f i`, i.e. the word of
  `f` is a subword of the word of `g`) then `f` has no more blocks than `g`, and strictly fewer
  unless the word of `f` starts inside the *first* block of `g` and ends inside the *last* one.
  The corollary `firstSign_eq_of_blocks_eq` — equal block counts force equal first signs — is what
  makes the low half of the Tucker labelling well behaved.
* `almostStable_blockStarts` — the positions at which a block of a *given* sign starts are pairwise
  non-adjacent, so they form an almost-stable set; and there are `blocks f m` block starts in all
  (`card_blockStarts_add_card_blockStarts`), so one of the two signs starts at least half of them.
* `two_mul_card_blockStarts` — blocks alternate in sign, so each sign starts about half of the
  blocks, with an exact correction for the two ends.

Nothing here is specific to Kneser graphs; it is elementary bookkeeping about words.
-/

namespace Hardness.DRS

open Finset

/-- A set of naturals is **almost stable** (`2`-stable for the *path*, as opposed to the cycle)
when it contains no two consecutive integers. -/
def AlmostStable (S : Finset ℕ) : Prop := ∀ i ∈ S, i + 1 ∉ S

instance : DecidablePred AlmostStable := fun S =>
  inferInstanceAs (Decidable (∀ i ∈ S, i + 1 ∉ S))

theorem almostStable_subset {S T : Finset ℕ} (hT : AlmostStable T) (h : S ⊆ T) :
    AlmostStable S := fun i hi hi' => hT i (h hi) (h hi')

/-! ### Scanning a sign vector -/

/-- The sign of the last nonzero entry of `f` at a position `< m`, or `0` if there is none. -/
def lastSign (f : ℕ → SignType) : ℕ → SignType
  | 0 => 0
  | m + 1 => if f m = 0 then lastSign f m else f m

/-- The sign of the first nonzero entry of `f` at a position `< m`, or `0` if there is none. -/
def firstSign (f : ℕ → SignType) : ℕ → SignType
  | 0 => 0
  | m + 1 => if firstSign f m = 0 then f m else firstSign f m

/-- The number of maximal constant runs ("blocks") in the word obtained by reading the nonzero
entries of `f` at positions `< m`.  This is the alternation number of `f` below `m`. -/
def blocks (f : ℕ → SignType) : ℕ → ℕ
  | 0 => 0
  | m + 1 => blocks f m + (if f m ≠ 0 ∧ f m ≠ lastSign f m then 1 else 0)

/-- `m` **starts a block** of `f`: it carries a nonzero sign different from the previous one. -/
def IsBlockStart (f : ℕ → SignType) (m : ℕ) : Prop := f m ≠ 0 ∧ f m ≠ lastSign f m

instance (f : ℕ → SignType) (m : ℕ) : Decidable (IsBlockStart f m) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {f g : ℕ → SignType}

@[simp] theorem lastSign_zero : lastSign f 0 = 0 := rfl

@[simp] theorem firstSign_zero : firstSign f 0 = 0 := rfl

@[simp] theorem blocks_zero : blocks f 0 = 0 := rfl

theorem lastSign_succ_of_ne {m : ℕ} (h : f m ≠ 0) : lastSign f (m + 1) = f m := by
  show (if f m = 0 then lastSign f m else f m) = f m
  simp [h]

theorem lastSign_succ_of_eq {m : ℕ} (h : f m = 0) : lastSign f (m + 1) = lastSign f m := by
  show (if f m = 0 then lastSign f m else f m) = lastSign f m
  simp [h]

theorem firstSign_succ_of_eq {m : ℕ} (h : firstSign f m = 0) : firstSign f (m + 1) = f m := by
  show (if firstSign f m = 0 then f m else firstSign f m) = f m
  simp [h]

theorem firstSign_succ_of_ne {m : ℕ} (h : firstSign f m ≠ 0) :
    firstSign f (m + 1) = firstSign f m := by
  show (if firstSign f m = 0 then f m else firstSign f m) = firstSign f m
  simp [h]

theorem blocks_succ_of_blockStart {m : ℕ} (h : IsBlockStart f m) :
    blocks f (m + 1) = blocks f m + 1 := by
  show blocks f m + (if f m ≠ 0 ∧ f m ≠ lastSign f m then 1 else 0) = _
  simp [IsBlockStart] at h
  simp [h.1, h.2]

theorem blocks_succ_of_not_blockStart {m : ℕ} (h : ¬ IsBlockStart f m) :
    blocks f (m + 1) = blocks f m := by
  show blocks f m + (if f m ≠ 0 ∧ f m ≠ lastSign f m then 1 else 0) = _
  simp only [IsBlockStart] at h
  simp [h]

theorem blocks_succ_le (m : ℕ) : blocks f (m + 1) ≤ blocks f m + 1 := by
  by_cases h : IsBlockStart f m
  · rw [blocks_succ_of_blockStart h]
  · rw [blocks_succ_of_not_blockStart h]; omega

theorem blocks_le_blocks_succ (m : ℕ) : blocks f m ≤ blocks f (m + 1) := by
  by_cases h : IsBlockStart f m
  · rw [blocks_succ_of_blockStart h]; omega
  · rw [blocks_succ_of_not_blockStart h]

/-! ### Degenerate positions: nothing nonzero seen yet -/

theorem lastSign_eq_zero_iff (m : ℕ) : lastSign f m = 0 ↔ ∀ i < m, f i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : f m = 0
    · rw [lastSign_succ_of_eq h, ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hall i hi
        · exact h
      · intro hall i hi; exact hall i (Nat.lt_succ_of_lt hi)
    · rw [lastSign_succ_of_ne h]
      constructor
      · intro h0; exact absurd h0 h
      · intro hall; exact absurd (hall m (Nat.lt_succ_self m)) h

theorem firstSign_eq_zero_iff (m : ℕ) : firstSign f m = 0 ↔ ∀ i < m, f i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : firstSign f m = 0
    · rw [firstSign_succ_of_eq h]
      rw [ih] at h
      constructor
      · intro h0 i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h i hi
        · exact h0
      · intro hall; exact hall m (Nat.lt_succ_self m)
    · rw [firstSign_succ_of_ne h]
      constructor
      · intro h0; exact absurd h0 h
      · intro hall
        exact absurd (ih.2 fun i hi => hall i (Nat.lt_succ_of_lt hi)) h

theorem blocks_eq_zero_iff (m : ℕ) : blocks f m = 0 ↔ ∀ i < m, f i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : IsBlockStart f m
    · rw [blocks_succ_of_blockStart h]
      constructor
      · intro h0; omega
      · intro hall; exact absurd (hall m (Nat.lt_succ_self m)) h.1
    · rw [blocks_succ_of_not_blockStart h, ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hall i hi
        · by_contra hne
          refine h ⟨hne, ?_⟩
          rw [(lastSign_eq_zero_iff _).2 hall]
          exact hne
      · intro hall i hi; exact hall i (Nat.lt_succ_of_lt hi)

theorem lastSign_eq_zero_iff_firstSign (m : ℕ) : lastSign f m = 0 ↔ firstSign f m = 0 := by
  rw [lastSign_eq_zero_iff, firstSign_eq_zero_iff]

theorem lastSign_eq_zero_iff_blocks (m : ℕ) : lastSign f m = 0 ↔ blocks f m = 0 := by
  rw [lastSign_eq_zero_iff, blocks_eq_zero_iff]

theorem firstSign_eq_zero_iff_blocks (m : ℕ) : firstSign f m = 0 ↔ blocks f m = 0 := by
  rw [firstSign_eq_zero_iff, blocks_eq_zero_iff]

/-- One block: the word is constant, so it starts and ends with the same letter. -/
theorem firstSign_eq_lastSign_of_blocks_le_one (m : ℕ) (h : blocks f m ≤ 1) :
    firstSign f m = lastSign f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hb : IsBlockStart f m
    · have hb0 : blocks f m = 0 := by rw [blocks_succ_of_blockStart hb] at h; omega
      have hfz : firstSign f m = 0 := (firstSign_eq_zero_iff_blocks m).2 hb0
      rw [firstSign_succ_of_eq hfz, lastSign_succ_of_ne hb.1]
    · rw [blocks_succ_of_not_blockStart hb] at h
      by_cases hz : f m = 0
      · rw [lastSign_succ_of_eq hz]
        by_cases hfz : firstSign f m = 0
        · rw [firstSign_succ_of_eq hfz, hz, ← ih h, hfz]
        · rw [firstSign_succ_of_ne hfz]; exact ih h
      · -- `f m = lastSign f m ≠ 0`, the run continues
        have heq : f m = lastSign f m := by
          simp only [IsBlockStart, not_and_or, not_not] at hb
          rcases hb with h' | h'
          · exact absurd h' hz
          · exact h'
        have hlz : lastSign f m ≠ 0 := by rw [← heq]; exact hz
        have hfz : firstSign f m ≠ 0 := fun h0 =>
          hlz ((lastSign_eq_zero_iff_firstSign m).2 h0)
        rw [firstSign_succ_of_ne hfz, lastSign_succ_of_ne hz, ih h, ← heq]

/-- At least two blocks when the word starts and ends with different letters. -/
theorem two_le_blocks_of_firstSign_ne_lastSign (m : ℕ)
    (h : firstSign f m ≠ lastSign f m) : 2 ≤ blocks f m := by
  by_contra hlt
  exact h (firstSign_eq_lastSign_of_blocks_le_one m (by omega))

theorem one_le_blocks_of_lastSign_ne_zero (m : ℕ) (h : lastSign f m ≠ 0) : 1 ≤ blocks f m := by
  rcases Nat.eq_zero_or_pos (blocks f m) with h0 | h0
  · exact absurd ((lastSign_eq_zero_iff_blocks m).2 h0) h
  · exact h0

theorem firstSign_succ_of_zero {m : ℕ} (h : f m = 0) : firstSign f (m + 1) = firstSign f m := by
  by_cases h0 : firstSign f m = 0
  · rw [firstSign_succ_of_eq h0, h, h0]
  · rw [firstSign_succ_of_ne h0]

theorem blocks_succ_of_zero {m : ℕ} (h : f m = 0) : blocks f (m + 1) = blocks f m :=
  blocks_succ_of_not_blockStart fun hc => hc.1 h

theorem blocks_succ_of_ne {m : ℕ} (h : f m ≠ 0) :
    blocks f (m + 1) = blocks f m + (if f m ≠ lastSign f m then 1 else 0) := by
  by_cases hc : f m = lastSign f m
  · rw [blocks_succ_of_not_blockStart (fun hb => hb.2 hc), ite_eq_right (by simpa using hc),
      Nat.add_zero]
  · rw [blocks_succ_of_blockStart ⟨h, hc⟩, ite_eq_left hc]

theorem one_le_blocks_of_firstSign_ne_zero (m : ℕ) (h : firstSign f m ≠ 0) : 1 ≤ blocks f m :=
  Nat.pos_of_ne_zero fun h0 => h ((firstSign_eq_zero_iff_blocks m).2 h0)

/-! ### Negation -/

theorem lastSign_neg (m : ℕ) : lastSign (fun i => -(f i)) m = -(lastSign f m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : f m = 0
    · rw [lastSign_succ_of_eq (f := fun i => -(f i)) (by simp [h]), ih,
        lastSign_succ_of_eq h]
    · rw [lastSign_succ_of_ne (f := fun i => -(f i)) (by simpa using h), lastSign_succ_of_ne h]

theorem firstSign_neg (m : ℕ) : firstSign (fun i => -(f i)) m = -(firstSign f m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : firstSign f m = 0
    · rw [firstSign_succ_of_eq (f := fun i => -(f i)) (by rw [ih, h]; rfl), firstSign_succ_of_eq h]
    · rw [firstSign_succ_of_ne (f := fun i => -(f i)) (by rw [ih]; simpa using h),
        firstSign_succ_of_ne h, ih]

theorem isBlockStart_neg_iff (m : ℕ) :
    IsBlockStart (fun i => -(f i)) m ↔ IsBlockStart f m := by
  simp only [IsBlockStart, lastSign_neg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1, by simpa using h2⟩

theorem blocks_neg (m : ℕ) : blocks (fun i => -(f i)) m = blocks f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : IsBlockStart f m
    · rw [blocks_succ_of_blockStart ((isBlockStart_neg_iff m).2 h), blocks_succ_of_blockStart h, ih]
    · rw [blocks_succ_of_not_blockStart (fun hc => h ((isBlockStart_neg_iff m).1 hc)),
        blocks_succ_of_not_blockStart h, ih]

/-! ### Block starts -/

theorem SignType.eq_zero_or_one_or_neg_one (a : SignType) : a = 0 ∨ a = 1 ∨ a = -1 := by
  revert a; decide

/-- The positions `< m` at which a block of sign `s` starts. -/
def blockStarts (f : ℕ → SignType) (m : ℕ) (s : SignType) : Finset ℕ :=
  (Finset.range m).filter fun i => f i = s ∧ IsBlockStart f i

theorem mem_blockStarts {m i : ℕ} {s : SignType} :
    i ∈ blockStarts f m s ↔ i < m ∧ f i = s ∧ IsBlockStart f i := by
  simp [blockStarts, Finset.mem_filter, Finset.mem_range]

/-- Block starts of a *given* sign are pairwise non-adjacent: if `i` starts a block of sign `s`
then `f i = s ≠ 0`, so the letter preceding position `i + 1` is `s` itself and `i + 1` cannot
start a new block of the same sign. -/
theorem almostStable_blockStarts (m : ℕ) {s : SignType} : AlmostStable (blockStarts f m s) := by
  intro i hi hi'
  rw [mem_blockStarts] at hi hi'
  have hlast : lastSign f (i + 1) = f i := lastSign_succ_of_ne hi.2.2.1
  exact hi'.2.2.2 (by rw [hlast, hi.2.1, hi'.2.1])

theorem blockStarts_subset_range (m : ℕ) (s : SignType) :
    blockStarts f m s ⊆ Finset.range m := Finset.filter_subset _ _

/-- Every block start lies in the sign class it belongs to. -/
theorem blockStarts_subset_class (m : ℕ) (s : SignType) :
    blockStarts f m s ⊆ (Finset.range m).filter fun i => f i = s := by
  intro i hi
  rw [mem_blockStarts] at hi
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi.1, hi.2.1⟩

/-- Each block has exactly one start, and its sign is `+` or `-`. -/
theorem card_blockStarts_add_card_blockStarts (m : ℕ) :
    (blockStarts f m 1).card + (blockStarts f m (-1)).card = blocks f m := by
  induction m with
  | zero => simp [blockStarts]
  | succ m ih =>
    have key : ∀ s : SignType, blockStarts f (m + 1) s
        = if f m = s ∧ IsBlockStart f m then insert m (blockStarts f m s)
          else blockStarts f m s := by
      intro s
      rw [blockStarts, Finset.range_add_one, Finset.filter_insert, blockStarts]
    have hnot : ∀ s : SignType, m ∉ blockStarts f m s := fun s hs =>
      absurd (Finset.mem_range.1 (blockStarts_subset_range m s hs)) (lt_irrefl m)
    by_cases hb : IsBlockStart f m
    · rw [blocks_succ_of_blockStart hb]
      rcases SignType.eq_zero_or_one_or_neg_one (f m) with h | h | h
      · exact absurd h hb.1
      · rw [key 1, key (-1), ite_eq_left ⟨h, hb⟩, ite_eq_right (by simp [h]),
          Finset.card_insert_of_notMem (hnot 1)]
        omega
      · rw [key 1, key (-1), ite_eq_right (by simp [h]), ite_eq_left ⟨h, hb⟩,
          Finset.card_insert_of_notMem (hnot (-1))]
        omega
    · rw [blocks_succ_of_not_blockStart hb, key 1, key (-1),
        ite_eq_right (fun hc => hb hc.2), ite_eq_right (fun hc => hb hc.2)]
      exact ih

/-- If there are at least `2r - 1` blocks then one of the two signs starts at least `r` of them. -/
theorem exists_large_blockStarts {m r : ℕ} (hb : 2 * r - 1 ≤ blocks f m) :
    ∃ s : SignType, s ≠ 0 ∧ r ≤ (blockStarts f m s).card := by
  have hsum := card_blockStarts_add_card_blockStarts (f := f) m
  by_cases h : r ≤ (blockStarts f m 1).card
  · exact ⟨1, by decide, h⟩
  · exact ⟨-1, by decide, by omega⟩

/-! ### Blocks alternate

Consecutive blocks carry opposite signs, so the blocks of a given sign are every other one.  The
counting form of that, `two_mul_card_blockStarts`, is what turns "at least `2k` blocks" into "at
least `k` blocks of *each* sign", which is the step the cyclic (Schrijver) case needs and the
almost-stable case does not. -/

/-- One step of `blockStarts`: position `m` joins the block starts of sign `s` exactly when it
starts a block and carries the sign `s`. -/
theorem blockStarts_succ (m : ℕ) (s : SignType) :
    blockStarts f (m + 1) s
      = if f m = s ∧ IsBlockStart f m then insert m (blockStarts f m s)
        else blockStarts f m s := by
  rw [blockStarts, Finset.range_add_one, Finset.filter_insert, blockStarts]

theorem notMem_blockStarts_self (m : ℕ) (s : SignType) : m ∉ blockStarts f m s := fun hs =>
  absurd (Finset.mem_range.1 (blockStarts_subset_range m s hs)) (lt_irrefl m)

/-- The first nonzero letter, when it sits at position `0`. -/
theorem firstSign_succ_of_apply_zero_ne_zero (h : f 0 ≠ 0) (m : ℕ) :
    firstSign f (m + 1) = f 0 := by
  induction m with
  | zero => rw [firstSign_succ_of_eq firstSign_zero]
  | succ m ih => rw [firstSign_succ_of_ne (by rw [ih]; exact h), ih]

/-- For nonzero signs `a`, `b`, `c`, `b ≠ c` and `a ≠ b` force `a = c`. -/
theorem SignType.eq_of_ne_of_ne {a b c : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hbc : b ≠ c) (hab : a ≠ b) : a = c := by
  rcases SignType.eq_zero_or_one_or_neg_one a with h | h | h <;>
    rcases SignType.eq_zero_or_one_or_neg_one b with h' | h' | h' <;>
      rcases SignType.eq_zero_or_one_or_neg_one c with h'' | h'' | h'' <;>
        subst h <;> subst h' <;> subst h'' <;> simp_all

/-- **Blocks alternate in sign.**  Reading the word of `f` below `m`, consecutive blocks have
opposite signs, so the blocks of sign `s` are every other block: their number is half the total,
corrected by one half-unit for each of the two ends at which the extreme block has sign `s`.

The `if blocks f m = 0` term on the left is the correction for the empty word, where there is no
first and no last block to charge. -/
theorem two_mul_card_blockStarts (m : ℕ) {s : SignType} (hs : s ≠ 0) :
    2 * (blockStarts f m s).card + (if blocks f m = 0 then 0 else 1)
      = blocks f m + (if firstSign f m = s then 1 else 0)
        + (if lastSign f m = s then 1 else 0) := by
  have hs0 : (0 : SignType) ≠ s := fun h => hs h.symm
  induction m with
  | zero => simp [blockStarts, hs0]
  | succ m ih =>
    by_cases hfz : f m = 0
    · -- nothing happens at `m`
      have hne : ¬ (f m = s ∧ IsBlockStart f m) := fun hc => hs (by rw [← hc.1, hfz])
      rw [blockStarts_succ, ite_eq_right hne, blocks_succ_of_zero hfz,
        firstSign_succ_of_zero hfz, lastSign_succ_of_eq hfz]
      exact ih
    by_cases hbs : IsBlockStart f m
    · -- `m` starts a block
      have hlast : lastSign f (m + 1) = f m := lastSign_succ_of_ne hfz
      have hblocks : blocks f (m + 1) = blocks f m + 1 := blocks_succ_of_blockStart hbs
      have hguard : (if blocks f (m + 1) = 0 then 0 else 1) = 1 := by
        rw [hblocks, ite_eq_right (by omega)]
      by_cases hb0 : blocks f m = 0
      · -- ... and it is the first block of the word
        have hfs0 : firstSign f m = 0 := (firstSign_eq_zero_iff_blocks m).2 hb0
        have hls0 : lastSign f m = 0 := (lastSign_eq_zero_iff_blocks m).2 hb0
        have hcard0 : (blockStarts f m s).card = 0 := by
          simp [hb0, hfs0, hls0, hs0] at ih
          rw [ih, Finset.card_empty]
        rw [blockStarts_succ, hguard, hblocks, hb0, hlast, firstSign_succ_of_eq hfs0]
        by_cases hsame : f m = s
        · rw [ite_eq_left ⟨hsame, hbs⟩,
            Finset.card_insert_of_notMem (notMem_blockStarts_self m s), hcard0,
            ite_eq_left hsame]
        · rw [ite_eq_right (fun hc => hsame hc.1), hcard0, ite_eq_right hsame]
      · -- ... and the word already had a block
        have hfs0 : firstSign f m ≠ 0 := fun h => hb0 ((firstSign_eq_zero_iff_blocks m).1 h)
        have hlz : lastSign f m ≠ 0 := fun h => hb0 ((lastSign_eq_zero_iff_blocks m).1 h)
        rw [ite_eq_right hb0] at ih
        rw [blockStarts_succ, hguard, hblocks, hlast, firstSign_succ_of_ne hfs0]
        by_cases hsame : f m = s
        · -- the previous block had the other sign, so it was not counted
          have hls : lastSign f m ≠ s := fun h => hbs.2 (by rw [hsame, ← h])
          rw [ite_eq_right hls] at ih
          rw [ite_eq_left ⟨hsame, hbs⟩,
            Finset.card_insert_of_notMem (notMem_blockStarts_self m s), ite_eq_left hsame]
          omega
        · -- the previous block had sign `s`, and is no longer the last one
          have hls : lastSign f m = s :=
            SignType.eq_of_ne_of_ne hlz hfz hs hsame (fun h => hbs.2 h.symm)
          rw [ite_eq_left hls] at ih
          rw [ite_eq_right (fun hc => hsame hc.1), ite_eq_right hsame]
          omega
    · -- `m` continues the current block
      have hcont : f m = lastSign f m := by
        simp only [IsBlockStart, not_and_or, not_not] at hbs
        exact hbs.resolve_left (fun h => hfz h)
      have hlz : lastSign f m ≠ 0 := by rw [← hcont]; exact hfz
      have hfs0 : firstSign f m ≠ 0 := fun h =>
        hlz ((lastSign_eq_zero_iff_firstSign m).2 h)
      rw [blockStarts_succ, ite_eq_right (fun hc => hbs hc.2),
        blocks_succ_of_not_blockStart hbs, firstSign_succ_of_ne hfs0,
        lastSign_succ_of_ne hfz, hcont]
      exact ih

/-! ### Containment: the word of `f` is a subword of the word of `g` -/

/-- `f` is **contained** in `g`: every nonzero entry of `f` occurs, with the same sign, in `g`.
For sign vectors this is the face order on the octahedron. -/
def Contained (f g : ℕ → SignType) : Prop := ∀ i, f i ≠ 0 → g i = f i

theorem firstSign_ne_zero_of_contained (h : Contained f g) (m : ℕ) (hf : firstSign f m ≠ 0) :
    firstSign g m ≠ 0 := by
  rw [Ne, firstSign_eq_zero_iff] at hf ⊢
  push Not at hf ⊢
  obtain ⟨i, hi, hne⟩ := hf
  exact ⟨i, hi, by rw [h i hne]; exact hne⟩

/-- The penalty charged when the word of `f` does **not** begin inside the first block of `g`. -/
def firstPenalty (f g : ℕ → SignType) (m : ℕ) : ℕ :=
  if firstSign f m ≠ 0 ∧ firstSign f m ≠ firstSign g m then 1 else 0

/-- The penalty charged when the word of `f` does **not** end inside the last block of `g`. -/
def lastPenalty (f g : ℕ → SignType) (m : ℕ) : ℕ :=
  if lastSign f m ≠ 0 ∧ lastSign f m ≠ lastSign g m then 1 else 0

theorem firstPenalty_le_one (m : ℕ) : firstPenalty f g m ≤ 1 := by
  unfold firstPenalty; split_ifs <;> omega

theorem lastPenalty_le_one (m : ℕ) : lastPenalty f g m ≤ 1 := by
  unfold lastPenalty; split_ifs <;> omega

/-- **The subword inequality.**  A subword has no more blocks than the word it sits in, and
strictly fewer for each end at which it fails to sit in the corresponding extreme block of the
ambient word. -/
theorem blocks_add_penalties_le (h : Contained f g) (m : ℕ) :
    blocks f m + firstPenalty f g m + lastPenalty f g m ≤ blocks g m := by
  induction m with
  | zero => simp [firstPenalty, lastPenalty]
  | succ m ih =>
    by_cases hfz : f m = 0
    · -- `f` gains nothing at `m`
      rw [blocks_succ_of_zero hfz]
      have hfs : firstSign f (m + 1) = firstSign f m := firstSign_succ_of_zero hfz
      have hls : lastSign f (m + 1) = lastSign f m := lastSign_succ_of_eq hfz
      by_cases hgz : g m = 0
      · rw [blocks_succ_of_zero hgz]
        unfold firstPenalty lastPenalty at ih ⊢
        rw [hfs, hls, firstSign_succ_of_zero hgz, lastSign_succ_of_eq hgz]
        exact ih
      · -- `g` may start a new block at `m`
        have hbg : blocks g (m + 1) = blocks g m + (if g m ≠ lastSign g m then 1 else 0) :=
          blocks_succ_of_ne hgz
        have hF : firstPenalty f g (m + 1) = firstPenalty f g m := by
          by_cases h0 : firstSign f m = 0
          · unfold firstPenalty; rw [hfs, h0]; simp
          · have h0' : firstSign g m ≠ 0 := firstSign_ne_zero_of_contained h m h0
            unfold firstPenalty
            rw [hfs, firstSign_succ_of_ne h0']
        rw [hF, hbg]
        by_cases hL : lastPenalty f g (m + 1) = 0
        · rw [hL]
          have := lastPenalty_le_one (f := f) (g := g) m
          omega
        · -- the last letter of `f` disagrees with `g m`
          have hL1 : lastPenalty f g (m + 1) = 1 := by
            have := lastPenalty_le_one (f := f) (g := g) (m + 1); omega
          have hcond : lastSign f m ≠ 0 ∧ lastSign f m ≠ g m := by
            unfold lastPenalty at hL1
            rw [hls, lastSign_succ_of_ne hgz] at hL1
            by_contra hc
            rw [ite_eq_right hc] at hL1
            exact absurd hL1 (by omega)
          rw [hL1]
          by_cases hLm : lastPenalty f g m = 0
          · have heq : lastSign f m = lastSign g m := by
              unfold lastPenalty at hLm
              by_contra hne
              rw [ite_eq_left ⟨hcond.1, hne⟩] at hLm
              exact absurd hLm (by omega)
            have : g m ≠ lastSign g m := by rw [← heq]; exact fun hc => hcond.2 hc.symm
            rw [ite_eq_left this]
            omega
          · have := lastPenalty_le_one (f := f) (g := g) m
            have : lastPenalty f g m = 1 := by omega
            split_ifs <;> omega
    · -- `f` has a letter at `m`, and so does `g`, the same one
      have hgm : g m = f m := h m hfz
      have hgz : g m ≠ 0 := by rw [hgm]; exact hfz
      have hlf : lastSign f (m + 1) = f m := lastSign_succ_of_ne hfz
      have hlg : lastSign g (m + 1) = f m := by rw [lastSign_succ_of_ne hgz, hgm]
      have hL : lastPenalty f g (m + 1) = 0 := by
        unfold lastPenalty; rw [hlf, hlg]; simp
      have hbf : blocks f (m + 1) = blocks f m + (if f m ≠ lastSign f m then 1 else 0) :=
        blocks_succ_of_ne hfz
      have hbg : blocks g (m + 1) = blocks g m + (if f m ≠ lastSign g m then 1 else 0) := by
        rw [blocks_succ_of_ne hgz, hgm]
      rw [hL, hbf, hbg, Nat.add_zero]
      by_cases h0 : firstSign f m = 0
      · -- `f` begins at `m`
        have hbf0 : blocks f m = 0 := (firstSign_eq_zero_iff_blocks m).1 h0
        have hlf0 : lastSign f m = 0 := (lastSign_eq_zero_iff_firstSign m).2 h0
        have hincf : (if f m ≠ lastSign f m then 1 else 0) = 1 := by
          rw [ite_eq_left (by rw [hlf0]; exact hfz)]
        have hfs : firstSign f (m + 1) = f m := firstSign_succ_of_eq h0
        rw [hbf0, hincf]
        by_cases h0' : firstSign g m = 0
        · have hbg0 : blocks g m = 0 := (firstSign_eq_zero_iff_blocks m).1 h0'
          have hlg0 : lastSign g m = 0 := (lastSign_eq_zero_iff_firstSign m).2 h0'
          have hF : firstPenalty f g (m + 1) = 0 := by
            unfold firstPenalty
            rw [hfs, firstSign_succ_of_eq h0', hgm]
            simp
          rw [hF, hbg0, ite_eq_left (by rw [hlg0]; exact hfz)]
        · have hbg1 : 1 ≤ blocks g m := one_le_blocks_of_firstSign_ne_zero m h0'
          have hfsg : firstSign g (m + 1) = firstSign g m := firstSign_succ_of_ne h0'
          by_cases hsame : firstSign g m = f m
          · have hF : firstPenalty f g (m + 1) = 0 := by
              unfold firstPenalty; rw [hfs, hfsg, hsame]; simp
            rw [hF]
            omega
          · have hF : firstPenalty f g (m + 1) = 1 := by
              unfold firstPenalty
              rw [hfs, hfsg, ite_eq_left ⟨hfz, fun hc => hsame hc.symm⟩]
            rw [hF]
            by_cases hcg : f m = lastSign g m
            · have : 2 ≤ blocks g m :=
                two_le_blocks_of_firstSign_ne_lastSign m (by rw [← hcg]; exact hsame)
              rw [ite_eq_right (by simpa using hcg)]
              omega
            · rw [ite_eq_left hcg]; omega
      · -- `f` already had a letter before `m`
        have h0' : firstSign g m ≠ 0 := firstSign_ne_zero_of_contained h m h0
        have hF : firstPenalty f g (m + 1) = firstPenalty f g m := by
          unfold firstPenalty
          rw [firstSign_succ_of_ne h0, firstSign_succ_of_ne h0']
        rw [hF]
        by_cases hcf : f m = lastSign f m
        · rw [ite_eq_right (by simpa using hcf)]
          have := lastPenalty_le_one (f := f) (g := g) m
          split_ifs <;> omega
        · rw [ite_eq_left hcf]
          by_cases hcg : f m = lastSign g m
          · rw [ite_eq_right (by simpa using hcg)]
            have hlf0 : lastSign f m ≠ 0 := fun hc =>
              h0 ((lastSign_eq_zero_iff_firstSign m).1 hc)
            have hLm : lastPenalty f g m = 1 := by
              unfold lastPenalty
              rw [ite_eq_left ⟨hlf0, by rw [← hcg]; exact fun hc => hcf hc.symm⟩]
            omega
          · rw [ite_eq_left hcg]
            have := lastPenalty_le_one (f := f) (g := g) m
            omega

/-- Equal block counts force equal first signs: if the word of `f` is a subword of the word of `g`
and the two have the same number of blocks, then they begin with the same letter. -/
theorem firstSign_eq_of_blocks_eq (h : Contained f g) (m : ℕ) (hb : blocks f m = blocks g m)
    (hne : firstSign f m ≠ 0) : firstSign f m = firstSign g m := by
  by_contra hc
  have hF : firstPenalty f g m = 1 := by unfold firstPenalty; rw [ite_eq_left ⟨hne, hc⟩]
  have := blocks_add_penalties_le h m
  omega

end Hardness.DRS
