import Hardness.DRS.Tucker

/-!
# Schrijver's theorem from the octahedral Tucker lemma

This file carries out [Meunier, *The chromatic number of almost stable Kneser hypergraphs*,
J. Combin. Theory Ser. A **118** (2011) 1820–1828, §4 "Short combinatorial proof of Schrijver's
theorem"] in the form needed here: the statement `no_proper_cyclicStable_colouring`, that the
*cyclically* stable `r`-subsets of `{0, …, n-1}` admit no proper colouring with `n - 2r + 1`
colours, derived from `Hardness.DRS.octahedral_tucker`.

`Hardness.DRS.Schrijver` then transports it along `i ↦ (i : ZMod n)` to give
`Hardness.DRS.schrijver_lower_bound`.

## Meunier's labelling and the labelling of `Hardness.DRS.Tucker`

The module docstring of `Hardness.DRS.Tucker` records two `decide`-checked counterexamples showing
that the labelling used there for the *almost*-stable theorem — split at `alt(x) ≥ 2r - 1`, and
label a high vector by the **largest** colour realised in one of its two sign classes — does not
survive the passage to cyclic stability.  Both counterexamples stand; what they refute is that
labelling, not the theorem.  Meunier's labelling differs in three places, and each difference is
needed:

* the split is at `alt(x) ≥ 2 * r` (one higher), which is exactly the threshold at which
  `exists_cyclicStable_subset_signSet` below produces a *cyclically* stable `r`-set — and it
  produces one in **each** of the two sign classes, not just in one of them;
* a high vector is labelled by the **smallest** colour realised, not the largest;
* the two facts combine: the two classes are disjoint, so the two `r`-sets they contain get
  different colours, so the *smallest* colour realised is at most `n - 2r - 1` rather than
  `n - 2r`.  That is the one label the naive count is short of, and it is what brings the
  magnitudes back inside `{1, …, n-1}`, the range `octahedral_tucker` needs.

The first item is `Hardness.DRS.two_mul_card_blockStarts` in `Hardness.DRS.Alternation`:
blocks alternate in sign, so `2r` blocks means `r` blocks of *each* sign, and a block start of a
given sign at position `0` forces one more block of that sign than the wrap-around position
`n - 1` can consume.
-/

namespace Hardness.DRS

open Finset

/-! ### Stability for the cycle, on positions -/

/-- `S ⊆ {0, …, n-1}` is **stable for the `n`-cycle**: no two consecutive positions, and not both
endpoints `0` and `n - 1` (which are cyclically consecutive).  This is `Hardness.DRS.IsStable`
transported back from `ZMod n` to positions; see `Hardness.DRS.isStable_toCycle`. -/
def CyclicStable (n : ℕ) (S : Finset ℕ) : Prop := AlmostStable S ∧ (0 ∈ S → n - 1 ∉ S)

instance (n : ℕ) : DecidablePred (CyclicStable n) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

theorem cyclicStable_subset {n : ℕ} {S T : Finset ℕ} (hT : CyclicStable n T) (h : S ⊆ T) :
    CyclicStable n S :=
  ⟨almostStable_subset hT.1 h, fun h0 h1 => hT.2 (h h0) (h h1)⟩

theorem CyclicStable.almostStable {n : ℕ} {S : Finset ℕ} (h : CyclicStable n S) :
    AlmostStable S := h.1

/-! ### `2r` blocks give a cyclically stable `r`-set in *each* sign class -/

/-- **The cyclic block-start lemma.**  A word with at least `2 * k` blocks has, for each of the
two signs, at least `k` block starts of that sign once the wrap-around position `n - 1` is
discounted; and block starts of a given sign are pairwise non-adjacent.  So each sign class
contains a `k`-set that is stable for the `n`-cycle.

This is the step at which the cyclic case differs from the almost-stable one: `2 * k - 1` blocks
are *not* enough (see the `decide`-checked example in `Hardness.DRS.Tucker`), and the proof needs
`two_mul_card_blockStarts` — that blocks alternate in sign — rather than the pigeonhole
`exists_large_blockStarts`. -/
theorem exists_cyclicStable_blockStarts {f : ℕ → SignType} {n k : ℕ} (hk : 1 ≤ k)
    (hb : 2 * k ≤ blocks f n) {s : SignType} (hs : s ≠ 0) :
    ∃ S ⊆ blockStarts f n s, S.card = k ∧ CyclicStable n S := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [blocks_zero] at hb; omega
    · exact h
  have hbal := two_mul_card_blockStarts (f := f) n hs
  rw [ite_eq_right (show ¬ blocks f n = 0 by omega)] at hbal
  by_cases h0 : (0 : ℕ) ∈ blockStarts f n s
  · -- the first block starts at position `0`, so the wrap-around position must be dropped
    rw [mem_blockStarts] at h0
    have hf0 : f 0 ≠ 0 := h0.2.2.1
    have hfirst : firstSign f n = s := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [firstSign_succ_of_apply_zero_ne_zero hf0 m]
      exact h0.2.1
    rw [ite_eq_left hfirst] at hbal
    have hcard : k ≤ ((blockStarts f n s).erase (n - 1)).card := by
      by_cases hlast : (n - 1) ∈ blockStarts f n s
      · have hls : lastSign f n = s := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel, mem_blockStarts] at hlast
          rw [lastSign_succ_of_ne hlast.2.2.1, hlast.2.1]
        rw [ite_eq_left hls] at hbal
        rw [Finset.card_erase_of_mem hlast]
        omega
      · rw [Finset.erase_eq_of_notMem hlast]
        split_ifs at hbal <;> omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    have hsub : S ⊆ blockStarts f n s := hSsub.trans (Finset.erase_subset _ _)
    refine ⟨S, hsub, hScard, almostStable_subset (almostStable_blockStarts n) hsub, ?_⟩
    intro _ hmem
    exact (Finset.notMem_erase _ _) (hSsub hmem)
  · -- position `0` starts no block of sign `s`, so there is no wrap-around to worry about
    have hcard : k ≤ (blockStarts f n s).card := by split_ifs at hbal <;> omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨S, hSsub, hScard, almostStable_subset (almostStable_blockStarts n) hSsub,
      fun hmem => absurd (hSsub hmem) h0⟩

/-- The sign-class form of `exists_cyclicStable_blockStarts`: a sign vector with at least `2 * k`
blocks has a cyclically stable `k`-set inside **each** of its two sign classes. -/
theorem exists_cyclicStable_subset_signSet {n k : ℕ} (hk : 1 ≤ k) {x : Fin n → SignType}
    (hb : 2 * k ≤ blocks (seq x) n) {s : SignType} (hs : s ≠ 0) :
    ∃ S ⊆ signSet x s, S.card = k ∧ CyclicStable n S := by
  obtain ⟨S, hSsub, hScard, hSst⟩ := exists_cyclicStable_blockStarts (f := seq x) hk hb hs
  exact ⟨S, hSsub.trans (blockStarts_subset_signSet x s), hScard, hSst⟩

/-! ### `decide`-checks of the two statements above, at `n = 5`, `k = 2`

The first is the block-balance identity of `Hardness.DRS.Alternation` on every word of length `5`.
The next two are the content of `exists_cyclicStable_blockStarts` at `n = 5`, `k = 2`, stated
directly on sign classes: `alt(x) ≥ 4 = 2k` gives a cyclically stable `2`-set in **each** sign
class, and `alt(x) ≥ 3 = 2k - 1` does **not** — the counterexample `(+,-,0,0,+)` recorded in the
module docstring of `Hardness.DRS.Tucker`.  So the threshold `2 * k` here is sharp. -/

set_option maxRecDepth 20000 in
example : ∀ x : Fin 5 → SignType, ∀ s : SignType, s ≠ 0 →
    2 * (blockStarts (seq x) 5 s).card + (if blocks (seq x) 5 = 0 then 0 else 1)
      = blocks (seq x) 5 + (if firstSign (seq x) 5 = s then 1 else 0)
        + (if lastSign (seq x) 5 = s then 1 else 0) := by decide

set_option maxRecDepth 20000 in
example : ∀ x : Fin 5 → SignType, 4 ≤ blocks (seq x) 5 → ∀ s : SignType, s ≠ 0 →
    ∃ S ∈ (signSet x s).powersetCard 2, CyclicStable 5 S := by decide

set_option maxRecDepth 20000 in
example : ¬ (∀ x : Fin 5 → SignType, 3 ≤ blocks (seq x) 5 → ∀ s : SignType, s ≠ 0 →
    ∃ S ∈ (signSet x s).powersetCard 2, CyclicStable 5 S) := by decide

/-! ### The colours a sign class realises, and the smallest of them -/

/-- The smallest element of a finite set of naturals (`0` for the empty set). -/
noncomputable def minCol (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

theorem minCol_mem {s : Finset ℕ} (h : s.Nonempty) : minCol s ∈ s := by
  rw [minCol, dite_eq_left h]; exact s.min'_mem h

theorem minCol_le {s : Finset ℕ} {a : ℕ} (h : a ∈ s) : minCol s ≤ a := by
  rw [minCol, dite_eq_left ⟨a, h⟩]; exact s.min'_le a h

/-- The colours that `col` gives to the cyclically stable `r`-subsets of the sign class `s`
of `x`. -/
def cycColourSet {n : ℕ} (r : ℕ) (col : Finset ℕ → ℕ) (x : Fin n → SignType) (s : SignType) :
    Finset ℕ :=
  (((signSet x s).powersetCard r).filter (CyclicStable n)).image col

variable {n : ℕ}

theorem mem_cycColourSet {r : ℕ} {col : Finset ℕ → ℕ} {x : Fin n → SignType} {s : SignType}
    {c : ℕ} :
    c ∈ cycColourSet r col x s ↔
      ∃ S, S ⊆ signSet x s ∧ S.card = r ∧ CyclicStable n S ∧ col S = c := by
  simp only [cycColourSet, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨S, ⟨⟨hsub, hcard⟩, hst⟩, hc⟩; exact ⟨S, hsub, hcard, hst, hc⟩
  · rintro ⟨S, hsub, hcard, hst, hc⟩; exact ⟨S, ⟨⟨hsub, hcard⟩, hst⟩, hc⟩

theorem cycColourSet_neg {r : ℕ} {col : Finset ℕ → ℕ} (x : Fin n → SignType) (s : SignType) :
    cycColourSet r col (-x) s = cycColourSet r col x (-s) := by
  unfold cycColourSet
  rw [signSet_neg]

/-- Each of the two sign classes of a vector with at least `2r` blocks realises a colour. -/
theorem cycColourSet_nonempty {r : ℕ} (hr : 1 ≤ r) (col : Finset ℕ → ℕ) {x : Fin n → SignType}
    (hb : 2 * r ≤ blocks (seq x) n) {s : SignType} (hs : s ≠ 0) :
    (cycColourSet r col x s).Nonempty := by
  obtain ⟨S, hSsub, hScard, hSst⟩ := exists_cyclicStable_subset_signSet hr hb hs
  exact ⟨col S, mem_cycColourSet.2 ⟨S, hSsub, hScard, hSst, rfl⟩⟩

/-! ### No proper colouring of the cyclically stable `r`-sets with `n - 2r + 1` colours -/

/-- **The heart of Schrijver's theorem** [Meunier 2011, §4].  With `n - 2r + 1` colours there is
no colouring of the *cyclically* stable `r`-subsets of `{0, …, n-1}` in which disjoint sets
always get different colours.

The labelling fed to `octahedral_tucker'` is Meunier's.  A nonzero sign vector `x` with at most
`2r - 1` blocks is labelled by its number of blocks, signed by the sign of its first nonzero
entry.  A sign vector with at least `2r` blocks contains a cyclically stable `r`-set in **each**
of its two sign classes (`exists_cyclicStable_subset_signSet`); it is labelled by `2r` plus the
**smallest** colour so realised, signed by which of the two classes realises it.

The magnitudes land in `{1, …, n-1}`, which is what `octahedral_tucker` needs, and the last of
those — the bound `mc x + 2r + 1 ≤ n` — is exactly where "both classes, smallest colour" pays
for itself: the two classes are disjoint, so they realise two *different* colours, so the
smaller of the two is at most `n - 2r - 1`. -/
theorem no_proper_cyclicStable_colouring {n r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n)
    (col : Finset ℕ → ℕ) (hcol : ∀ S, col S + 2 * r ≤ n)
    (hproper : ∀ S T : Finset ℕ, S ⊆ Finset.range n → T ⊆ Finset.range n →
      CyclicStable n S → CyclicStable n T → S.card = r → T.card = r → Disjoint S T →
      col S ≠ col T) : False := by
  classical
  set allCol : (Fin n → SignType) → Finset ℕ :=
    fun x => cycColourSet r col x 1 ∪ cycColourSet r col x (-1) with hallCol
  set mc : (Fin n → SignType) → ℕ := fun x => minCol (allCol x) with hmc
  set mag : (Fin n → SignType) → ℕ :=
    fun x => if blocks (seq x) n ≤ 2 * r - 1 then blocks (seq x) n else 2 * r + mc x with hmagd
  set sgn : (Fin n → SignType) → Bool :=
    fun x => if blocks (seq x) n ≤ 2 * r - 1 then decide (firstSign (seq x) n = 1)
      else decide (mc x ∈ cycColourSet r col x 1) with hsgnd
  -- the two sign classes never realise a common colour
  have hdisj : ∀ x : Fin n → SignType,
      Disjoint (cycColourSet r col x 1) (cycColourSet r col x (-1)) := by
    intro x
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [mem_cycColourSet] at hc hc'
    obtain ⟨S, hS, hScard, hSst, hScol⟩ := hc
    obtain ⟨T, hT, hTcard, hTst, hTcol⟩ := hc'
    exact hproper S T (hS.trans (signSet_subset_range x 1))
      (hT.trans (signSet_subset_range x (-1))) hSst hTst hScard hTcard
      ((disjoint_signSet x).mono hS hT) (by rw [hScol, hTcol])
  -- a vector with at least `2r` blocks realises a colour in each of its two classes
  have hne1 : ∀ x : Fin n → SignType, 2 * r ≤ blocks (seq x) n →
      (cycColourSet r col x 1).Nonempty := fun x hb =>
    cycColourSet_nonempty hr col hb (by decide)
  have hne2 : ∀ x : Fin n → SignType, 2 * r ≤ blocks (seq x) n →
      (cycColourSet r col x (-1)).Nonempty := fun x hb =>
    cycColourSet_nonempty hr col hb (by decide)
  have hallNe : ∀ x : Fin n → SignType, 2 * r ≤ blocks (seq x) n → (allCol x).Nonempty :=
    fun x hb => (hne1 x hb).mono Finset.subset_union_left
  -- ... and those two colours differ, so the smaller one is at most `n - 2r - 1`
  have hbound : ∀ x : Fin n → SignType, 2 * r ≤ blocks (seq x) n → mc x + 2 * r + 1 ≤ n := by
    intro x hb
    obtain ⟨a, ha⟩ := hne1 x hb
    obtain ⟨b, hb'⟩ := hne2 x hb
    have hab : a ≠ b := fun h => (Finset.disjoint_left.1 (hdisj x) ha) (h ▸ hb')
    have hma : mc x ≤ a := minCol_le (Finset.mem_union_left _ ha)
    have hmb : mc x ≤ b := minCol_le (Finset.mem_union_right _ hb')
    have hca : a + 2 * r ≤ n := by
      rw [mem_cycColourSet] at ha; obtain ⟨S, -, -, -, rfl⟩ := ha; exact hcol S
    have hcb : b + 2 * r ≤ n := by
      rw [mem_cycColourSet] at hb'; obtain ⟨T, -, -, -, rfl⟩ := hb'; exact hcol T
    omega
  -- the magnitudes are in range
  have hpos : ∀ x : Fin n → SignType, x ≠ 0 → 1 ≤ mag x := by
    intro x hx
    simp only [hmagd]
    split_ifs with h
    · exact Nat.pos_of_ne_zero (blocks_ne_zero_of_ne_zero hx)
    · omega
  have hlt : ∀ x : Fin n → SignType, x ≠ 0 → mag x + 1 ≤ n := by
    intro x _
    simp only [hmagd]
    split_ifs with h
    · omega
    · have := hbound x (by omega); omega
  -- antisymmetry
  have hblneg : ∀ x : Fin n → SignType, blocks (seq (-x)) n = blocks (seq x) n := by
    intro x
    have : seq (-x) = fun i => -(seq x i) := funext (seq_neg x)
    rw [this, blocks_neg]
  have hallneg : ∀ x : Fin n → SignType, allCol (-x) = allCol x := by
    intro x
    simp only [hallCol]
    rw [cycColourSet_neg, cycColourSet_neg, show -(1 : SignType) = -1 from rfl,
      show - -(1 : SignType) = 1 from rfl, Finset.union_comm]
  have hmcneg : ∀ x : Fin n → SignType, mc (-x) = mc x := by
    intro x; simp only [hmc, hallneg x]
  have hmagneg : ∀ x : Fin n → SignType, x ≠ 0 → mag (-x) = mag x := by
    intro x _
    simp only [hmagd, hblneg x, hmcneg x]
  have hsgnneg : ∀ x : Fin n → SignType, x ≠ 0 → sgn (-x) = !sgn x := by
    intro x hx
    simp only [hsgnd, hblneg x]
    split_ifs with h
    · have hfs : firstSign (seq (-x)) n = -(firstSign (seq x) n) := by
        have : seq (-x) = fun i => -(seq x i) := funext (seq_neg x)
        rw [this, firstSign_neg]
      have hne := firstSign_ne_zero_of_ne_zero hx
      rw [hfs]
      revert hne
      generalize firstSign (seq x) n = a
      revert a
      decide
    · have hmem : mc x ∈ allCol x := minCol_mem (hallNe x (by omega))
      rw [hmcneg x, cycColourSet_neg, show -(1 : SignType) = -1 from rfl]
      rw [hallCol, Finset.mem_union] at hmem
      by_cases h1 : mc x ∈ cycColourSet r col x 1
      · rw [decide_eq_true h1, Bool.not_true, decide_eq_false]
        exact Finset.disjoint_left.1 (hdisj x) h1
      · rw [decide_eq_false h1, Bool.not_false, decide_eq_true]
        exact hmem.resolve_left h1
  -- Tucker
  obtain ⟨x, y, hx, hy, hnest, hmageq, hsgnne⟩ :=
    octahedral_tucker' (by omega) mag sgn hpos hlt hmagneg hsgnneg
  simp only [hmagd] at hmageq
  by_cases hcx : blocks (seq x) n ≤ 2 * r - 1 <;> by_cases hcy : blocks (seq y) n ≤ 2 * r - 1
  · -- both labels are block counts: equal counts force equal first signs
    rw [ite_eq_left hcx, ite_eq_left hcy] at hmageq
    refine hsgnne ?_
    simp only [hsgnd]
    rw [ite_eq_left hcx, ite_eq_left hcy,
      firstSign_eq_of_blocks_eq (contained_of_nested hnest) n hmageq
        (firstSign_ne_zero_of_ne_zero hx)]
  · rw [ite_eq_left hcx, ite_eq_right hcy] at hmageq
    omega
  · rw [ite_eq_right hcx, ite_eq_left hcy] at hmageq
    omega
  · -- both labels are colours: the two sign classes realise a common colour
    rw [ite_eq_right hcx, ite_eq_right hcy] at hmageq
    have hmceq : mc x = mc y := by omega
    have hxmem : mc x ∈ allCol x := minCol_mem (hallNe x (by omega))
    have hymem : mc y ∈ allCol y := minCol_mem (hallNe y (by omega))
    rw [hallCol, Finset.mem_union] at hxmem hymem
    have hsx : sgn x = decide (mc x ∈ cycColourSet r col x 1) := by
      simp only [hsgnd]; rw [ite_eq_right hcx]
    have hsy : sgn y = decide (mc y ∈ cycColourSet r col y 1) := by
      simp only [hsgnd]; rw [ite_eq_right hcy]
    -- a colour realised by the `+` class of one and the `-` class of the other
    have key : ∀ (u v : Fin n → SignType) (s : SignType), s ≠ 0 → Nested u v →
        ∀ c : ℕ, c ∈ cycColourSet r col u s → c ∈ cycColourSet r col v (-s) → False := by
      intro u v s hs huv c hcu hcv
      rw [mem_cycColourSet] at hcu hcv
      obtain ⟨S, hS, hScard, hSst, hScol⟩ := hcu
      obtain ⟨T, hT, hTcard, hTst, hTcol⟩ := hcv
      have hSv : S ⊆ signSet v s := hS.trans (signSet_mono huv hs)
      refine hproper S T (hSv.trans (signSet_subset_range v s))
        (hT.trans (signSet_subset_range v (-s))) hSst hTst hScard hTcard ?_ (by rw [hScol, hTcol])
      rcases SignType.eq_zero_or_one_or_neg_one s with h | h | h
      · exact absurd h hs
      · subst h
        exact (disjoint_signSet v).mono hSv hT
      · subst h
        rw [show - -(1 : SignType) = 1 from rfl] at hT
        exact ((disjoint_signSet v).mono hT hSv).symm
    by_cases h1 : mc x ∈ cycColourSet r col x 1
    · have h2 : mc y ∉ cycColourSet r col y 1 := by
        intro hc
        exact hsgnne (by rw [hsx, hsy, decide_eq_true h1, decide_eq_true hc])
      have h3 : mc y ∈ cycColourSet r col y (-1) := hymem.resolve_left h2
      exact key x y 1 (by decide) hnest (mc x) h1 (by rw [hmceq]; exact h3)
    · have h2 : mc y ∈ cycColourSet r col y 1 := by
        by_contra hc
        exact hsgnne (by rw [hsx, hsy, decide_eq_false h1, decide_eq_false hc])
      have h3 : mc x ∈ cycColourSet r col x (-1) := hxmem.resolve_left h1
      refine key x y (-1) (by decide) hnest (mc x) h3 ?_
      rw [show - -(1 : SignType) = 1 from rfl, hmceq]
      exact h2

end Hardness.DRS
