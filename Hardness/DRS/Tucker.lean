import Hardness.DRS.OctahedralFan

/-!
# The octahedral Tucker lemma, and the almost-stable Kneser theorem

This file contains

* `octahedral_tucker` — the **octahedral Tucker lemma**, the combinatorial form of the
  Borsuk–Ulam theorem (mathlib has neither Borsuk–Ulam nor Tucker's lemma).  It is a purely
  combinatorial statement about labellings of the nonzero sign vectors of length `n`, and it is
  proved here from the path-following / parity count of `Hardness.DRS.OctahedralFan`.
* `almostStable_kneser_lower_bound` — **the almost-stable Kneser theorem** for graphs, proved
  from it: a colouring of the *almost stable* `r`-subsets of `{0,…,n-1}` (no two consecutive
  integers) by `n - 2r + 1` colours always has two disjoint sets of the same colour, i.e.
  `χ(KG(n,r)_{~stab}) ≥ n - 2r + 2`.  This is the `p = 2` case of
  [Meunier, *The chromatic number of almost stable Kneser hypergraphs*, JCTA 118 (2011)], by
  the method of [Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24
  (2004)] and [Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*,
  Invent. Math. 147 (2002)].

## What *this labelling* does not give: Schrijver's theorem

`Hardness.DRS.schrijver_lower_bound` is the same statement for the stable sets of the *cycle*
`ZMod k` — no two *cyclically* consecutive elements.  That is strictly stronger, and it does
**not** follow from the octahedral Tucker lemma *by the labelling used below*.  Two facts, both
checkable on small cases, pin down the obstruction; `n = 5`, `r = 2` suffices for both.

It does follow from `octahedral_tucker` by a *different* labelling, Meunier's: see
`Hardness.DRS.CyclicStable`, which proves `Hardness.DRS.schrijver_lower_bound`.  The two
counterexamples below limit this labelling, not the theorem; the second of them is what forces
the split at `alt(x) ≥ 2r` there.

* The labelling below sends a sign vector `x` with `alt(x) ≥ 2r - 1` to a colour of an
  almost-stable `r`-set found inside one of its two sign classes, namely a set of block starts
  of one sign (`almostStable_blockStarts`).  For *cyclic* stability one also needs the set to
  avoid `{0, n-1}`, and that fails: `x = (+,-,0,0,+)` has `alt(x) = 3 = 2r - 1`, its sign classes
  are `{0,4}` and `{1}`, and neither contains a cyclically stable `2`-set of the `5`-cycle.
  So for cyclic stability the case split has to be made at `alt(x) ≥ 2r`, which costs one label.
* That one label cannot be recovered by merging two of the low labels `alt(x) ∈ {1,…,2r-1}`:
  `x = (0,-,0,0,+) ⊆ y = (+,-,0,0,+)` are nested with `alt(x) = 2`, `alt(y) = 3` and *opposite*
  first signs, so any labelling giving them the same magnitude gives them complementary labels,
  and Tucker's hypothesis fails.  (Likewise `(0,+,0,0,0) ⊆ (-,+,0,0,0)` for levels `1` and `2`.)

Ziegler's combinatorial proof of Schrijver's theorem is correspondingly *not* a direct
application of the octahedral Tucker lemma with this labelling; it runs a chain of equivariant
maps through the complexes of sign vectors of bounded alternation number.  Meunier's later proof
*is* a direct application, with the labelling of `Hardness.DRS.CyclicStable`; the label the
count above is short of is recovered there from the fact that at `alt(x) ≥ 2r` **both** sign classes
contain a cyclically stable `r`-set, so the *smallest* colour they jointly realise is one less
than the palette allows.
-/

namespace Hardness.DRS

open Finset

/-! ### Sign vectors -/

/-- A sign vector of length `n`, read as a sign sequence on `ℕ` (zero beyond `n`). -/
def seq {n : ℕ} (x : Fin n → SignType) (i : ℕ) : SignType := if h : i < n then x ⟨i, h⟩ else 0

variable {n : ℕ}

theorem seq_apply {x : Fin n → SignType} {i : ℕ} (h : i < n) : seq x i = x ⟨i, h⟩ := dite_eq_left h

theorem seq_of_le {x : Fin n → SignType} {i : ℕ} (h : n ≤ i) : seq x i = 0 :=
  dite_eq_right (by omega)

theorem seq_neg (x : Fin n → SignType) (i : ℕ) : seq (-x) i = -(seq x i) := by
  unfold seq
  by_cases h : i < n
  · rw [dite_eq_left h, dite_eq_left h]; rfl
  · rw [dite_eq_right h, dite_eq_right h]; decide

theorem contained_of_nested {x y : Fin n → SignType} (h : Nested x y) :
    Contained (seq x) (seq y) := by
  intro i hi
  by_cases hin : i < n
  · rw [seq_apply hin, seq_apply hin] at *
    exact h _ hi
  · exact absurd (seq_of_le (not_lt.1 hin)) hi

theorem exists_seq_ne_zero {x : Fin n → SignType} (h : x ≠ 0) : ∃ i < n, seq x i ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (funext fun i => by
    have := hc i.val i.isLt
    rwa [seq_apply i.isLt, Fin.eta] at this)

theorem blocks_ne_zero_of_ne_zero {x : Fin n → SignType} (h : x ≠ 0) : blocks (seq x) n ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := exists_seq_ne_zero h
  intro h0
  exact hne ((blocks_eq_zero_iff n).1 h0 i hi)

theorem firstSign_ne_zero_of_ne_zero {x : Fin n → SignType} (h : x ≠ 0) :
    firstSign (seq x) n ≠ 0 := fun h0 =>
  blocks_ne_zero_of_ne_zero h ((firstSign_eq_zero_iff_blocks n).1 h0)

/-! ### The octahedral Tucker lemma -/

/-- **The octahedral Tucker lemma.**  An antisymmetric labelling of the nonzero sign vectors of
length `n ≥ 1` by `±1, …, ±(n-1)` always has a *complementary nested pair*: faces `x ⊆ y` of the
octahedron with `λ(x) = -λ(y)`.

This is the combinatorial form of the Borsuk–Ulam theorem (Tucker's lemma for the boundary
complex of the `n`-dimensional cross-polytope), and it has a purely combinatorial proof by
path-following on the graph whose vertices are the "almost complementary" simplices; that proof
is `Hardness.DRS.Fan.exists_complementary_nested` in `Hardness.DRS.OctahedralFan`, via Ky
Fan's counting lemma.

The hypotheses are satisfiable — for instance `λ(x) = ±1` according to the sign of the first
nonzero entry of `x` obeys all of them for `n ≥ 2` — so the statement is not vacuous; and at
`n = 1` it *is* vacuous, since `1 ≤ |λ x| ≤ 0` is unsatisfiable, which is as it must be: for
`n = 1` there is no complementary nested pair.

**The `hn` hypothesis.**  Without `1 ≤ n` the statement is *false*: at `n = 0` the only
sign vector is `0`, so `hne` and `hle` hold vacuously, `hanti` holds of `λ = 0`, and yet the
conclusion asserts the existence of a nonzero sign vector.  See
`octahedral_tucker_zero_counterexample` below.  Both uses of the lemma in this library have
`2 ≤ n`. -/
theorem octahedral_tucker (hn : 1 ≤ n) (lam : (Fin n → SignType) → ℤ)
    (hne : ∀ x : Fin n → SignType, x ≠ 0 → lam x ≠ 0)
    (hle : ∀ x : Fin n → SignType, x ≠ 0 → |lam x| ≤ (n : ℤ) - 1)
    (hanti : ∀ x : Fin n → SignType, lam (-x) = - lam x) :
    ∃ x y : Fin n → SignType, x ≠ 0 ∧ y ≠ 0 ∧ Nested x y ∧ lam x = - lam y :=
  Fan.exists_complementary_nested hn lam hne hle hanti

/-- **The `hn : 1 ≤ n` hypothesis of `octahedral_tucker` is necessary.**  At `n = 0` every sign
vector is `0`, so the three hypotheses hold of `λ = 0` while the conclusion fails. -/
theorem octahedral_tucker_zero_counterexample :
    ¬ ∀ lam : (Fin 0 → SignType) → ℤ,
      (∀ x : Fin 0 → SignType, x ≠ 0 → lam x ≠ 0) →
      (∀ x : Fin 0 → SignType, x ≠ 0 → |lam x| ≤ ((0 : ℕ) : ℤ) - 1) →
      (∀ x : Fin 0 → SignType, lam (-x) = - lam x) →
      ∃ x y : Fin 0 → SignType, x ≠ 0 ∧ y ≠ 0 ∧ Nested x y ∧ lam x = - lam y := by
  intro h
  have hz : ∀ x : Fin 0 → SignType, x = 0 := fun x => funext fun i => i.elim0
  obtain ⟨x, -, hx, -, -, -⟩ :=
    h (fun _ => 0) (fun x hx => absurd (hz x) hx) (fun x hx => absurd (hz x) hx)
      (fun _ => by simp)
  exact hx (hz x)

/-- **The `n = 2` case of `octahedral_tucker`, proved.**  A check on the statement of
`octahedral_tucker`: at `n = 2` the labels are forced into `{±1}`, and the four faces
`(+,0) ⊆ (+,-)`, `(0,-) ⊆ (+,-)`, `(+,0) ⊆ (+,+)`, `(0,+) ⊆ (+,+)` cannot all avoid being
complementary.  (At `n = 1` the hypotheses are unsatisfiable, and rightly so: there is no
complementary nested pair.) -/
theorem octahedral_tucker_two (lam : (Fin 2 → SignType) → ℤ)
    (hne : ∀ x : Fin 2 → SignType, x ≠ 0 → lam x ≠ 0)
    (hle : ∀ x : Fin 2 → SignType, x ≠ 0 → |lam x| ≤ ((2 : ℕ) : ℤ) - 1)
    (hanti : ∀ x : Fin 2 → SignType, lam (-x) = - lam x) :
    ∃ x y : Fin 2 → SignType, x ≠ 0 ∧ y ≠ 0 ∧ Nested x y ∧ lam x = - lam y := by
  have hval : ∀ x : Fin 2 → SignType, x ≠ 0 → lam x = 1 ∨ lam x = -1 := by
    intro x hx
    have h1 := hne x hx
    have h2 := hle x hx
    rw [abs_le] at h2
    push_cast at h2
    omega
  have hu : (![1, 0] : Fin 2 → SignType) ≠ 0 := by decide
  have hv : (![0, -1] : Fin 2 → SignType) ≠ 0 := by decide
  have hw : (![1, -1] : Fin 2 → SignType) ≠ 0 := by decide
  have hz : (![1, 1] : Fin 2 → SignType) ≠ 0 := by decide
  have hp : (![0, 1] : Fin 2 → SignType) ≠ 0 := by decide
  have hlp : lam (![0, 1] : Fin 2 → SignType) = - lam (![0, -1] : Fin 2 → SignType) := by
    rw [show (![0, 1] : Fin 2 → SignType) = -(![0, -1] : Fin 2 → SignType) by decide, hanti]
  by_cases h1 : lam (![1, 0] : Fin 2 → SignType) = - lam (![1, -1] : Fin 2 → SignType)
  · exact ⟨_, _, hu, hw, by decide, h1⟩
  by_cases h2 : lam (![0, -1] : Fin 2 → SignType) = - lam (![1, -1] : Fin 2 → SignType)
  · exact ⟨_, _, hv, hw, by decide, h2⟩
  by_cases h3 : lam (![1, 0] : Fin 2 → SignType) = - lam (![1, 1] : Fin 2 → SignType)
  · exact ⟨_, _, hu, hz, by decide, h3⟩
  refine ⟨_, _, hp, hz, by decide, ?_⟩
  rw [hlp]
  have hU := hval _ hu
  have hW := hval _ hw
  have hV := hval _ hv
  have hZ := hval _ hz
  omega

/-- The octahedral Tucker lemma in "magnitude and sign" form, which is how a colouring is
encoded: `mag` is the label's absolute value and `sgn` its sign. -/
theorem octahedral_tucker' (hn : 1 ≤ n) (mag : (Fin n → SignType) → ℕ)
    (sgn : (Fin n → SignType) → Bool)
    (hpos : ∀ x : Fin n → SignType, x ≠ 0 → 1 ≤ mag x)
    (hlt : ∀ x : Fin n → SignType, x ≠ 0 → mag x + 1 ≤ n)
    (hmag : ∀ x : Fin n → SignType, x ≠ 0 → mag (-x) = mag x)
    (hsgn : ∀ x : Fin n → SignType, x ≠ 0 → sgn (-x) = !sgn x) :
    ∃ x y : Fin n → SignType, x ≠ 0 ∧ y ≠ 0 ∧ Nested x y ∧ mag x = mag y ∧ sgn x ≠ sgn y := by
  classical
  set lam : (Fin n → SignType) → ℤ := fun x =>
    if x = 0 then 0 else if sgn x then (mag x : ℤ) else -(mag x : ℤ) with hlam
  have habs : ∀ x : Fin n → SignType, x ≠ 0 → |lam x| = (mag x : ℤ) := by
    intro x hx
    simp only [hlam, ite_eq_right hx]
    cases sgn x <;> simp
  have hzero : ∀ z : Fin n → SignType, z ≠ 0 →
      (sgn z = true → lam z = (mag z : ℤ)) ∧ (sgn z = false → lam z = -(mag z : ℤ)) := by
    intro z hz
    constructor <;> intro hb <;> simp [hlam, hz, hb]
  have hne : ∀ z : Fin n → SignType, z ≠ 0 → lam z ≠ 0 := by
    intro z hz h0
    have h1 := habs z hz
    have h2 := hpos z hz
    rw [h0, abs_zero] at h1
    omega
  have hle : ∀ z : Fin n → SignType, z ≠ 0 → |lam z| ≤ (n : ℤ) - 1 := by
    intro z hz
    rw [habs z hz]
    have := hlt z hz
    omega
  have hanti : ∀ z : Fin n → SignType, lam (-z) = - lam z := by
    intro z
    by_cases hz : z = 0
    · have hz' : -z = 0 := by rw [hz]; funext i; exact (by decide : -(0 : SignType) = 0)
      simp only [hlam, ite_eq_left hz, ite_eq_left hz', neg_zero]
    · have hz' : -z ≠ 0 := neg_fun_ne_zero hz
      simp only [hlam, ite_eq_right hz, ite_eq_right hz', hmag z hz, hsgn z hz]
      cases sgn z <;> simp
  obtain ⟨x, y, hx, hy, hnest, hcompl⟩ := octahedral_tucker hn lam hne hle hanti
  refine ⟨x, y, hx, hy, hnest, ?_, ?_⟩
  · have h1 := habs x hx
    have h2 := habs y hy
    rw [hcompl, abs_neg] at h1
    omega
  · intro hs
    have hpx := hpos x hx
    have hpy := hpos y hy
    obtain ⟨hx1, hx2⟩ := hzero x hx
    obtain ⟨hy1, hy2⟩ := hzero y hy
    cases hbx : sgn x
    · have hby : sgn y = false := by rw [← hs, hbx]
      rw [hx2 hbx, hy2 hby] at hcompl
      omega
    · have hby : sgn y = true := by rw [← hs, hbx]
      rw [hx1 hbx, hy1 hby] at hcompl
      omega

/-- The labelling of a sign vector by the sign of its first nonzero entry. -/
def firstSignLabel {n : ℕ} (x : Fin n → SignType) : ℤ :=
  if firstSign (seq x) n = 1 then 1 else if firstSign (seq x) n = -1 then -1 else 0

/-- **The hypotheses of `octahedral_tucker` are satisfiable**, so it is not vacuous: label a
nonzero sign vector by the sign of its first nonzero entry.  (For `n = 1` no labelling meets
them, since `1 ≤ |λ x| ≤ 0` is impossible — as it must be, there being no complementary nested
pair for `n = 1`.) -/
theorem octahedral_tucker_hypotheses_satisfiable (hn : 2 ≤ n) :
    ∃ lam : (Fin n → SignType) → ℤ,
      (∀ x : Fin n → SignType, x ≠ 0 → lam x ≠ 0) ∧
      (∀ x : Fin n → SignType, x ≠ 0 → |lam x| ≤ (n : ℤ) - 1) ∧
      (∀ x : Fin n → SignType, lam (-x) = - lam x) := by
  classical
  refine ⟨firstSignLabel, ?_, ?_, ?_⟩
  · intro x hx
    have hne := firstSign_ne_zero_of_ne_zero hx
    unfold firstSignLabel
    rcases SignType.eq_zero_or_one_or_neg_one (firstSign (seq x) n) with h | h | h
    · exact absurd h hne
    · simp [h]
    · simp [h]
  · intro x _
    have hn' : (1 : ℤ) ≤ (n : ℤ) - 1 := by
      have : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      omega
    unfold firstSignLabel
    split_ifs <;> simp <;> omega
  · intro x
    have hfs : firstSign (seq (-x)) n = -(firstSign (seq x) n) := by
      have h : seq (-x) = fun i => -(seq x i) := funext (seq_neg x)
      rw [h, firstSign_neg]
    unfold firstSignLabel
    rw [hfs]
    rcases SignType.eq_zero_or_one_or_neg_one (firstSign (seq x) n) with h | h | h <;>
      rw [h] <;> decide

/-! ### Sign classes and the colours they realise -/

/-- The positions of `{0,…,n-1}` carrying the sign `s` in `x`. -/
def signSet {n : ℕ} (x : Fin n → SignType) (s : SignType) : Finset ℕ :=
  (Finset.range n).filter fun i => seq x i = s

theorem signSet_subset_range (x : Fin n → SignType) (s : SignType) :
    signSet x s ⊆ Finset.range n := Finset.filter_subset _ _

theorem mem_signSet {x : Fin n → SignType} {s : SignType} {i : ℕ} :
    i ∈ signSet x s ↔ i < n ∧ seq x i = s := by simp [signSet]

theorem signSet_mono {x y : Fin n → SignType} (h : Nested x y) {s : SignType} (hs : s ≠ 0) :
    signSet x s ⊆ signSet y s := by
  intro i hi
  rw [mem_signSet] at hi ⊢
  refine ⟨hi.1, ?_⟩
  rw [contained_of_nested h i (by rw [hi.2]; exact hs), hi.2]

theorem signSet_neg (x : Fin n → SignType) (s : SignType) :
    signSet (-x) s = signSet x (-s) := by
  unfold signSet
  refine Finset.filter_congr fun i _ => ?_
  rw [seq_neg]
  constructor
  · intro h; rw [← h, signType_neg_neg]
  · intro h; rw [h, signType_neg_neg]

theorem disjoint_signSet (x : Fin n → SignType) :
    Disjoint (signSet x 1) (signSet x (-1)) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_signSet] at hi hi'
  rw [hi.2] at hi'
  exact absurd hi'.2 (by decide)

/-- The block starts of sign `s` all carry the sign `s`. -/
theorem blockStarts_subset_signSet (x : Fin n → SignType) (s : SignType) :
    blockStarts (seq x) n s ⊆ signSet x s := blockStarts_subset_class n s

/-- The colours that the colouring `col` gives to the almost-stable `r`-subsets of the sign
class `s` of `x`. -/
def colourSet {n : ℕ} (r : ℕ) (col : Finset ℕ → ℕ) (x : Fin n → SignType) (s : SignType) :
    Finset ℕ :=
  (((signSet x s).powersetCard r).filter AlmostStable).image col

theorem mem_colourSet {r : ℕ} {col : Finset ℕ → ℕ} {x : Fin n → SignType} {s : SignType}
    {c : ℕ} :
    c ∈ colourSet r col x s ↔
      ∃ S, S ⊆ signSet x s ∧ S.card = r ∧ AlmostStable S ∧ col S = c := by
  simp only [colourSet, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨S, ⟨⟨hsub, hcard⟩, hst⟩, hc⟩; exact ⟨S, hsub, hcard, hst, hc⟩
  · rintro ⟨S, hsub, hcard, hst, hc⟩; exact ⟨S, ⟨⟨hsub, hcard⟩, hst⟩, hc⟩

theorem colourSet_mono {r : ℕ} {col : Finset ℕ → ℕ} {x y : Fin n → SignType} (h : Nested x y)
    {s : SignType} (hs : s ≠ 0) : colourSet r col x s ⊆ colourSet r col y s := by
  intro c hc
  rw [mem_colourSet] at hc ⊢
  obtain ⟨S, hsub, hcard, hst, hcol⟩ := hc
  exact ⟨S, hsub.trans (signSet_mono h hs), hcard, hst, hcol⟩

theorem colourSet_neg {r : ℕ} {col : Finset ℕ → ℕ} (x : Fin n → SignType) (s : SignType) :
    colourSet r col (-x) s = colourSet r col x (-s) := by
  unfold colourSet
  rw [signSet_neg]

/-- **Where the colouring enters.**  A sign vector with at least `2r - 1` blocks has an
almost-stable `r`-set inside one of its two sign classes, namely `r` block starts of one sign. -/
theorem colourSet_union_nonempty {r : ℕ} (col : Finset ℕ → ℕ) {x : Fin n → SignType}
    (hb : 2 * r - 1 ≤ blocks (seq x) n) :
    (colourSet r col x 1 ∪ colourSet r col x (-1)).Nonempty := by
  obtain ⟨s, hs, hcard⟩ := exists_large_blockStarts (f := seq x) hb
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  have hst : AlmostStable S := almostStable_subset (almostStable_blockStarts n) hSsub
  have hmem : col S ∈ colourSet r col x s :=
    mem_colourSet.2 ⟨S, hSsub.trans (blockStarts_subset_signSet x s), hScard, hst, rfl⟩
  rcases SignType.eq_zero_or_one_or_neg_one s with h | h | h
  · exact absurd h hs
  · exact ⟨col S, Finset.mem_union_left _ (h ▸ hmem)⟩
  · exact ⟨col S, Finset.mem_union_right _ (h ▸ hmem)⟩

/-! ### The almost-stable Kneser theorem -/

theorem sup_id_mem {s : Finset ℕ} (h : s.Nonempty) : s.sup id ∈ s := by
  rw [← Finset.sup'_eq_sup h, ← Finset.max'_eq_sup']
  exact Finset.max'_mem _ _

/-- **No proper colouring.**  This is the heart of the matter: with `n - 2r + 1` colours there is
no colouring of the almost-stable `r`-subsets of `{0,…,n-1}` in which disjoint sets always get
different colours.

The labelling fed to the octahedral Tucker lemma is the classical one.  A nonzero sign vector `x`
with fewer than `2r - 1` blocks is labelled by its number of blocks, signed by the sign of its
first nonzero entry; a sign vector with at least `2r - 1` blocks contains an almost-stable
`r`-set in one of its two sign classes, and is labelled by `2r - 2` plus the largest colour so
realised, signed by which of the two classes realises it. -/
theorem no_proper_almostStable_colouring {n r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n)
    (col : Finset ℕ → ℕ) (hcol : ∀ S, col S ≤ n - 2 * r)
    (hproper : ∀ S T : Finset ℕ, S ⊆ Finset.range n → T ⊆ Finset.range n →
      AlmostStable S → AlmostStable T → S.card = r → T.card = r → Disjoint S T →
      col S ≠ col T) : False := by
  classical
  set allCol : (Fin n → SignType) → Finset ℕ :=
    fun x => colourSet r col x 1 ∪ colourSet r col x (-1) with hallCol
  set mc : (Fin n → SignType) → ℕ := fun x => (allCol x).sup id with hmc
  set mag : (Fin n → SignType) → ℕ :=
    fun x => if blocks (seq x) n ≤ 2 * r - 2 then blocks (seq x) n else 2 * r - 1 + mc x with hmagd
  set sgn : (Fin n → SignType) → Bool :=
    fun x => if blocks (seq x) n ≤ 2 * r - 2 then decide (firstSign (seq x) n = 1)
      else decide (mc x ∈ colourSet r col x 1) with hsgnd
  -- the two sign classes never realise a common colour
  have hdisj : ∀ x : Fin n → SignType, Disjoint (colourSet r col x 1) (colourSet r col x (-1)) := by
    intro x
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [mem_colourSet] at hc hc'
    obtain ⟨S, hS, hScard, hSst, hScol⟩ := hc
    obtain ⟨T, hT, hTcard, hTst, hTcol⟩ := hc'
    refine hproper S T (hS.trans (signSet_subset_range x 1)) (hT.trans (signSet_subset_range x (-1)))
      hSst hTst hScard hTcard ((disjoint_signSet x).mono hS hT) ?_
    rw [hScol, hTcol]
  -- the magnitudes are in range
  have hmcle : ∀ x : Fin n → SignType, mc x ≤ n - 2 * r := by
    intro x
    exact Finset.sup_le fun c hc => by
      rw [hallCol, Finset.mem_union] at hc
      rcases hc with hc | hc <;> rw [mem_colourSet] at hc <;>
        obtain ⟨S, -, -, -, hcol'⟩ := hc <;> exact hcol' ▸ hcol S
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
    · have := hmcle x; omega
  -- antisymmetry
  have hblneg : ∀ x : Fin n → SignType, blocks (seq (-x)) n = blocks (seq x) n := by
    intro x
    have : seq (-x) = fun i => -(seq x i) := funext (seq_neg x)
    rw [this, blocks_neg]
  have hallneg : ∀ x : Fin n → SignType, allCol (-x) = allCol x := by
    intro x
    simp only [hallCol]
    rw [colourSet_neg, colourSet_neg, show -(1 : SignType) = -1 from rfl,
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
    · -- both sign classes are in play, and they are disjoint
      have hnonempty : (allCol x).Nonempty := colourSet_union_nonempty col (by omega)
      have hmem : mc x ∈ allCol x := sup_id_mem hnonempty
      rw [hmcneg x, colourSet_neg, show -(1 : SignType) = -1 from rfl]
      rw [hallCol, Finset.mem_union] at hmem
      by_cases h1 : mc x ∈ colourSet r col x 1
      · rw [decide_eq_true h1, Bool.not_true, decide_eq_false]
        exact Finset.disjoint_left.1 (hdisj x) h1
      · rw [decide_eq_false h1, Bool.not_false, decide_eq_true]
        exact hmem.resolve_left h1
  -- Tucker
  obtain ⟨x, y, hx, hy, hnest, hmageq, hsgnne⟩ :=
    octahedral_tucker' (by omega) mag sgn hpos hlt hmagneg hsgnneg
  simp only [hmagd] at hmageq
  by_cases hcx : blocks (seq x) n ≤ 2 * r - 2 <;> by_cases hcy : blocks (seq y) n ≤ 2 * r - 2
  · -- both labels are block counts: equal counts force equal first signs
    rw [ite_eq_left hcx, ite_eq_left hcy] at hmageq
    refine hsgnne ?_
    simp only [hsgnd]
    rw [ite_eq_left hcx, ite_eq_left hcy,
      firstSign_eq_of_blocks_eq (contained_of_nested hnest) n hmageq
        (firstSign_ne_zero_of_ne_zero hx)]
  · rw [ite_eq_left hcx, ite_eq_right hcy] at hmageq
    have := hmcle y
    omega
  · rw [ite_eq_right hcx, ite_eq_left hcy] at hmageq
    have := hmcle x
    omega
  · -- both labels are colours: the two sign classes realise a common colour
    rw [ite_eq_right hcx, ite_eq_right hcy] at hmageq
    have hmceq : mc x = mc y := by omega
    have hxne : (allCol x).Nonempty := colourSet_union_nonempty col (by omega)
    have hyne : (allCol y).Nonempty := colourSet_union_nonempty col (by omega)
    have hxmem : mc x ∈ allCol x := sup_id_mem hxne
    have hymem : mc y ∈ allCol y := sup_id_mem hyne
    rw [hallCol, Finset.mem_union] at hxmem hymem
    have hsx : sgn x = decide (mc x ∈ colourSet r col x 1) := by
      simp only [hsgnd]; rw [ite_eq_right hcx]
    have hsy : sgn y = decide (mc y ∈ colourSet r col y 1) := by
      simp only [hsgnd]; rw [ite_eq_right hcy]
    -- a colour realised by the `+` class of one and the `-` class of the other
    have key : ∀ (u v : Fin n → SignType) (s : SignType), s ≠ 0 → Nested u v →
        ∀ c : ℕ, c ∈ colourSet r col u s → c ∈ colourSet r col v (-s) → False := by
      intro u v s hs huv c hcu hcv
      rw [mem_colourSet] at hcu hcv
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
    by_cases h1 : mc x ∈ colourSet r col x 1
    · have h2 : mc y ∉ colourSet r col y 1 := by
        intro hc
        exact hsgnne (by rw [hsx, hsy, decide_eq_true h1, decide_eq_true hc])
      have h3 : mc y ∈ colourSet r col y (-1) := hymem.resolve_left h2
      exact key x y 1 (by decide) hnest (mc x) h1 (by rw [hmceq]; exact h3)
    · have h2 : mc y ∈ colourSet r col y 1 := by
        by_contra hc
        exact hsgnne (by rw [hsx, hsy, decide_eq_false h1, decide_eq_false hc])
      have h3 : mc x ∈ colourSet r col x (-1) := hxmem.resolve_left h1
      refine key x y (-1) (by decide) hnest (mc x) h3 ?_
      rw [show - -(1 : SignType) = 1 from rfl, hmceq]
      exact h2

/-- **The almost-stable Kneser theorem** (`p = 2` case of Meunier's theorem; the Lovász–Kneser
bound for the *almost stable* sets).  Any colouring of the almost-stable `r`-subsets of
`{0,…,n-1}` — those containing no two consecutive integers — by `n - 2r + 1` colours has two
*disjoint* such sets of the same colour.  Equivalently `χ(KG(n,r)_{~stab}) ≥ n - 2r + 2`.

Not vacuous: `2r ≤ n` and `1 ≤ r` give `n ≥ 2`, the palette `Fin (n - 2r + 1)` is nonempty, and
the two sets produced are disjoint and nonempty, hence distinct, so they form an edge.  For `n = 2`,
`r = 1` it says that a `1`-colouring of `{{0},{1}}` has a monochromatic disjoint pair, which it
does. -/
theorem almostStable_kneser_lower_bound {n r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n)
    (col : Finset ℕ → Fin (n - 2 * r + 1)) :
    ∃ S T : Finset ℕ, S ⊆ Finset.range n ∧ AlmostStable S ∧ S.card = r ∧
      T ⊆ Finset.range n ∧ AlmostStable T ∧ T.card = r ∧ Disjoint S T ∧ col S = col T := by
  by_contra hcon
  refine no_proper_almostStable_colouring hr h2r (fun S => (col S).val)
    (fun S => Nat.lt_succ_iff.1 (col S).isLt) ?_
  intro S T hS hT hSst hTst hScard hTcard hdisj hcolval
  exact hcon ⟨S, T, hS, hSst, hScard, hT, hTst, hTcard, hdisj, Fin.val_injective hcolval⟩

/-! ### The examples quoted in the module docstring -/

/-- `alt(+,-,0,0,+) = 3 = 2r - 1` for `r = 2`, but its sign classes are `{0,4}` and `{1}`, and
`{0,4}` is *not* stable in the `5`-cycle (`4 + 1 = 0`).  So `alt ≥ 2r - 1` does not produce a
cyclically stable `r`-set. -/
example : blocks (seq (![1, -1, 0, 0, 1] : Fin 5 → SignType)) 5 = 3 := by decide

example : signSet (![1, -1, 0, 0, 1] : Fin 5 → SignType) 1 = {0, 4} := by decide

example : signSet (![1, -1, 0, 0, 1] : Fin 5 → SignType) (-1) = {1} := by decide

/-- ... and the levels `2r - 2` and `2r - 1` cannot be merged, because these two nested vectors
have alternation numbers `2` and `3` and *opposite* first signs. -/
example : Nested (![0, -1, 0, 0, 1] : Fin 5 → SignType) (![1, -1, 0, 0, 1] : Fin 5 → SignType) := by
  decide

example : blocks (seq (![0, -1, 0, 0, 1] : Fin 5 → SignType)) 5 = 2 := by decide

example : firstSign (seq (![0, -1, 0, 0, 1] : Fin 5 → SignType)) 5 = -1 := by decide

example : firstSign (seq (![1, -1, 0, 0, 1] : Fin 5 → SignType)) 5 = 1 := by decide


end Hardness.DRS
