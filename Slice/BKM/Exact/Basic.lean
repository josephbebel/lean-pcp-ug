import UniqueGames.RichGames.Counting
import Probability.Average.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# BKM balanced multislice: core definitions

The exact results of `Slice.BKM.Exact` on the BKM no-self-loop walk follow the unpublished notes
*BKM Balanced Multislice: Exact ADFS/Cameron–Ku Theorem and Robust Gap Program* and their
appendix on the polynomial spectral gap; theorem numbers in this component refer to those notes.

This file defines the ambient combinatorics: the balanced 3-color multislice `V_n`, the BKM
adjacency relation, the normalized adjacency operator `T`, the coordinate swap and the disjoint
double-transposition second derivative used in the trade/padding argument and in the
polynomial-gap appendix, and the
coordinatewise third-color completion. The triangle identities, independent-set bounds, kernel
characterization and spectral estimates are in `Slice.BKM.Exact.Triangle`,
`Slice.BKM.Exact.IndependentSets`, `Slice.BKM.Exact.KernelIsolation` and
`Slice.BKM.Exact.SpectralGap`.

The 3-color alphabet `{0,1,2}` is encoded as `ZMod 3`, and the word space and multiplicity
classes are those of the rich 2-to-1 games development:

* `UniqueGames.LongCodePoint 3 N := Fin N → ZMod 3`;
* `UniqueGames.RichGames.symbolCount`, `UniqueGames.RichGames.symbolClass`,
  `UniqueGames.RichGames.mem_symbolClass`.
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators

noncomputable section

/-- The ambient word length for parameter `n`, i.e. `N = 6n`. -/
abbrev wordLen (n : ℕ) : ℕ := 6 * n

/-- `V_n`, the balanced 3-color multislice: words of length `6n` over `{0,1,2}` (encoded as
`ZMod 3`) using every color exactly `2n` times, as the multiplicity class
`UniqueGames.RichGames.symbolClass`. -/
def multislice (n : ℕ) : Finset (LongCodePoint 3 (wordLen n)) :=
  symbolClass 3 (wordLen n) (fun _ => 2 * n)

@[simp] theorem mem_multislice {n : ℕ} {x : LongCodePoint 3 (wordLen n)} :
    x ∈ multislice n ↔ ∀ s : ZMod 3, symbolCount x s = 2 * n :=
  mem_symbolClass

/-- The number of coordinates where `x` carries color `a` and `y` carries color `b`. -/
def pairCount {N : ℕ} (x y : LongCodePoint 3 N) (a b : ZMod 3) : ℕ :=
  (Finset.univ.filter fun i : Fin N => x i = a ∧ y i = b).card

/-- `pairCount` swaps its color arguments when its word arguments are swapped. -/
theorem pairCount_comm {N : ℕ} (x y : LongCodePoint 3 N) (a b : ZMod 3) :
    pairCount y x a b = pairCount x y b a := by
  unfold pairCount
  congr 1
  ext i
  simp [and_comm]

/-- **BKM no-self-loop adjacency.** `x ~ y` iff, for every ordered pair of distinct colors
`a ≠ b`, exactly `n` coordinates carry `x_i = a, y_i = b`. This is stated on the ambient word
space (no membership in `multislice n` is assumed): the six off-diagonal counts already sum to
`6n = N`, which forces every diagonal count to vanish (so `y_i ≠ x_i` everywhere) and, in turn,
forces both `x` and `y` into `multislice n`; see `isBkmAdj_mem_multislice_left` / `_right`
below. -/
def IsBkmAdj {n : ℕ} (x y : LongCodePoint 3 (wordLen n)) : Prop :=
  ∀ a b : ZMod 3, a ≠ b → pairCount x y a b = n

/-- `IsBkmAdj` is symmetric: relabeling the ordered color pair `(a,b) ↦ (b,a)` turns an
`x ~ y` witness into a `y ~ x` witness. -/
theorem isBkmAdj_comm {n : ℕ} {x y : LongCodePoint 3 (wordLen n)} :
    IsBkmAdj x y ↔ IsBkmAdj y x := by
  constructor
  · intro h a b hab
    rw [pairCount_comm]
    exact h b a hab.symm
  · intro h a b hab
    rw [pairCount_comm]
    exact h b a hab.symm

/-- Double-counting fibering: for a fixed left color `b`, summing `pairCount x y b c` over the
right color `c` recovers the ordinary symbol count of `x` at `b`. -/
theorem sum_pairCount_fixed_left {n : ℕ} (x y : LongCodePoint 3 (wordLen n)) (b : ZMod 3) :
    ∑ c : ZMod 3, pairCount x y b c = symbolCount x b := by
  classical
  have e1 : symbolCount x b
      = (Finset.univ.filter fun i : Fin (wordLen n) => x i = b).card := rfl
  rw [e1, Finset.card_eq_sum_card_fiberwise (f := y) (t := (Finset.univ : Finset (ZMod 3)))
      (fun i _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pairCount, Finset.filter_filter]

/-- Both colors summed: the full `9`-cell double sum of `pairCount x y` totals the word length. -/
theorem sum_sum_pairCount {n : ℕ} (x y : LongCodePoint 3 (wordLen n)) :
    ∑ b : ZMod 3, ∑ c : ZMod 3, pairCount x y b c = wordLen n := by
  calc ∑ b : ZMod 3, ∑ c : ZMod 3, pairCount x y b c
      = ∑ b : ZMod 3, symbolCount x b :=
        Finset.sum_congr rfl fun b _ => sum_pairCount_fixed_left x y b
    _ = wordLen n := sum_symbolCount x

/-- For any BKM-adjacent `x, y`, the diagonal `pairCount` values sum to `0`. -/
theorem sum_pairCount_diag_eq_zero {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) : ∑ b : ZMod 3, pairCount x y b b = 0 := by
  classical
  have hu : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
  have hsplit : ∀ b : ZMod 3, ∑ c : ZMod 3, pairCount x y b c
      = pairCount x y b b + 2 * n := by
    intro b
    have hcarderase : ((Finset.univ : Finset (ZMod 3)).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), hu]
    have hconst : ∀ c ∈ (Finset.univ : Finset (ZMod 3)).erase b, pairCount x y b c = n := by
      intro c hc
      exact hxy b c (fun h => (Finset.mem_erase.1 hc).1 h.symm)
    rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod 3)) (pairCount x y b)
        (Finset.mem_univ b)]
    congr 1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcarderase, smul_eq_mul]
  have hstep : ∑ b : ZMod 3, (pairCount x y b b + 2 * n) = wordLen n :=
    (Finset.sum_congr rfl fun b _ => (hsplit b).symm).trans (sum_sum_pairCount x y)
  rw [Finset.sum_add_distrib, Finset.sum_const, hu, smul_eq_mul] at hstep
  simp only [wordLen] at hstep
  omega

/-- Every diagonal count vanishes: the six off-diagonal counts exhaust the `6n` coordinates. -/
theorem isBkmAdj_pairCount_diag_eq_zero {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) (a : ZMod 3) : pairCount x y a a = 0 := by
  have h := sum_pairCount_diag_eq_zero hxy
  have hnonneg : ∀ b ∈ (Finset.univ : Finset (ZMod 3)), 0 ≤ pairCount x y b b := by
    intro b _; exact Nat.zero_le _
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h a (Finset.mem_univ a)

theorem isBkmAdj_ne_coord {n : ℕ} {x y : LongCodePoint 3 (wordLen n)} (hxy : IsBkmAdj x y)
    (i : Fin (wordLen n)) : x i ≠ y i := by
  intro h
  have hz := isBkmAdj_pairCount_diag_eq_zero hxy (x i)
  have hmem : i ∈ (Finset.univ.filter fun i' : Fin (wordLen n) => x i' = x i ∧ y i' = x i) := by
    simp [h]
  have hpos : 0 < pairCount x y (x i) (x i) := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

/-- Adjacency forces the left word into the multislice because its diagonal pair counts vanish. -/
theorem isBkmAdj_mem_multislice_left {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) : x ∈ multislice n := by
  rw [mem_multislice]
  intro s
  rw [← sum_pairCount_fixed_left x y s]
  classical
  have hu : (Finset.univ : Finset (ZMod 3)).card = 3 := by decide
  have hcarderase : ((Finset.univ : Finset (ZMod 3)).erase s).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), hu]
  have hconst : ∀ c ∈ (Finset.univ : Finset (ZMod 3)).erase s, pairCount x y s c = n := by
    intro c hc
    exact hxy s c (fun h => (Finset.mem_erase.1 hc).1 h.symm)
  have hsplit : ∑ c : ZMod 3, pairCount x y s c = pairCount x y s s + 2 * n := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod 3)) (pairCount x y s)
        (Finset.mem_univ s)]
    congr 1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcarderase, smul_eq_mul]
  rw [hsplit, isBkmAdj_pairCount_diag_eq_zero hxy s, zero_add]

theorem isBkmAdj_mem_multislice_right {n : ℕ} {x y : LongCodePoint 3 (wordLen n)}
    (hxy : IsBkmAdj x y) : y ∈ multislice n :=
  isBkmAdj_mem_multislice_left (isBkmAdj_comm.mp hxy)

/-- The BKM neighbors of `x`, as a `Finset`. -/
def neighbors (n : ℕ) (x : LongCodePoint 3 (wordLen n)) :
    Finset (LongCodePoint 3 (wordLen n)) := by
  classical
  exact Finset.univ.filter fun y => IsBkmAdj (n := n) x y

@[simp] theorem mem_neighbors {n : ℕ} {x y : LongCodePoint 3 (wordLen n)} :
    y ∈ neighbors n x ↔ IsBkmAdj x y := by
  classical
  simp [neighbors]

/-- **The normalized BKM adjacency operator** `T_n h (x) = avg_{y ~ x} h(y)`. -/
def T (n : ℕ) (h : LongCodePoint 3 (wordLen n) → ℝ) (x : LongCodePoint 3 (wordLen n)) : ℝ :=
  Probability.avgOn (neighbors n x) h

/-- The common BKM graph degree `d = C(2n,n)^3` (every vertex of `V_n` has this many BKM
neighbors; see `card_neighbors_eq_degree`). -/
def degree (n : ℕ) : ℕ := (Nat.choose (2 * n) n) ^ 3

/-- **Coordinatewise third-color completion.** The unique element of `ZMod 3` distinct from both
`a` and `b` when `a ≠ b`; an unspecified (but still totally defined) value when `a = b`.  Uses
that `0 + 1 + 2 = 0` in `ZMod 3`, so the third color is `-(a+b)`. -/
def thirdColor (a b : ZMod 3) : ZMod 3 := -(a + b)

theorem thirdColor_comm (a b : ZMod 3) : thirdColor a b = thirdColor b a := by
  unfold thirdColor; ring

theorem thirdColor_ne_left : ∀ a b : ZMod 3, a ≠ b → thirdColor a b ≠ a := by decide

theorem thirdColor_ne_right : ∀ a b : ZMod 3, a ≠ b → thirdColor a b ≠ b := by decide

/-- The two colors `a ≠ b`, together with `thirdColor a b`, exhaust `ZMod 3`. -/
theorem thirdColor_eq_iff :
    ∀ a b c : ZMod 3, a ≠ b → (thirdColor a b = c ↔ c ≠ a ∧ c ≠ b) := by decide

/-- `thirdColor` is invertible in its second argument: `thirdColor a t = b ↔ t = thirdColor a b`.
Purely algebraic (`thirdColor a t = -(a+t)`), no side condition needed. -/
theorem thirdColor_eq_comm : ∀ a b t : ZMod 3, thirdColor a t = b ↔ t = thirdColor a b := by decide

/-- The word `x^{ij}` obtained from `x` by swapping the entries at coordinates `i` and `j`. -/
def swapCoords {N : ℕ} (i j : Fin N) (x : LongCodePoint 3 N) : LongCodePoint 3 N :=
  fun k => x (Equiv.swap i j k)

@[simp] theorem swapCoords_apply_left {N : ℕ} (i j : Fin N) (x : LongCodePoint 3 N) :
    swapCoords i j x i = x j := by
  simp [swapCoords]

@[simp] theorem swapCoords_apply_right {N : ℕ} (i j : Fin N) (x : LongCodePoint 3 N) :
    swapCoords i j x j = x i := by
  simp [swapCoords]

theorem swapCoords_swapCoords {N : ℕ} (i j : Fin N) (x : LongCodePoint 3 N) :
    swapCoords i j (swapCoords i j x) = x := by
  funext k
  simp [swapCoords, Equiv.swap_apply_self]

/-- **Disjoint double-transposition second derivative.** For two swaps `(i,j)` and `(k,l)`, this is
`h(x) - h(x^{ij}) - h(x^{kl}) + h(x^{ij,kl})`. -/
def disjointSecondDeriv {N : ℕ} (h : LongCodePoint 3 N → ℝ) (i j k l : Fin N)
    (x : LongCodePoint 3 N) : ℝ :=
  h x - h (swapCoords i j x) - h (swapCoords k l x) + h (swapCoords i j (swapCoords k l x))

end

end Slice.BKM.Exact
