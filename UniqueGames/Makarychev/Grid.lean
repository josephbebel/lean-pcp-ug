import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting points of an arithmetic grid inside an interval

The ball-cutting rounding of Makarychev–Makarychev (*How to Play Unique Games on Expanders*) draws
a threshold `t` uniformly from `[0, ‖uᵢ‖²]` and a radius `r` uniformly from `[R, 2R]`.
`UniqueGames.Makarychev.Sampling` replaces those two continuous choices by uniform choices from the
arithmetic grids

`t ∈ {(j+1)·‖uᵢ‖²/M : j < M}`,  `r ∈ {R + (l+1)·R/M : l < M}`,

which keeps the whole analysis a finite average, at the cost of an `O(1/M)` error in every
estimate.  This file contains the three counting facts that produce those errors: writing
`s` for the grid spacing, the number of grid points `(j+1)·s` inside an interval is at most its
length over `s`, plus one, and at least its length over `s`, minus one.

All three are stated for an arbitrary predicate `P` that is implied by (for the lower bound) or
implies (for the upper bounds) membership in the interval, which is how they are applied.
-/

namespace UniqueGames.Makarychev

open Finset

/-- If every `j` satisfying `P` has `(j+1)·s ≤ y`, then `Fin.val` injects the filter into
`Finset.range ⌊y/s⌋₊`, so the filter has at most `⌊y/s⌋₊` elements. -/
private lemma card_filter_le_floor {M : ℕ} {s y : ℝ} (hs : 0 < s)
    {P : Fin M → Prop} [DecidablePred P] (hP : ∀ j, P j → ((j : ℝ) + 1) * s ≤ y) :
    ((univ : Finset (Fin M)).filter P).card ≤ ⌊y / s⌋₊ := by
  classical
  have h : ((univ : Finset (Fin M)).filter P).card ≤ (Finset.range ⌊y / s⌋₊).card := by
    refine Finset.card_le_card_of_injOn (fun j => (j : ℕ)) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have h1 : ((j : ℝ) + 1) ≤ y / s := (le_div_iff₀ hs).2 (hP j hj)
      have h2 : (j : ℕ) + 1 ≤ ⌊y / s⌋₊ := Nat.le_floor (by push_cast; exact h1)
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro a _ b _ hab
      exact Fin.val_injective hab
  simpa using h

/-- **Grid points below a bound.**  If every `j` satisfying `P` has `(j+1)·s ≤ y`, then the total
mass `s·#{j : P j}` is at most `y`, and it is also at most the whole grid's mass `s·M`. -/
theorem grid_card_le_of_le {M : ℕ} {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y)
    {P : Fin M → Prop} [DecidablePred P] (hP : ∀ j, P j → ((j : ℝ) + 1) * s ≤ y) :
    s * (((univ : Finset (Fin M)).filter P).card : ℝ) ≤ min y (s * M) := by
  classical
  refine le_min ?_ ?_
  · have h1 : ((univ : Finset (Fin M)).filter P).card ≤ ⌊y / s⌋₊ := card_filter_le_floor hs hP
    have h2 : ((((univ : Finset (Fin M)).filter P).card : ℝ)) ≤ y / s := by
      calc ((((univ : Finset (Fin M)).filter P).card : ℝ)) ≤ (⌊y / s⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ y / s := Nat.floor_le (div_nonneg hy hs.le)
    have h3 : s * ((((univ : Finset (Fin M)).filter P).card : ℝ)) ≤ s * (y / s) :=
      mul_le_mul_of_nonneg_left h2 hs.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hs)] at h3
  · have h1 : ((univ : Finset (Fin M)).filter P).card ≤ M := by
      simpa using Finset.card_filter_le (univ : Finset (Fin M)) P
    have h2 : ((((univ : Finset (Fin M)).filter P).card : ℝ)) ≤ (M : ℝ) := by exact_mod_cast h1
    exact mul_le_mul_of_nonneg_left h2 hs.le

/-- **Grid points inside an interval.**  If every `j` satisfying `P` has `(j+1)·s ∈ [x, y]`, the
mass `s·#{j : P j}` exceeds the length of the interval by at most one grid step. -/
theorem grid_card_le {M : ℕ} {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    {P : Fin M → Prop} [DecidablePred P]
    (hP : ∀ j, P j → x ≤ ((j : ℝ) + 1) * s ∧ ((j : ℝ) + 1) * s ≤ y) :
    s * (((univ : Finset (Fin M)).filter P).card : ℝ) ≤ max 0 (y - x) + s := by
  classical
  rcases Finset.eq_empty_or_nonempty ((univ : Finset (Fin M)).filter P) with he | ⟨j₀, hj₀⟩
  · rw [he]
    have hmax : (0 : ℝ) ≤ max 0 (y - x) := le_max_left _ _
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
    obtain ⟨hx0, hy0⟩ := hP j₀ hj₀
    have hxy : x ≤ y := hx0.trans hy0
    have hy : 0 ≤ y := hx.trans hxy
    have hys : 0 ≤ y / s := div_nonneg hy hs.le
    -- the filter injects into `Icc ⌈x/s⌉₊ ⌊y/s⌋₊` via `j ↦ j + 1`
    have hinj : ((univ : Finset (Fin M)).filter P).card ≤
        (Finset.Icc ⌈x / s⌉₊ ⌊y / s⌋₊).card := by
      refine Finset.card_le_card_of_injOn (fun j => (j : ℕ) + 1) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨h1, h2⟩ := hP j hj
        simp only [Finset.mem_coe, Finset.mem_Icc]
        refine ⟨Nat.ceil_le.2 ?_, Nat.le_floor ?_⟩
        · push_cast
          rw [div_le_iff₀ hs]
          linarith
        · push_cast
          rw [le_div_iff₀ hs]
          linarith
      · intro a _ b _ hab
        simp only at hab
        exact Fin.val_injective (by omega)
    -- the endpoints of that `Icc` are ordered, since the filter is nonempty
    have ha : ⌈x / s⌉₊ ≤ (j₀ : ℕ) + 1 := Nat.ceil_le.2 (by push_cast; rw [div_le_iff₀ hs]; linarith)
    have hb : (j₀ : ℕ) + 1 ≤ ⌊y / s⌋₊ := Nat.le_floor (by push_cast; rw [le_div_iff₀ hs]; linarith)
    have hab : ⌈x / s⌉₊ ≤ ⌊y / s⌋₊ := ha.trans hb
    have hcard : ((((univ : Finset (Fin M)).filter P).card : ℝ)) ≤
        (⌊y / s⌋₊ : ℝ) + 1 - (⌈x / s⌉₊ : ℝ) := by
      rw [Nat.card_Icc] at hinj
      have h : ((((univ : Finset (Fin M)).filter P).card : ℝ)) ≤
          ((⌊y / s⌋₊ + 1 - ⌈x / s⌉₊ : ℕ) : ℝ) := by exact_mod_cast hinj
      rw [Nat.cast_sub (by omega)] at h
      push_cast at h
      linarith
    have hfl : (⌊y / s⌋₊ : ℝ) ≤ y / s := Nat.floor_le hys
    have hcl : x / s ≤ (⌈x / s⌉₊ : ℝ) := Nat.le_ceil _
    have hfinal : ((((univ : Finset (Fin M)).filter P).card : ℝ)) ≤ (y - x) / s + 1 := by
      have hsplit : (y - x) / s = y / s - x / s := by ring
      linarith
    have hmul : s * ((((univ : Finset (Fin M)).filter P).card : ℝ)) ≤ s * ((y - x) / s + 1) :=
      mul_le_mul_of_nonneg_left hfinal hs.le
    have hval : s * ((y - x) / s + 1) = (y - x) + s := by field_simp
    have hmax : y - x ≤ max 0 (y - x) := le_max_right _ _
    linarith

/-- **Grid points below a bound, from below.**  If every `j` with `(j+1)·s ≤ y` satisfies `P`,
then `s·#{j : P j}` falls short of `min(y, s·M)` by at most one grid step. -/
theorem le_grid_card {M : ℕ} {s y : ℝ} (hs : 0 < s)
    {P : Fin M → Prop} [DecidablePred P] (hP : ∀ j : Fin M, ((j : ℝ) + 1) * s ≤ y → P j) :
    min y (s * M) - s ≤ s * (((univ : Finset (Fin M)).filter P).card : ℝ) := by
  classical
  rcases le_or_gt (s * M) y with hcase | hcase
  · -- the whole grid lies below `y`, so the filter is everything
    have hall : (univ : Finset (Fin M)).filter P = univ := by
      refine Finset.filter_true_of_mem ?_
      intro j _
      refine hP j ?_
      have hj : ((j : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
        have := j.isLt
        exact_mod_cast this
      calc ((j : ℝ) + 1) * s ≤ (M : ℝ) * s := by nlinarith
        _ = s * M := by ring
        _ ≤ y := hcase
    rw [hall]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hmin : min y (s * M) ≤ s * M := min_le_right _ _
    linarith
  · rcases lt_or_ge y 0 with hy | hy
    · -- `y` is negative: the right-hand side is nonnegative and the left-hand side is not
      have h0 : (0 : ℝ) ≤ s * ((((univ : Finset (Fin M)).filter P).card : ℝ)) := by positivity
      have hmin : min y (s * M) ≤ y := min_le_left _ _
      linarith
    · -- `⌊y/s⌋₊` grid points fit below `y`, and all of them satisfy `P`
      have hys : 0 ≤ y / s := div_nonneg hy hs.le
      have hnM : ⌊y / s⌋₊ ≤ M := by
        have hlt : y / s < (M : ℝ) := by rw [div_lt_iff₀ hs]; linarith
        exact le_of_lt ((Nat.floor_lt hys).2 hlt)
      have hsub : Finset.range ⌊y / s⌋₊ ⊆
          ((univ : Finset (Fin M)).filter P).image (fun j : Fin M => (j : ℕ)) := by
        intro m hm
        simp only [Finset.mem_range] at hm
        have hmM : m < M := lt_of_lt_of_le hm hnM
        refine Finset.mem_image.2 ⟨⟨m, hmM⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine hP _ ?_
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ y / s := (Nat.le_floor_iff hys).1 (by omega)
        have h2 : (((⟨m, hmM⟩ : Fin M) : ℝ) + 1) ≤ y / s := by push_cast at h1 ⊢; linarith
        have h3 : (((⟨m, hmM⟩ : Fin M) : ℝ) + 1) * s ≤ (y / s) * s :=
          mul_le_mul_of_nonneg_right h2 hs.le
        rwa [div_mul_cancel₀ _ (ne_of_gt hs)] at h3
      have hcard : ⌊y / s⌋₊ ≤ ((univ : Finset (Fin M)).filter P).card := by
        calc ⌊y / s⌋₊ = (Finset.range ⌊y / s⌋₊).card := (Finset.card_range _).symm
          _ ≤ (((univ : Finset (Fin M)).filter P).image (fun j : Fin M => (j : ℕ))).card :=
              Finset.card_le_card hsub
          _ ≤ ((univ : Finset (Fin M)).filter P).card := Finset.card_image_le
      have hncast : (⌊y / s⌋₊ : ℝ) ≤ ((((univ : Finset (Fin M)).filter P).card : ℝ)) := by
        exact_mod_cast hcard
      have hlt : y / s < (⌊y / s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hy' : y < ((⌊y / s⌋₊ : ℝ) + 1) * s := by
        rw [div_lt_iff₀ hs] at hlt
        linarith
      have hmul : s * (⌊y / s⌋₊ : ℝ) ≤ s * ((((univ : Finset (Fin M)).filter P).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hncast hs.le
      have hmin : min y (s * M) ≤ y := min_le_left _ _
      nlinarith

end UniqueGames.Makarychev
