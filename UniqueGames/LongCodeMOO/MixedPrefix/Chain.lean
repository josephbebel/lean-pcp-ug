import UniqueGames.LongCodeMOO.MixedPrefix.Blocks
import UniqueGames.LongCodeMOO.GaussianLastBlock.Core
import UniqueGames.LongCodeMOO.Smoothed.LastCoordBlock
import UniqueGames.LongCodeMOO.Gaussian.Polynomial

/-!
# The mixed discrete/Gaussian replacement chain

The replacement chain for the single-swap step of the Mossel–O'Donnell–Oleszkiewicz (MOO)
invariance proof. Both the smoothed low-degree discrete polynomial and the canonical Gaussian
polynomial decompose as their mean plus disjoint last-support blocks, indexed by the largest
support coordinate of each nonconstant Fourier frequency
(`longCodeSmoothedLowDegreePart_eq_mean_add_blocks`,
`longCodeCanonicalGaussianPoly_eq_mean_add_blocks`). The coordinate blocks `{α : α i ≠ 0}`
would not do: they overlap whenever a frequency has support of size greater than `1`.

The mixed polynomial `longCodeMixedPrefixPoly k` uses Gaussian blocks for coordinates `< k` and
discrete blocks for the others; it is the discrete polynomial at `k = 0`, the Gaussian one at
`k = R`, and consecutive terms differ by one block swap (`longCodeMixedPrefixPoly_succ_sub`).
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

lemma gaussianMean_const
    (n : ℕ) (c : ℝ) :
    Gaussian.gaussianMean n (fun _ : Fin n → ℝ => c) = c := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  simp

lemma longCodeSupport_nonempty_of_ne_zero
    {q R : ℕ} [NeZero q] {α : LongCodePoint q R} (hα : α ≠ 0) :
    (longCodeSupport (q := q) α).Nonempty := by
  classical
  by_contra hEmpty
  apply hα
  funext i
  by_cases hi : α i = 0
  · exact hi
  · exfalso
    exact hEmpty ⟨i, by simp [longCodeSupport, hi]⟩

/-- The largest coordinate in the support of a nonzero frequency `α`. -/
def longCodeLastSupport
    {q R : ℕ} [NeZero q] (α : LongCodePoint q R)
    (hα : α ≠ 0) : Fin R :=
  (longCodeSupport (q := q) α).max' (longCodeSupport_nonempty_of_ne_zero (q := q) hα)

lemma longCodeLastSupport_mem_support
    {q R : ℕ} [NeZero q] (α : LongCodePoint q R) (hα : α ≠ 0) :
    longCodeLastSupport (q := q) α hα ∈ longCodeSupport (q := q) α := by
  classical
  exact Finset.max'_mem _ _

lemma longCodeLastSupport_spec
    {q R : ℕ} [NeZero q] (α : LongCodePoint q R) (hα : α ≠ 0)
    (j : Fin R) (hj : α j ≠ 0) :
    j ≤ longCodeLastSupport (q := q) α hα := by
  classical
  have hjmem : j ∈ longCodeSupport (q := q) α := by
    simp [longCodeSupport, hj]
  exact Finset.le_max' _ _ hjmem

lemma longCodeLastCoordBlockPred_of_lastSupport
    {q R : ℕ} [NeZero q] (d : ℕ) {α : LongCodePoint q R}
    (hα : α ≠ 0) (hdeg : longCodeDegree (q := q) α ≤ d) :
    longCodeLastCoordBlockPred (q := q) d (longCodeLastSupport (q := q) α hα) α := by
  refine ⟨?_, hdeg, ?_⟩
  · have hmem := longCodeLastSupport_mem_support (q := q) α hα
    simpa [longCodeSupport] using (Finset.mem_filter.mp hmem).2
  · intro j hij
    by_contra hj
    have hle := longCodeLastSupport_spec (q := q) α hα j hj
    exact not_lt_of_ge hle hij

lemma longCodeLastCoordBlockPred_unique
    {q R : ℕ} [NeZero q] {d : ℕ} {α : LongCodePoint q R} {i j : Fin R}
    (hi : longCodeLastCoordBlockPred (q := q) d i α)
    (hj : longCodeLastCoordBlockPred (q := q) d j α) :
    i = j := by
  by_contra hne
  have hij_or_hji : i < j ∨ j < i := lt_or_gt_of_ne hne
  cases hij_or_hji with
  | inl hij =>
      have := hi.2.2 j hij
      exact hj.1 this
  | inr hji =>
      have := hj.2.2 i hji
      exact hi.1 this

lemma sum_indicator_longCodeLastCoordBlockPred_eq_one
    {q R : ℕ} [NeZero q] (d : ℕ) {α : LongCodePoint q R}
    (hα : α ≠ 0) (hdeg : longCodeDegree (q := q) α ≤ d) :
    ∑ i : Fin R, (if longCodeLastCoordBlockPred (q := q) d i α then (1 : ℂ) else 0) = 1 := by
  classical
  let i0 := longCodeLastSupport (q := q) α hα
  have hi0 : longCodeLastCoordBlockPred (q := q) d i0 α :=
    longCodeLastCoordBlockPred_of_lastSupport (q := q) d hα hdeg
  rw [Finset.sum_eq_single i0]
  · simp [hi0]
  · intro j hj hji
    by_cases hj' : longCodeLastCoordBlockPred (q := q) d j α
    · have : j = i0 := longCodeLastCoordBlockPred_unique (q := q) hj' hi0
      exact (hji this).elim
    · simp [hj']
  · simp [hi0]

/-- The nonconstant part of the smoothed low-degree polynomial of `h`:
`∑ (1 - γ)^|α| ĥ(α) χ_α` over the nonzero frequencies `α` of degree at most `d`. -/
def longCodeSmoothedLowDegreeNonconstantPartC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    LongCodeComplexFunc q R :=
  fun x =>
    Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d)
      (fun α =>
      ((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodeFourierCoeffReal (q := q) (R := R) h α *
          longCodeChar (q := q) α x)

/-- The nonconstant part of the canonical Gaussian polynomial: all its Hermite terms except the
constant term. -/
def longCodeCanonicalGaussianNonconstantPart
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ :=
  fun z =>
    Finset.sum (Finset.univ.erase none)
      (fun u =>
      longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h u *
        hermiteNormalizedMulti (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u) z)

theorem sum_longCodeLowDegreeLastCoordBlockC_eq_smoothedNonconstant
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    ∑ i : Fin R, longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x =
      longCodeSmoothedLowDegreeNonconstantPartC (q := q) (R := R) γ d h x := by
  unfold longCodeSmoothedLowDegreeLastCoordBlockC
  rw [show ∑ i : Fin R,
      longCodeNoiseC (q := q) (R := R) (1 - γ)
        (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) x
        =
      ∑ i : Fin R,
        ∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R)
            (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
            ((↑(1 - γ) ^ longCodeDegree (q := q) α) * longCodeChar (q := q) α x) by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [longCodeNoiseC_fourierExpansion]]
  unfold longCodeSmoothedLowDegreeNonconstantPartC
  calc
    ∑ i : Fin R,
        ∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R)
            (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
            (↑(1 - γ) ^ longCodeDegree (q := q) α * longCodeChar (q := q) α x)
      =
        ∑ α : LongCodePoint q R,
          ∑ i : Fin R,
            longCodeFourierCoeff (q := q) (R := R)
              (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
              (↑(1 - γ) ^ longCodeDegree (q := q) α * longCodeChar (q := q) α x) := by
          rw [Finset.sum_comm]
    _ =
        ∑ α : LongCodePoint q R,
          if α ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
            ((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeFourierCoeffReal (q := q) (R := R) h α *
              longCodeChar (q := q) α x
          else 0 := by
          refine Finset.sum_congr rfl ?_
          intro α hα
          have hsum :
              ∑ i : Fin R,
                longCodeFourierCoeff (q := q) (R := R)
                  (longCodeLowDegreeLastCoordBlockC
                    (q := q) (R := R) d i (longCodeComplexify h)) α =
                if α ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
                  longCodeFourierCoeffReal (q := q) (R := R) h α
                else 0 := by
            by_cases hα0 : α = 0
            · subst hα0
              have hzero :
                  ∑ i : Fin R,
                    longCodeFourierCoeff (q := q) (R := R)
                      (longCodeLowDegreeLastCoordBlockC
                        (q := q) (R := R) d i (longCodeComplexify h)) 0 = (0 : ℂ) := by
                refine Finset.sum_eq_zero ?_
                intro i hi
                have hnot : ¬ longCodeLastCoordBlockPred (q := q) d i (0 : LongCodePoint q R) := by
                  intro hp
                  exact hp.1 rfl
                rw [longCodeFourierCoeff_lowDegreeLastCoordBlockC]
                simp [hnot]
              simpa using hzero
            · by_cases hdeg : longCodeDegree (q := q) α ≤ d
              · calc
                  ∑ i : Fin R,
                      longCodeFourierCoeff (q := q) (R := R)
                        (longCodeLowDegreeLastCoordBlockC
                          (q := q) (R := R) d i (longCodeComplexify h)) α
                    =
                      ∑ i : Fin R,
                        if longCodeLastCoordBlockPred (q := q) d i α then
                          longCodeFourierCoeffReal (q := q) (R := R) h α
                        else 0 := by
                          refine Finset.sum_congr rfl ?_
                          intro i hi
                          rw [longCodeFourierCoeff_lowDegreeLastCoordBlockC]
                  _ =
                      (∑ i : Fin R,
                        if longCodeLastCoordBlockPred (q := q) d i α then (1 : ℂ) else 0) *
                        longCodeFourierCoeffReal (q := q) (R := R) h α := by
                          have hfac :
                              ∑ i : Fin R,
                                  (if longCodeLastCoordBlockPred (q := q) d i α then
                                    longCodeFourierCoeffReal (q := q) (R := R) h α
                                  else 0)
                                =
                              ∑ i : Fin R,
                                  (if longCodeLastCoordBlockPred (q := q) d i α then (1 : ℂ) else 0) *
                                    longCodeFourierCoeffReal (q := q) (R := R) h α := by
                                refine Finset.sum_congr rfl ?_
                                intro i hi
                                by_cases hp : longCodeLastCoordBlockPred (q := q) d i α
                                · simp [hp]
                                · simp [hp]
                          rw [hfac]
                          symm
                          rw [Finset.sum_mul]
                  _ = longCodeFourierCoeffReal (q := q) (R := R) h α := by
                          rw [sum_indicator_longCodeLastCoordBlockPred_eq_one (q := q) d hα0 hdeg]
                          simp
                simp [hα0, hdeg]
              · simp [hdeg]
                refine Finset.sum_eq_zero ?_
                intro i hi
                have hnot : ¬ longCodeLastCoordBlockPred (q := q) d i α := by
                  intro hp
                  exact hdeg hp.2.1
                rw [longCodeFourierCoeff_lowDegreeLastCoordBlockC]
                simp [hnot]
          calc
            ∑ i : Fin R,
                longCodeFourierCoeff (q := q) (R := R)
                  (longCodeLowDegreeLastCoordBlockC
                    (q := q) (R := R) d i (longCodeComplexify h)) α *
                  (↑(1 - γ) ^ longCodeDegree (q := q) α * longCodeChar (q := q) α x)
              =
                (∑ i : Fin R,
                  longCodeFourierCoeff (q := q) (R := R)
                    (longCodeLowDegreeLastCoordBlockC
                      (q := q) (R := R) d i (longCodeComplexify h)) α) *
                  (↑(1 - γ) ^ longCodeDegree (q := q) α * longCodeChar (q := q) α x) := by
                    rw [← Finset.sum_mul]
            _ =
                (if α ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
                  longCodeFourierCoeffReal (q := q) (R := R) h α
                else 0) *
                  (↑(1 - γ) ^ longCodeDegree (q := q) α * longCodeChar (q := q) α x) := by
                    rw [hsum]
            _ =
                if α ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
                  ((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
                    longCodeFourierCoeffReal (q := q) (R := R) h α *
                    longCodeChar (q := q) α x
                else 0 := by
                  by_cases hmem : α ≠ 0 ∧ longCodeDegree (q := q) α ≤ d
                  · simp [hmem]
                    ring
                  · simp [hmem]
    _ =
        Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun α =>
          ((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeFourierCoeffReal (q := q) (R := R) h α *
            longCodeChar (q := q) α x) := by
          simp [longCodeLowDegreeNonzeroFinset, Finset.sum_filter]

theorem sum_longCodeCanonicalGaussianLastCoordBlock_eq_nonconstant
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    ∑ i : Fin R, longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z =
      longCodeCanonicalGaussianNonconstantPart (q := q) (R := R) d h z := by
  calc
    ∑ i : Fin R, longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
      =
        ∑ i : Fin R,
          ∑ u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d),
            if match u with
              | none => False
              | some v => longCodeLastCoordBlockPred (q := q) d i (v.1.1.1 : LongCodePoint q R) then
              longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h u *
                hermiteNormalizedMulti
                  (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u) z
            else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          unfold longCodeCanonicalGaussianLastCoordBlock
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro u hu
          rcases u with _ | v
          · simp
          · simp
    _ =
        ∑ u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d),
          ∑ i : Fin R,
            if match u with
              | none => False
              | some v => longCodeLastCoordBlockPred (q := q) d i (v.1.1.1 : LongCodePoint q R) then
              longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h u *
                hermiteNormalizedMulti
                  (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u) z
            else 0 := by
          rw [Finset.sum_comm]
    _ =
        ∑ u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d),
          match u with
          | none => 0
          | some v =>
              longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
                hermiteNormalizedMulti
                  (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)) z := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          rcases u with _ | v
          · simp
          · have hvmem : (v.1.1.1 : LongCodePoint q R) ∈
                longCodeLowDegreeNonzeroFinset (q := q) (R := R) d := v.1.1.2
            have hvne : (v.1.1.1 : LongCodePoint q R) ≠ 0 := by
              simpa [longCodeLowDegreeNonzeroFinset] using (Finset.mem_filter.mp hvmem).2.1
            have hdeg : longCodeDegree (q := q) (v.1.1.1 : LongCodePoint q R) ≤ d := by
              simpa [longCodeLowDegreeNonzeroFinset] using (Finset.mem_filter.mp hvmem).2.2
            have hfac :
                ∑ i : Fin R,
                    (if longCodeLastCoordBlockPred (q := q) d i (v.1.1.1 : LongCodePoint q R) then
                      longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
                        hermiteNormalizedMulti
                          (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                          (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)) z
                    else 0)
                  =
                ∑ i : Fin R,
                    (if longCodeLastCoordBlockPred (q := q) d i (v.1.1.1 : LongCodePoint q R) then (1 : ℝ) else 0) *
                      (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v) *
                        hermiteNormalizedMulti
                          (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
                          (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)) z) := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  by_cases hp : longCodeLastCoordBlockPred (q := q) d i (v.1.1.1 : LongCodePoint q R)
                  · simp [hp]
                  · simp [hp]
            rw [hfac]
            have honeR :
                ∑ i : Fin R,
                  (if longCodeLastCoordBlockPred (q := q) d i (v.1.1.1 : LongCodePoint q R) then (1 : ℝ) else 0) = 1 := by
              have honeC :
                  (((∑ i : Fin R,
                      (if longCodeLastCoordBlockPred (q := q) d i (v.1.1.1 : LongCodePoint q R) then (1 : ℝ) else 0)) : ℝ) : ℂ) = 1 := by
                simpa using sum_indicator_longCodeLastCoordBlockPred_eq_one (q := q) d hvne hdeg
              exact Complex.ofReal_injective honeC
            rw [← Finset.sum_mul, honeR]
            simp
    _ = longCodeCanonicalGaussianNonconstantPart (q := q) (R := R) d h z := by
        unfold longCodeCanonicalGaussianNonconstantPart
        simp

/-- The smoothed low-degree part of `h` is its mean plus the sum of the real parts of its
smoothed last-support blocks. -/
theorem longCodeSmoothedLowDegreePart_eq_mean_add_blocks
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x =
      longCodeMean h + Complex.re (∑ i : Fin R,
        longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x) := by
  have hsplit :
      longCodeNoiseC (q := q) (R := R) (1 - γ)
          (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x
        =
      (longCodeMean h : ℂ) +
        longCodeSmoothedLowDegreeNonconstantPartC (q := q) (R := R) γ d h x := by
    rw [longCodeNoiseC_fourierExpansion]
    have hcoeff :
        (∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R)
              (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) α *
            ((↑(1 - γ) ^ longCodeDegree (q := q) α) * longCodeChar (q := q) α x))
          =
        Finset.sum (Finset.univ.filter (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
          (fun α =>
            longCodeFourierCoeffReal (q := q) (R := R) h α *
              ((↑(1 - γ) ^ longCodeDegree (q := q) α) * longCodeChar (q := q) α x)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro α hα
      by_cases hdeg : longCodeDegree (q := q) α ≤ d
      · simp [hdeg, longCodeFourierCoeff_lowDegreePartC, longCodeFourierCoeffReal]
      · simp [hdeg, longCodeFourierCoeff_lowDegreePartC]
    rw [hcoeff]
    unfold longCodeSmoothedLowDegreeNonconstantPartC
    have hdeg0 : longCodeDegree (q := q) (0 : LongCodePoint q R) = 0 := by
      simp [longCodeDegree, longCodeSupport]
    have hsplit' :
        Finset.sum (Finset.univ.filter (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)) (fun α =>
          longCodeChar (q := q) α x *
            (longCodeFourierCoeffReal (q := q) (R := R) h α *
              (↑(1 - γ) ^ longCodeDegree (q := q) α)))
          =
        (longCodeMean h : ℂ) + Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun α =>
            longCodeChar (q := q) α x *
              (longCodeFourierCoeffReal (q := q) (R := R) h α *
                (↑(1 - γ) ^ longCodeDegree (q := q) α))) := by
      have hs :
          Finset.univ.filter (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d) \ {0}
            =
          longCodeLowDegreeNonzeroFinset (q := q) (R := R) d := by
        ext α
        simp [longCodeLowDegreeNonzeroFinset, and_comm]
      rw [Finset.sum_eq_sum_sdiff_singleton_add
        (s := Finset.univ.filter (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
        (i := 0)
        (by simp [hdeg0] : (0 : LongCodePoint q R) ∈
          Finset.univ.filter (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))]
      rw [hs]
      have hchar0 : longCodeChar (q := q) (0 : LongCodePoint q R) x = 1 := by
        simp [longCodeChar]
      simp [hchar0, longCodeFourierCoeffReal_zero_eq_mean, hdeg0, mul_comm, add_comm]
    simpa [longCodeSmoothedLowDegreeNonconstantPartC, mul_assoc, mul_left_comm, mul_comm] using hsplit'
  have hre := congrArg Complex.re hsplit
  have hsum :=
    sum_longCodeLowDegreeLastCoordBlockC_eq_smoothedNonconstant
      (q := q) (R := R) γ d h x
  simpa [longCodeSmoothedLowDegreePart, Complex.add_re, hsum] using hre

/-- The canonical Gaussian polynomial is the mean of `h` plus the sum of its Gaussian
last-support blocks. -/
theorem longCodeCanonicalGaussianPoly_eq_mean_add_blocks
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeCanonicalGaussianPoly (q := q) (R := R) d h z =
      longCodeMean h +
        ∑ i : Fin R, longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z := by
  have hsplit :
      longCodeCanonicalGaussianPoly (q := q) (R := R) d h z =
        longCodeMean h +
          longCodeCanonicalGaussianNonconstantPart (q := q) (R := R) d h z := by
    have hzero :
        hermiteNormalizedMulti
          (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (0 : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℕ) z = 1 := by
      simpa [hermiteNormalizedMulti] using
        (hermiteMulti_zero (n := longCodeCanonicalGaussianDim (q := q) (R := R) d) z)
    unfold longCodeCanonicalGaussianPoly mooFiniteHermiteSum longCodeCanonicalGaussianNonconstantPart
    rw [Finset.sum_eq_sum_sdiff_singleton_add
      (s := (Finset.univ :
        Finset (Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d))))
      (i := none)
      (by simp : none ∈ Finset.univ)]
    simp [longCodeCanonicalGaussianCoeffWithConst, longCodeCanonicalGaussianMultiIndex,
      hzero, add_comm]
  rw [hsplit]
  rw [← sum_longCodeCanonicalGaussianLastCoordBlock_eq_nonconstant (q := q) (R := R) d h z]

/-- Mixed discrete/Gaussian prefix polynomial: coordinates `< k` use the Gaussian last-support
blocks, and coordinates `>= k` use the smoothed discrete last-support blocks. -/
def longCodeMixedPrefixPoly
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  longCodeMean h +
    ∑ i : Fin R,
      if i.1 < k then
        longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z
      else
        Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)

@[simp] theorem longCodeMixedPrefixPoly_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeMixedPrefixPoly (q := q) (R := R) γ d h 0 x z =
      longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x := by
  rw [longCodeSmoothedLowDegreePart_eq_mean_add_blocks (q := q) (R := R) γ d h x]
  unfold longCodeMixedPrefixPoly
  simp

@[simp] theorem longCodeMixedPrefixPoly_all
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeMixedPrefixPoly (q := q) (R := R) γ d h R x z =
      longCodeCanonicalGaussianPoly (q := q) (R := R) d h z := by
  rw [longCodeCanonicalGaussianPoly_eq_mean_add_blocks (q := q) (R := R) d h z]
  unfold longCodeMixedPrefixPoly
  have hiR : ∀ i : Fin R, i.1 < R := fun i => i.2
  simp [hiR]

/-- Test-function average along the mixed discrete/Gaussian prefix chain. -/
def longCodeMixedPrefixTestAverage
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  Probability.avg fun x : LongCodePoint q R =>
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (fun z => Ψ (longCodeMixedPrefixPoly (q := q) (R := R) γ d h k x z))

@[simp] theorem longCodeMixedPrefixTestAverage_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) :
    longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ 0 =
      Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) := by
  unfold longCodeMixedPrefixTestAverage
  apply avg_congr
  intro x
  simp

@[simp] theorem longCodeMixedPrefixTestAverage_all
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) :
    longCodeMixedPrefixTestAverage (q := q) (R := R) γ d h Ψ R =
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z)) := by
  unfold longCodeMixedPrefixTestAverage
  have hconst :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z => Ψ (longCodeMixedPrefixPoly (q := q) (R := R) γ d h R x z))) =
      Probability.avg (fun _ : LongCodePoint q R =>
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z))) := by
    apply Probability.avg_eq_of_const
    intro x
    simp
  simp [avg_const] at hconst ⊢

/-- One step of the chain swaps one block: going from `k` to `k + 1` replaces the discrete
last-support block at `k` by the Gaussian last-support block at `k`. -/
theorem longCodeMixedPrefixPoly_succ_sub
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) :
    longCodeMixedPrefixPoly (q := q) (R := R) γ d h (k + 1) x z -
        longCodeMixedPrefixPoly (q := q) (R := R) γ d h k x z
      =
    longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z -
      Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d ⟨k, hk⟩ h x) := by
  unfold longCodeMixedPrefixPoly
  rw [Finset.sum_eq_sum_sdiff_singleton_add
    (s := (Finset.univ : Finset (Fin R))) (i := (⟨k, hk⟩ : Fin R))
    (by simp : (⟨k, hk⟩ : Fin R) ∈ Finset.univ)]
  rw [Finset.sum_eq_sum_sdiff_singleton_add
    (s := (Finset.univ : Finset (Fin R))) (i := (⟨k, hk⟩ : Fin R))
    (by simp : (⟨k, hk⟩ : Fin R) ∈ Finset.univ)]
  have hklt : (⟨k, hk⟩ : Fin R).1 < k + 1 := Nat.lt_succ_self k
  have hrest :
      Finset.sum ((Finset.univ : Finset (Fin R)).erase ⟨k, hk⟩) (fun x_1 =>
        if ↑x_1 < k + 1 then
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d x_1 h z
        else
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d x_1 h x))
      =
      Finset.sum ((Finset.univ : Finset (Fin R)).erase ⟨k, hk⟩) (fun x_1 =>
        if ↑x_1 < k then
          longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d x_1 h z
        else
          Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d x_1 h x)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hine : i ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp hi).1
    have hiff : i.1 < k + 1 ↔ i.1 < k := by
      constructor
      · intro hi1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with hlt | heq
        · exact hlt
        · exact False.elim (hine (Fin.ext heq))
      · intro hi1
        exact Nat.lt_succ_of_lt hi1
    by_cases hik : i.1 < k
    · simp [hiff, hik]
    · simp [hiff, hik]
  have hrest' :
      Finset.sum ((Finset.univ : Finset (Fin R)) \ {⟨k, hk⟩}) (fun x_1 =>
          if ↑x_1 < k + 1 then
            longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d x_1 h z
          else
            Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d x_1 h x))
        =
      Finset.sum ((Finset.univ : Finset (Fin R)) \ {⟨k, hk⟩}) (fun x_1 =>
          if ↑x_1 < k then
            longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d x_1 h z
          else
            Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d x_1 h x))
        := by
    simpa using hrest
  rw [hrest']
  simp [hklt]
  ring_nf

end

end
end UniqueGames
