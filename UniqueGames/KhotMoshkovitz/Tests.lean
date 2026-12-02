import UniqueGames.KhotMoshkovitz.BoundaryBound

/-!
# The three tests on the real code

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, §4 (low boundary test, Lemma 4.1),
§5 (constraint test, Lemmas 5.1–5.2), §6 (consistency test, Lemma 6.1).

Each test is a two-query test on `ℝⁿ` under the standard Gaussian measure, so its rejection
probability is `(1 − Stab_ρ(f))/2` for the appropriate correlation `ρ`: for a `±1`-valued `f`,
`E[f(x)f(y)] = 1 − 2·Pr[f(x) ≠ f(y)]`.  That lets the tests be phrased directly against
`gaussianNoiseStability`.  This file defines the low boundary test and proves Lemma 4.1; the
constraint tests are in the `UniqueGames.KhotMoshkovitz.Constraint` modules, and the two-block
consistency test with Lemma 6.1 (`lemma_6_1`) is in
`UniqueGames.KhotMoshkovitz.Consistency.AmbientRejection`.

## Low-boundary estimate

Lemma 4.1 is proved here (`lemma_4_1`, with the explicit universal constant `C = 24`) from the
one-dimensional reduction `gaussianNoiseStability_realCode` and the estimates of
`UniqueGames.KhotMoshkovitz.BoundaryBound`.  No Gaussian surface area is needed: the real
code is a function of the single linear form `∑ᵢ σ(i) xᵢ`, so the test collapses to a `1`-D
question about a `(1−α)`-correlated pair of `N(0,n)` variables.

The lattice estimate `gaussianReal_distInt_le_measure_le`
bounds the `N(0,v)`-measure of the `r`-neighbourhood of `ℤ` by `9r`, uniformly
in `v ≥ 1`. This supplies the one-dimensional estimate used in `lemma_4_1`.
-/

namespace UniqueGames.KhotMoshkovitz
open Gaussian

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The rejection probability of a two-query `ρ`-correlated test on a `±1`-valued `f`.

`Pr[f(x) ≠ f(y)] = (1 − E[f(x)f(y)])/2 = (1 − Stab_ρ(f))/2`. -/
def correlatedRejectProb (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  (1 - gaussianNoiseStability n ρ f) / 2

/-- The low boundary test with parameter `α` (§4).

Pick `x, w ∼ 𝒩ⁿ` independently, set `y = (1 − α)x + √(2α − α²)·w` (an `α`-perturbation of `x`,
i.e. a `(1 − α)`-correlated pair) and reject iff `f(x) ≠ f(y)`. -/
def lowBoundaryRejectProb (n : ℕ) (α : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  correlatedRejectProb n (1 - α) f

/-- Lemma 4.1 of Khot–Moshkovitz.

A real-code encoding of a `±1` assignment fails the low boundary test with probability
`O(√(αn))`.

The bound holds for every positive `α`; in particular it includes the full
correlated-Gaussian test range `0 < α ≤ 2`.

The paper's proof: the partition of `ℝⁿ` induced by `f` has Gaussian surface area `O(√n)`;
equivalently, `∑ᵢ σ(i)xᵢ` and `∑ᵢ σ(i)yᵢ` are spread over a band of width `Θ(√n)` and typically
differ by `O(√(αn))`, so they land in adjacent intervals with probability `O(√(αn))`.

The constant is universal: `O(·)` here ranges over `n`, `σ` and `α` together, so the
`∃ C` binds outside all of them.  The other order, `∀ n σ α, ∃ C, …`, would be
vacuous: a rejection probability is at most `1`, so `C := 1 / √(αn)` discharges it for each fixed
`n` and `α`. -/
theorem lemma_4_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : Fin n → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
        ∀ α : ℝ, 0 < α →
          lowBoundaryRejectProb n α (realCode σ) ≤ C * Real.sqrt (α * n) := by
  refine ⟨24, by norm_num, ?_⟩
  intro n σ hσ α hα0
  unfold lowBoundaryRejectProb correlatedRejectProb
  rw [gaussianNoiseStability_realCode n (1 - α) σ hσ]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [show ((0 : ℕ) : NNReal) = 0 by norm_num,
      ProbabilityTheory.gaussianReal_zero_var]
    simp [MeasureTheory.integral_dirac, interval]
  · exact oneDim_reject_le n hn hα0

/-- A one-function stand-in for the consistency test with parameter `δ` (§6).

This is not the paper's consistency test.  The paper's test involves two blocks `S, R` with
`|S ∩ R| ≈ (1−δ)n`, two different functions `f_S, f_R`, and coordinates drawn from the standard
Gaussian conditioned on lying inside (resp. outside) a small interval `I` of Gaussian measure
`δ`; it is `ambientConsistencyQueryLaw`, and Lemma 6.1 for it is `lemma_6_1` in
`UniqueGames.KhotMoshkovitz.Consistency.AmbientRejection`.  What is defined here is a
`(1−δ)`-correlated two-query test on a single `f`, i.e. the low boundary test with `α := δ`, so its
bound does not have the extra factor of `δ` of the paper's two-block consistency estimate. -/
def consistencyRejectProb (n : ℕ) (δ : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  correlatedRejectProb n (1 - δ) f

/-- The `O(√(δn))` bound for the one-function test `consistencyRejectProb`.

Since `consistencyRejectProb` is definitionally the low boundary test, this is a corollary of
`lemma_4_1`, with bound `O(√(δn))`, weaker than the paper's `O(δ√(δn))`.  It is not Lemma 6.1 of
the paper, which is `lemma_6_1`. -/
theorem consistencyRejectProb_realCode_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : Fin n → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          consistencyRejectProb n δ (realCode σ) ≤ C * Real.sqrt (δ * n) := by
  obtain ⟨C, hC, hbound⟩ := lemma_4_1
  exact ⟨C, hC, fun n σ hσ δ hδ0 _ => hbound n σ hσ δ hδ0⟩

end

end UniqueGames.KhotMoshkovitz
