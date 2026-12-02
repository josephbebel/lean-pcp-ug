import Slice.Agreement.Acceptance
import Slice.UniqueTester.Iteration.DensityIncrement
import Slice.Dictator.Extraction
import Slice.UniqueTester.Iteration.Glue
import Slice.Colex.Basic
import Slice.Walk
import Slice.BlockBump.AvgMinTail
open Finset

/-!
# Agreement and local decoding for the slice inner tester
-/

namespace Slice.UniqueTester

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/-- **Small Boundary Hypothesis (SBH).**

A structure encapsulating the conditions that enable dictator extraction:
- A left-compressed family U ⊆ Ω(n,r)
- Mean μ = μ(1_U) ≥ ε^{1/4} (heavy mass)
- Conductance Φ(U) ≤ ε^{1/4} (small boundary)

These conditions arise from the UST acceptance extraction (Part VII) and are
the input to the fiber analysis pipeline (Parts III-VI). -/
structure SmallBoundaryHyp (n r : ℕ) (ε : ℝ) where
  /-- The underlying family of r-subsets -/
  U : Finset (Slice n r)
  /-- U is left-compressed (closed under (i,j)-shifts for i < j) -/
  isLeftCompressed : Slice.LeftCompressed U
  /-- The mean μ = |U|/|Ω| satisfies μ ≥ ε^{1/4} -/
  mean_lower_bound : mean (indicator U) ≥ ε ^ (1/4 : ℝ)
  /-- The conductance Φ = E(1_U)/μ satisfies Φ ≤ ε^{1/4} -/
  cond_upper_bound : conductance (indicator U) ≤ ε ^ (1/4 : ℝ)

/-- **Dictator Decoder.**

A structure representing the extracted dictator predictor for a coordinate.
The dictator coordinate j determines the prediction, with agreement probability
at least 1 - C_θ·ε^{1/8}. -/
structure DictatorDecoder (n : ℕ) (ε : ℝ) where
  /-- The dictator coordinate -/
  coord : Fin n
  /-- The constant C_θ (depends on θ = r/n) -/
  C_θ : ℝ
  /-- C_θ is positive -/
  C_pos : 0 < C_θ
  /-- The error bound: 1 - agreement ≤ C_θ·ε^{1/8} -/
  error_bound : ℝ
  /-- error_bound = C_θ·ε^{1/8} -/
  error_eq : error_bound = C_θ * ε ^ (1/8 : ℝ)

/-- The exponent chain: ε^{1/4} → √(·) = ε^{1/8}. -/
lemma exponent_chain (ε : ℝ) (hε : 0 < ε) :
    Real.sqrt (ε ^ (1/4 : ℝ)) = ε ^ (1/8 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul (le_of_lt hε)]
  congr 1
  norm_num

/-- ε^{1/4} is positive when ε > 0. -/
lemma eps_pow_fourth_pos' (ε : ℝ) (hε : 0 < ε) : 0 < ε ^ (1/4 : ℝ) :=
  Real.rpow_pos_of_pos hε (1/4)

/-- ε^{1/8} is positive when ε > 0. -/
lemma eps_pow_eighth_pos' (ε : ℝ) (hε : 0 < ε) : 0 < ε ^ (1/8 : ℝ) :=
  Real.rpow_pos_of_pos hε (1/8)

/-- ε^{1/4} ≤ 1 when ε ≤ 1. -/
lemma eps_pow_fourth_le_one (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ε ^ (1/4 : ℝ) ≤ 1 := by
  have h1 : (0 : ℝ) ≤ 1/4 := by norm_num
  exact Real.rpow_le_one (le_of_lt hε_pos) hε_le h1

/-- √ε ≤ 1 when ε ≤ 1. -/
lemma sqrt_eps_le_one (ε : ℝ) (_hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    Real.sqrt ε ≤ 1 := by
  exact Real.sqrt_le_one.mpr hε_le

/-- **No singleton bump implies bounded sum of influences.**

When no coordinate has a density bump of factor (1+κ), the sum of all influences
is bounded by 2 * energy. This is a consequence of the sum identity. -/
lemma no_singleton_bump_bounded_influence_sum
    (_hr : 0 < r) (_hrn : r < n)
    (U : Finset (Slice n r))
    (μ : ℝ) (_hμ : μ = mean (indicator U))
    (κ : ℝ) (_hκ : 0 < κ)
    (_hNoBump : ¬hasSingletonBump U κ μ)
    (_hCond : conductance (indicator U) ≤ κ ^ 2) :
    ∑ i : Fin n, normalizedInfluence (indicator U) i = 2 * energy (indicator U) := by
  exact sum_normalizedInfluence_eq_two_energy (indicator U)

/-- **Low influence coordinate exists under no singleton bump.**

From the iterate-or-bump disjunction, when no singleton bump exists,
there exists a coordinate with influence at most (2/n) * energy. -/
lemma exists_low_influence_coord_no_bump
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (μ : ℝ) (_hμ : μ = mean (indicator U))
    (κ : ℝ) (_hκ : 0 < κ)
    (hNoBump : ¬hasSingletonBump U κ μ) :
    ∃ i : Fin n, normalizedInfluence (indicator U) i ≤ (2 / (n : ℝ)) * energy (indicator U) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hrn
  have h := choose_lowInfluence_coord_and_restrict_mean
              (n := n) (r := r) (hr := hr) (hrn_lt := hrn) (hn := hn)
              (U := U) (μ := μ) (c₀ := κ) (hNoBump := hNoBump)
  obtain ⟨j, hInf_j, _⟩ := h
  exact ⟨j, hInf_j⟩

/-- **Singleton bump leads to high conditional mean.**

When a singleton bump exists (α_i > (1+κ)μ for some i), that coordinate
has conditional mean strictly greater than (1+κ)μ. -/
lemma singleton_bump_to_high_cond_mean
    (_hr : 0 < r) (_hrn : r < n)
    (U : Finset (Slice n r))
    (μ : ℝ) (_hμ : μ = mean (indicator U))
    (_ε : ℝ) (_hε : 0 < _ε ∧ _ε < 1)
    (κ : ℝ) (_hκ : 0 < κ)
    (hBump : hasSingletonBump U κ μ) :
    ∃ (i : Fin n),
      conditionalMean (indicator U) i > (1 + κ) * μ := by
  -- hasSingletonBump is defined as ∃ i, (1 + κ) * μ < conditionalMean (indicator U) i
  exact hBump

/-- Parameters from the abstract density-increment iteration.

This lemma returns `T` and a positive `γ ≤ ε^(1/4)`. Its final branch is
`True`; it does not construct a final cylinder or assert a mean bound for one. -/
lemma sbh_to_final_cylinder
    (_hr : 0 < r) (_hrn : r < n)
    (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (sbh : SmallBoundaryHyp n r ε)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ (_ : ℕ) (γ : ℝ),
      0 < γ ∧
      γ ≤ ε ^ (1/4 : ℝ) ∧
      -- Placeholder branch; the statement carries no final-mean bound.
      (∀ (μ_final : ℝ), μ_final = mean (indicator sbh.U) →
        -- No final-mean assertion is expressed by this branch.
        True) := by
  -- Use density_increment_iteration from DensityIncrement.lean
  obtain ⟨T, γ, c, _hc_eq, _hc_pos, hc_lt, hγ_pos, hγ_eq, _hT_bound, _hiter⟩ :=
    density_increment_iteration ε hε κ hκ (mean (indicator sbh.U)) sbh.mean_lower_bound
  refine ⟨T, γ, hγ_pos, ?_, fun _ _ => trivial⟩
  -- Show γ ≤ ε^{1/4}
  rw [hγ_eq]
  have hc_le_one : c ≤ 1 := le_of_lt hc_lt
  calc c * ε ^ (1/4 : ℝ)
      ≤ 1 * ε ^ (1/4 : ℝ) := by
        apply mul_le_mul_of_nonneg_right hc_le_one
        exact le_of_lt (eps_pow_fourth_pos' ε hε.1)
    _ = ε ^ (1/4 : ℝ) := one_mul _

/-- A high global mean yields a coordinate with conditional mean at least
`1 - γ`. No L¹-distance or dictator-agreement bound is stated here. -/
lemma final_cylinder_to_dictator
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (γ : ℝ) (_hγ : 0 < γ)
    (h_high_mean : mean (indicator U) ≥ 1 - γ) :
    ∃ (j : Fin n),
      conditionalMean (indicator U) j ≥ 1 - γ := by
  -- Apply highly_biased_coordinate_exists from DictatorExtraction.lean
  exact highly_biased_coordinate_exists hr hrn (indicator U) (mean (indicator U)) rfl γ h_high_mean

end -- noncomputable section

end Slice.UniqueTester
