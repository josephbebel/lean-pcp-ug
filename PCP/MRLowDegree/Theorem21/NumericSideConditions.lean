import PCP.MRLowDegree.Theorem21.NumericFieldBudgets
import PCP.MRLowDegree.SpacePoint.Decoding.Final

/-!
# Numeric side conditions of Theorem 21 from one structure

The Section 8 theorems in the proof of Theorem 21 ("MR21") of Moshkovitz–Raz, "Sub-Constant
Error Low Degree Test of Almost Linear Size", take numeric hypotheses on field cardinalities,
degree, the theta scale of the paper, quartic sampler variance, the Section 6 patch collision
term, and the quartic field condition of Lemma 10.2:

* `hdegree_lt_one  : ((m * d0) / |F|) < 1`
* `hpointwise_field : mrLemma9PointwiseOffDiagFieldBudget K F m d0`
* `htheta_le_four  : mrLemma9DimensionTheta K F m d0 ≤ 4`
* `hsampler        : mrLemma9PointwiseQuarticSamplerVariance K F m d0`
* `hpatch_collision : plowDimSection6PatchCollisionBudget ≤ plowDimSection6SzipLoss`
* `hfield          : formalMR21QuarticFieldBudget K F m d0`

(where `m = n + 2`).

Five of these are arithmetic inequalities about `|K|`, `|F|`, `m`, `d0`, and
the soundness threshold `formalMR21DeltaLowerBound`:

* the four field-size conditions follow from the field-size lower bounds in
  `PCP.MRLowDegree.Theorem21.NumericFieldBudgets`
  (`mrLemma9NumericFieldBudgets_pack`);
* `hfield` follows from `formalMR21QuarticFieldBudget_of_pos`.

This file collects the arithmetic assumptions into the structure
`MR21CanonicalSection8NumericBudget` and proves that it
implies all five arithmetic side conditions.

`hsampler` is different: it states that for every ambient
word `B`, fixed core `c`, and candidate polynomial `P`, the patched pointwise
density has centered second moment at most `θ^4 / 32`.  That is a
variance bound on a probabilistic average, not an inequality between
cardinalities, so it does not follow from field-size assumptions and is not covered here.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K F : Type}
variable [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/--
Explicit field-size and soundness assumptions that together imply every arithmetic numeric
side condition of the Section 8 theorems (all of them except the variance condition
`hsampler`).

The fields are the requirements of `mrLemma9NumericFieldBudgets_pack` together with
`δ < 2` and `formalMR21DeltaLowerBound K F m d0 ≤ δ`, which give the quartic field condition
of Lemma 10.2.
-/
structure MR21CanonicalSection8NumericBudget
    (K F : Type) [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ) (δ : ℝ) where
  /-- The Section 6 Schwartz–Zippel radicand is positive (`(m-1) d0 ≥ 1`). -/
  hmd0_pos : 1 ≤ (m - 1) * d0
  /-- Subfield-direction theta summand condition: `|K| ≥ 2^48`. -/
  hK : 281474976710656 ≤ Fintype.card K
  /-- Degree condition: `m d0 < |F|`. -/
  hF_deg : m * d0 < Fintype.card F
  /-- Field-direction theta summand condition: `|F| ≥ 2^20 m d0`. -/
  hF_theta : 1048576 * m * d0 ≤ Fintype.card F
  /-- Off-diagonal cubic field condition: `(m d0)^2 |K|^3 ≤ 2^20 |F|^2`.
  The constant is matched to the theta scale of the paper
  `16·(⁴√(k d/|F|) + ⁸√(1/|K|))`, with subfield lower bound `16·√(1/|K|)`. -/
  hF_pointwise :
    (m * d0) ^ 2 * (Fintype.card K) ^ 3 ≤ 1048576 * (Fintype.card F) ^ 2
  /-- Patch-collision field condition: `|F| ≥ 2 (m-1) d0 + 3`. -/
  hF_patch : 2 * ((m - 1) * d0) + 3 ≤ Fintype.card F
  /-- The soundness parameter satisfies `δ < 2`. -/
  hδ_lt_two : δ < 2
  /-- The soundness parameter is at least the threshold `formalMR21DeltaLowerBound K F m d0`. -/
  hδ_bound : formalMR21DeltaLowerBound K F m d0 ≤ δ

namespace MR21CanonicalSection8NumericBudget

variable {m d0 : ℕ} {δ : ℝ}

/-- The degree side-condition `hdegree_lt_one`. -/
theorem hdegree_lt_one
    (budget : MR21CanonicalSection8NumericBudget K F m d0 δ) :
    (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1 :=
  mrLemma9_degree_lt_one (F := F) m d0 budget.hF_deg

/-- The theta side-condition `htheta_le_four`. -/
theorem htheta_le_four
    (budget : MR21CanonicalSection8NumericBudget K F m d0 δ) :
    mrLemma9DimensionTheta K F m d0 ≤ 4 :=
  mrLemma9DimensionTheta_le_four_of_card_ge (K := K) (F := F)
    m d0 budget.hK budget.hF_theta

/-- The off-diagonal pointwise field side-condition `hpointwise_field`. -/
theorem hpointwise_field
    (budget : MR21CanonicalSection8NumericBudget K F m d0 δ) :
    mrLemma9PointwiseOffDiagFieldBudget K F m d0 :=
  mrLemma9PointwiseOffDiagFieldBudget_of_card_K_F
    (K := K) (F := F) m d0 budget.hF_pointwise

/-- The Section 6 patch-collision side-condition `hpatch_collision`. -/
theorem hpatch_collision
    (budget : MR21CanonicalSection8NumericBudget K F m d0 δ) :
    plowDimSection6PatchCollisionBudget F m d0 ≤
      plowDimSection6SzipLoss F m d0 :=
  plowDimSection6PatchCollisionBudget_le_SzipLoss_of_card_ge
    (F := F) m d0 budget.hmd0_pos budget.hF_patch

/-- The formal Lemma 10.2 quartic field side-condition `hfield`. -/
theorem hfield
    (budget : MR21CanonicalSection8NumericBudget K F m d0 δ) :
    formalMR21QuarticFieldBudget K F m d0 := by
  have hp : (m - 1) * d0 ≠ 0 := Nat.one_le_iff_ne_zero.mp budget.hmd0_pos
  rw [mul_ne_zero_iff] at hp
  have hd0 : 1 ≤ d0 := Nat.one_le_iff_ne_zero.mpr hp.2
  have hm : 1 ≤ m := by
    have hm1 : 1 ≤ m - 1 := Nat.one_le_iff_ne_zero.mpr hp.1
    omega
  exact formalMR21QuarticFieldBudget_of_pos
    (K := K) (F := F) (m := m) (d0 := d0)
    Fintype.card_pos Fintype.card_pos hm hd0

/--
The structure implies all five arithmetic numeric side conditions simultaneously (everything
except the variance condition `hsampler`).
-/
theorem all_arithmetic_side_conditions
    (budget : MR21CanonicalSection8NumericBudget K F m d0 δ) :
    (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < 1 ∧
      mrLemma9DimensionTheta K F m d0 ≤ 4 ∧
      mrLemma9PointwiseOffDiagFieldBudget K F m d0 ∧
      (plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0) ∧
      formalMR21QuarticFieldBudget K F m d0 :=
  ⟨budget.hdegree_lt_one, budget.htheta_le_four, budget.hpointwise_field,
    budget.hpatch_collision, budget.hfield⟩

end MR21CanonicalSection8NumericBudget

/--
Build `MR21CanonicalSection8NumericBudget` for the Section 8 ambient dimension `m = n + 2`
from the explicit field-size lower bounds and the soundness assumptions on `δ`.
-/
theorem mr21CanonicalSection8NumericBudget_of_card_ge
    (n d0 : ℕ) {δ : ℝ}
    (hmd0_pos : 1 ≤ ((n + 2) - 1) * d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF_deg : (n + 2) * d0 < Fintype.card F)
    (hF_theta : 1048576 * (n + 2) * d0 ≤ Fintype.card F)
    (hF_pointwise :
      ((n + 2) * d0) ^ 2 * (Fintype.card K) ^ 3 ≤
        1048576 * (Fintype.card F) ^ 2)
    (hF_patch : 2 * (((n + 2) - 1) * d0) + 3 ≤ Fintype.card F)
    (hδ_lt_two : δ < 2)
    (hδ_bound : formalMR21DeltaLowerBound K F (n + 2) d0 ≤ δ) :
    MR21CanonicalSection8NumericBudget K F (n + 2) d0 δ where
  hmd0_pos := hmd0_pos
  hK := hK
  hF_deg := hF_deg
  hF_theta := hF_theta
  hF_pointwise := hF_pointwise
  hF_patch := hF_patch
  hδ_lt_two := hδ_lt_two
  hδ_bound := hδ_bound

end

end
end PCP.MRLowDegree
