import PCP.MRLowDegree.Section8.Canonical.AlmostTransitive

/-!
# Section 8 consolidation inequality from a lower bound on the agreement gap

The going-up step of Section 8 (Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*) needs, for every degree-bounded family of local polynomials and every
admissible going-up agreement threshold `γ`, the *strict* inequality (the conclusion of
`section8_budget` in `PCP.MRLowDegree.Section8.NumericConsolidation`)

  `(4 / δPair) · (2 δ / eps^2) < (γ − loss)^2 − ((δPair + 0) + badPoly)`

where `loss = mrLemma9GoingUpPreviousLoss K F (n+1) d0` and `badPoly` is
the distinct-nonedge bad-polynomial bound `Section8.DistinctNonedge.badPolyBudget`. The
admissibility constraints on `γ` give only the *upper* bound

  `γ − loss ≤ mrLemma9Section8LocalAgreementAvg …`

on the agreement gap `g := γ − loss`. No fixed numeric choice makes the inequality hold for all
admissible `γ`: as `g → 0⁺` the right-hand side tends to `−((δPair + 0) + badPoly) < 0` while
the left-hand side is strictly positive. A *lower* bound on `g` is needed.

This module proves the arithmetic that turns such a lower bound into the inequality:

* `section8_budget_of_gap_lower_bound`: given `0 < L₀ ≤ g` and the inequality at `L₀`,
  `(4/δPair)·(2δ/eps^2) < L₀^2 − ((δPair+0) + badPoly)`, the inequality holds at `g`
  (since `L₀^2 ≤ g^2`).
* `section8_budget_field_of_gap_lower_bound`: the same with the Section 8 values of `loss` and
  `badPoly`.
* `section8_budget_field_of_consistency_ge`: the explicit choice
  `L₀ = √(lhs + rhsConst) + 1` removes the inequality at `L₀`, leaving only the lower bound
  `L₀ ≤ γ − loss`.

## Remaining geometric input

The lower bound `L₀ ≤ γ − loss`, for a fixed positive `L₀` independent of `γ`, is not proved
here; it is the agreement-gap lower bound of Moshkovitz–Raz Lemma 9.1 (the agreement accounting
of the going-up step), and the theorems of this file take it as a hypothesis.
-/

namespace PCP.MRLowDegree
section
open DHK

noncomputable section

open scoped BigOperators

variable {K F : Type*} [Fintype K] [Field K] [Field F] [Algebra K F]
variable [Fintype F] [DecidableEq F] [Fintype Fˣ]

namespace Section8
namespace DistinctNonedge

/--
The distinct-nonedge bad-polynomial bound of Section 8 for local polynomials of degree
`(n + 1) * d0`: `1/|Index| + (1/|K| + (n+1)·d0/|F|)`.

It is the diagonal-pair loss plus the chart-tangency and
Schwartz–Zippel losses of the represented distinct-nonedge geometry.
-/
def badPolyBudget
    (K F : Type*) [Fintype K] [Field K] [Fintype F] [Field F] [Algebra K F]
    [DecidableEq F] [Fintype Fˣ] (n d0 : ℕ) : ℝ :=
  1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) : ℝ) +
    (1 / (Fintype.card K : ℝ) + (((n + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))

end DistinctNonedge
end Section8

/--
Monotonicity in the agreement gap.

The right-hand side `g^2 − rhsConst` is increasing in `g` for `g ≥ 0`, so a strict
inequality `lhs < L₀^2 − rhsConst` at a positive `L₀` gives `lhs < g^2 − rhsConst` for every
`g ≥ L₀`. In the application `lhs` is `(4/δPair)·(2δ/eps^2)` and `rhsConst` is
`(δPair + 0) + badPoly`.
-/
theorem section8_budget_arith
    {lhs rhsConst L₀ g : ℝ}
    (hL₀_pos : 0 < L₀)
    (hthreshold : lhs < L₀ ^ (2 : ℕ) - rhsConst)
    (hgap : L₀ ≤ g) :
    lhs < g ^ (2 : ℕ) - rhsConst := by
  have hsq : L₀ ^ (2 : ℕ) ≤ g ^ (2 : ℕ) := by
    have hg_pos : 0 < g := lt_of_lt_of_le hL₀_pos hgap
    have := mul_le_mul hgap hgap (le_of_lt hL₀_pos) (le_of_lt hg_pos)
    simpa [pow_two] using this
  have : L₀ ^ (2 : ℕ) - rhsConst ≤ g ^ (2 : ℕ) - rhsConst := by linarith
  exact lt_of_lt_of_le hthreshold this

/--
The consolidation inequality from a lower bound on the agreement gap.

`section8_budget_arith` with the left-hand side `(4/δPair)·(2δ/eps^2)`, the constant
`(δPair + 0) + badPoly`, and the agreement gap `g = γ − loss`.
-/
theorem section8_budget_of_gap_lower_bound
    {δPair eps δ badPoly γ loss L₀ : ℝ}
    (hL₀_pos : 0 < L₀)
    (hthreshold :
      (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
        L₀ ^ (2 : ℕ) - ((δPair + 0) + badPoly))
    (hgap : L₀ ≤ γ - loss) :
    (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
      (γ - loss) ^ (2 : ℕ) - ((δPair + 0) + badPoly) :=
  section8_budget_arith (lhs := (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)))
    (rhsConst := (δPair + 0) + badPoly) (L₀ := L₀) (g := γ - loss)
    hL₀_pos hthreshold hgap

variable {n d0 : ℕ}

/--
The consolidation inequality of Section 8 from a lower bound on the agreement gap, with

* `loss   = mrLemma9GoingUpPreviousLoss K F (n + 1) d0`,
* `badPoly = Section8.DistinctNonedge.badPolyBudget K F n d0`,

and left-hand side `(4 / δPair) · (2 δ / eps^2)`.

The hypotheses are a positive lower bound `hgap : L₀ ≤ γ − loss` on the agreement gap and the
inequality `hthreshold` at `L₀`. The lower bound is the content of Moshkovitz–Raz Lemma 9.1.
-/
theorem section8_budget_field_of_gap_lower_bound
    {δPair eps δ L₀ : ℝ}
    {γ : ℝ}
    (hL₀_pos : 0 < L₀)
    (hgap : L₀ ≤ γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0)
    (hthreshold :
      (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
        L₀ ^ (2 : ℕ) -
          ((δPair + 0) +
            Section8.DistinctNonedge.badPolyBudget
              K F n d0)) :
    (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
      (γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0) ^ (2 : ℕ) -
        ((δPair + 0) +
          Section8.DistinctNonedge.badPolyBudget
            K F n d0) :=
  section8_budget_of_gap_lower_bound
    (δPair := δPair) (eps := eps) (δ := δ)
    (badPoly :=
      Section8.DistinctNonedge.badPolyBudget K F n d0)
    (γ := γ) (loss := mrLemma9GoingUpPreviousLoss K F (n + 1) d0)
    (L₀ := L₀) hL₀_pos hthreshold hgap

/-! ### An explicit `L₀`

The inequality `lhs < L₀^2 − rhsConst` holds for `L₀ = √(lhs + rhsConst) + 1` whenever
`lhs + rhsConst ≥ 0`, since then `L₀^2 − rhsConst = lhs + 2√(lhs+rhsConst) + 1 > lhs`. With
this choice the only remaining hypothesis is a lower bound on the agreement gap `γ − loss`,
which comes from the consistency guarantee of the going-up step. -/

/--
Explicit threshold witness.  For any `lhs, rhsConst` with `lhs + rhsConst ≥ 0`,
the value `L₀ = √(lhs + rhsConst) + 1` is positive and satisfies the strict
threshold relation `lhs < L₀^2 − rhsConst`.
-/
theorem section8_budget_threshold_witness {lhs rhsConst : ℝ}
    (hs : 0 ≤ lhs + rhsConst) :
    0 < Real.sqrt (lhs + rhsConst) + 1 ∧
      lhs < (Real.sqrt (lhs + rhsConst) + 1) ^ (2 : ℕ) - rhsConst := by
  have hsqrt : 0 ≤ Real.sqrt (lhs + rhsConst) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (lhs + rhsConst) ^ (2 : ℕ) = lhs + rhsConst := by
    rw [sq, Real.mul_self_sqrt hs]
  refine ⟨by positivity, ?_⟩
  nlinarith [hsqrt, hsq]

/--
The consolidation inequality of Section 8 from an explicit lower bound on the agreement gap.

Combining `section8_budget_threshold_witness` with `section8_budget_field_of_gap_lower_bound`,
the inequality follows from

  `√(lhs + rhsConst) + 1 ≤ γ − loss`,

that is, the going-up agreement gap is at least
`√((4/δPair)·(2δ/eps^2) + ((δPair+0)+badPoly)) + 1`, together with the nonnegativity `hs` of
the radicand.
-/
theorem section8_budget_field_of_consistency_ge
    {δPair eps δ : ℝ}
    {γ : ℝ}
    (hs : 0 ≤ (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) +
        ((δPair + 0) +
          Section8.DistinctNonedge.badPolyBudget K F n d0))
    (hcons :
      Real.sqrt ((4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) +
        ((δPair + 0) +
          Section8.DistinctNonedge.badPolyBudget K F n d0)) + 1
        ≤ γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0) :
    (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)) <
      (γ - mrLemma9GoingUpPreviousLoss K F (n + 1) d0) ^ (2 : ℕ) -
        ((δPair + 0) +
          Section8.DistinctNonedge.badPolyBudget
            K F n d0) := by
  obtain ⟨hL₀_pos, hthreshold⟩ :=
    section8_budget_threshold_witness
      (lhs := (4 / δPair) * (2 * δ / eps ^ (2 : ℕ)))
      (rhsConst := (δPair + 0) +
        Section8.DistinctNonedge.badPolyBudget K F n d0) hs
  exact section8_budget_field_of_gap_lower_bound (δPair := δPair) (eps := eps) (δ := δ)
    hL₀_pos hcons hthreshold

end

end
end PCP.MRLowDegree
