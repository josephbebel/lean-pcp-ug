import Mathlib.Algebra.MvPolynomial.CommRing
import Codes.ReedMuller.LowDegreeAgreement
import Probability.Events.ProductConditioning

/-!
# The manifold-vs-point low-degree test sampler

The manifold-vs-point low-degree test of Figure 8 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*, chooses a base point `z ∈ F^m`, two subfield directions
`y₁, y₂ ∈ K^m` and a parameter `(t₀, t₁, t₂) ∈ F^3`, and checks the prover's trivariate polynomial
on the view `(z, y₁, y₂)` at `(t₀, t₁, t₂)` against the point oracle at
`t₀ z + t₁ y₁ + t₂ y₂`.

This file defines the sampler, the query and the acceptance predicate, and proves that
conditioning on `t₀ ≠ 0` changes event probabilities by at most `1/|F|`.  It also builds a
list-decoder certificate for the test from a low-degree extraction hypothesis
(`LowDegreeExtraction`), which is an input here.
-/

namespace PCP.MRLowDegree
namespace ReedMuller
open Probability Codes.ReedMuller Codes

open scoped BigOperators

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}

/-- Ambient space for the MR manifold low-degree test over the large field. -/
abbrev ManifoldAmbient (F : Type*) (m : ℕ) := Fin m → F

/-- Direction space sampled from the subfield. -/
abbrev ManifoldDirection (K : Type*) (m : ℕ) := Fin m → K

/-- Trivariate parameter space for the local manifold polynomial. -/
abbrev ManifoldParam (F : Type*) := Fin 3 → F

/-- The random choices other than the first parameter `t₀`: the base point `z`, the directions
`y₁, y₂` and the parameters `t₁, t₂`. -/
abbrev ManifoldLDTRest (K F : Type*) (m : ℕ) :=
  ManifoldAmbient F m × ManifoldDirection K m × ManifoldDirection K m × F × F

/-- Base point component of a manifold LDT rest sample. -/
def ManifoldLDTRest.z (R : ManifoldLDTRest K F m) : ManifoldAmbient F m := R.1

/-- First subfield direction component of a manifold LDT rest sample. -/
def ManifoldLDTRest.y₁ (R : ManifoldLDTRest K F m) : ManifoldDirection K m := R.2.1

/-- Second subfield direction component of a manifold LDT rest sample. -/
def ManifoldLDTRest.y₂ (R : ManifoldLDTRest K F m) : ManifoldDirection K m := R.2.2.1

/-- The parameter `t₁` of a manifold LDT rest sample. -/
def ManifoldLDTRest.t₁ (R : ManifoldLDTRest K F m) : F := R.2.2.2.1

/-- The parameter `t₂` of a manifold LDT rest sample. -/
def ManifoldLDTRest.t₂ (R : ManifoldLDTRest K F m) : F := R.2.2.2.2

/--
A sample of the manifold low-degree test, `(t₀, rest)`, without conditioning on `t₀ ≠ 0`.  The
first parameter is the first product component, so the cost of conditioning on `t₀ ≠ 0` follows
from the general zero-coordinate lemma for finite products.
-/
abbrev ManifoldLDTSample (K F : Type*) (m : ℕ) :=
  F × ManifoldLDTRest K F m

/-- Embed a subfield direction into the large-field ambient space. -/
def embeddedDirection (y : ManifoldDirection K m) : ManifoldAmbient F m :=
  fun i => algebraMap K F (y i)

/-- The trivariate parameter `(t₀, t₁, t₂)` of a sample. -/
def manifoldParam (R : ManifoldLDTSample K F m) : ManifoldParam F :=
  fun i =>
    if i = 0 then R.1
    else if i = 1 then R.2.t₁
    else R.2.t₂

omit [Field K] [Field F] [Algebra K F] in
@[simp]
theorem manifoldParam_zero (R : ManifoldLDTSample K F m) :
    manifoldParam R 0 = R.1 := by
  simp [manifoldParam]

omit [Field K] [Field F] [Algebra K F] in
@[simp]
theorem manifoldParam_one (R : ManifoldLDTSample K F m) :
    manifoldParam R 1 = R.2.t₁ := by
  simp [manifoldParam]

omit [Field K] [Field F] [Algebra K F] in
@[simp]
theorem manifoldParam_two (R : ManifoldLDTSample K F m) :
    manifoldParam R 2 = R.2.t₂ := by
  simp [manifoldParam]

/--
The query point `t₀ z + t₁ y₁ + t₂ y₂` of the manifold test, with the subfield directions embedded
into `F^m`.
-/
def manifoldQuery (R : ManifoldLDTSample K F m) : ManifoldAmbient F m :=
  R.1 • R.2.z + R.2.t₁ • embeddedDirection R.2.y₁ +
    R.2.t₂ • embeddedDirection R.2.y₂

/-- A manifold view is the base point and the two subfield directions. -/
abbrev ManifoldLDTView (K F : Type*) (m : ℕ) :=
  ManifoldAmbient F m × ManifoldDirection K m × ManifoldDirection K m

/-- The view `(z, y₁, y₂)` of a sample. -/
def manifoldView (R : ManifoldLDTSample K F m) : ManifoldLDTView K F m :=
  (R.2.z, R.2.y₁, R.2.y₂)

/-- The prover supplies a trivariate polynomial for each sampled manifold. -/
abbrev ManifoldLDTOracle (K F : Type*) [CommSemiring F] (m : ℕ) :=
  ManifoldLDTView K F m → MvPolynomial (Fin 3) F

/-- The value of the prover's trivariate polynomial on the sampled view at the sampled parameter. -/
def manifoldOracleValue (A : ManifoldLDTOracle K F m)
    (R : ManifoldLDTSample K F m) : F :=
  MvPolynomial.eval (manifoldParam R) (A (manifoldView R))

/-- The manifold-vs-point test accepts when the prover's value equals `B` at the query point. -/
def manifoldLDTAccepts
    (B : ManifoldAmbient F m → F) (A : ManifoldLDTOracle K F m)
    (R : ManifoldLDTSample K F m) : Prop :=
  manifoldOracleValue A R = B (manifoldQuery R)

/-- The query point is outside the list: `B` disagrees there with every candidate. -/
def manifoldLDTOutsideList
    (B : ManifoldAmbient F m → F)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (R : ManifoldLDTSample K F m) : Prop :=
  ∀ P : MvPolynomial (Fin m) F, P ∈ candidates →
    B (manifoldQuery R) ≠ MvPolynomial.eval (manifoldQuery R) P

/-- The probability that the manifold test accepts and the query point is outside the list. -/
def manifoldLDTOutsideListAcceptProb
    [Fintype F] [Fintype K]
    (B : ManifoldAmbient F m → F) (A : ManifoldLDTOracle K F m)
    (candidates : Finset (MvPolynomial (Fin m) F)) : ℝ :=
  eventProb (fun R : ManifoldLDTSample K F m =>
    manifoldLDTAccepts B A R ∧ manifoldLDTOutsideList B candidates R)

omit [Algebra K F] in
/--
For every event `E`, `Pr[E] ≤ Pr[E ∧ t₀ ≠ 0] + 1/|F|`.
-/
theorem manifoldLDT_eventProb_le_nonzero_t0_event_add_inv_card
    [Fintype F] [Fintype K] [DecidableEq F]
    (E : ManifoldLDTSample K F m → Prop) :
    eventProb E ≤
      eventProb (fun R : ManifoldLDTSample K F m => E R ∧ R.1 ≠ 0) +
        1 / (Fintype.card F : ℝ) := by
  exact eventProb_prod_event_le_nonzero_first_event_add_inv_card
    (A := F) (B := ManifoldLDTRest K F m) E

omit [Algebra K F] in
/--
Conditioning the manifold sampler on `t₀ ≠ 0` changes every event probability by at most `1/|F|`:
`|Pr[E] - Pr[E ∧ t₀ ≠ 0]| ≤ 1/|F|`.
-/
theorem manifoldLDT_abs_eventProb_sub_nonzero_t0_event_le_inv_card
    [Fintype F] [Fintype K] [DecidableEq F]
    (E : ManifoldLDTSample K F m → Prop) :
    |eventProb E -
        eventProb (fun R : ManifoldLDTSample K F m => E R ∧ R.1 ≠ 0)| ≤
      1 / (Fintype.card F : ℝ) := by
  exact abs_eventProb_prod_event_sub_nonzero_first_event_le_inv_card
    (A := F) (B := ManifoldLDTRest K F m) E

omit [Algebra K F] in
/--
The one-sided form `Pr[E] - Pr[E ∧ t₀ ≠ 0] ≤ 1/|F|`.
-/
theorem manifoldLDT_eventProb_sub_nonzero_t0_event_le_inv_card
    [Fintype F] [Fintype K] [DecidableEq F]
    (E : ManifoldLDTSample K F m → Prop) :
    eventProb E -
        eventProb (fun R : ManifoldLDTSample K F m => E R ∧ R.1 ≠ 0) ≤
      1 / (Fintype.card F : ℝ) := by
  exact eventProb_prod_event_sub_nonzero_first_event_le_inv_card
    (A := F) (B := ManifoldLDTRest K F m) E

omit [Algebra K F] in
/--
If `Pr[E ∧ t₀ ≠ 0] ≤ C δ` and `1/|F| ≤ δ`, then `Pr[E] ≤ (C + 1) δ`.
-/
theorem manifoldLDT_eventProb_le_linear_budget_of_nonzero_t0_bound
    [Fintype F] [Fintype K] [DecidableEq F]
    (E : ManifoldLDTSample K F m → Prop) {C δ : ℝ}
    (hnonzero :
      eventProb (fun R : ManifoldLDTSample K F m => E R ∧ R.1 ≠ 0) ≤ C * δ)
    (hzero : 1 / (Fintype.card F : ℝ) ≤ δ) :
    eventProb E ≤ (C + 1) * δ := by
  exact eventProb_prod_event_le_linear_budget_of_nonzero_first_bound
    (A := F) (B := ManifoldLDTRest K F m) E hnonzero hzero

/--
A list-decoder certificate for the manifold low-degree test, from a low-degree extraction
hypothesis `E` at threshold `τ` and a heavy list `H`, given `0 < ε ≤ C δ`, `0 < τ`,
`d / |F| ≤ τ² / 2` and `2 / τ² ≤ C / δ³`.
-/
def manifoldLDTListDecoderCertificateOfExtraction
    [Fintype F] [Fintype K] [DecidableEq F]
    {d : ℕ} {B : ManifoldAmbient F m → F} {A : ManifoldLDTOracle K F m}
    {δ C ε τ : ℝ}
    (E : LowDegreeExtraction (K := F) (Rand := ManifoldLDTSample K F m) (n := m)
      B manifoldQuery (manifoldLDTAccepts B A) d τ)
    (H : LowDegreeHeavyList (K := F) (n := m) B d τ)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hτ_pos : 0 < τ)
    (hfield : (d : ℝ) / (Fintype.card F : ℝ) ≤ τ ^ (2 : ℕ) / 2)
    (hcard_budget : 2 / τ ^ (2 : ℕ) ≤ C / δ ^ 3) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTSample K F m)
      {P : MvPolynomial (Fin m) F // P ∈ H.candidates} F :=
  E.listDecoderCertificateOfHeavyList
    H hε_pos hε_budget hτ_pos hfield hcard_budget

end

end ReedMuller
end PCP.MRLowDegree
