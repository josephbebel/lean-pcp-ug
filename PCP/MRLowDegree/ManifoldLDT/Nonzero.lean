import PCP.MRLowDegree.ManifoldLDT.Sampler
import Probability.Events.ProductConditioning
import Codes.ReedMuller.LowDegreeExtractionAt

/-!
# Nonzero manifold-vs-point sampler and bounded local oracle

Theorems 18 and 21 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, sample the distinguished parameter `t₀` from `Fˣ`, and the
local answer is a trivariate polynomial of bounded total degree. The module
`PCP.MRLowDegree.ManifoldLDT.Sampler` models the sampler with `t₀ : F` and
filters by `t₀ ≠ 0`; this file defines the sampler with `t₀ ∈ Fˣ` directly and compares the
two.
-/

namespace PCP.MRLowDegree
namespace ReedMuller
open Codes.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m d₀ : ℕ}

/-- A manifold low-degree-test oracle whose answer on every view is a trivariate polynomial of
total degree at most `d₀`. -/
structure LowDegreeManifoldLDTOracle
    (K F : Type*) [Field K] [Field F] (m d₀ : ℕ) where
  poly : ManifoldLDTView K F m → MvPolynomial (Fin 3) F
  degree_le : ∀ view, (poly view).totalDegree ≤ d₀

namespace LowDegreeManifoldLDTOracle

/-- A bundled oracle acts as its map from views to trivariate polynomials. -/
instance : CoeFun (LowDegreeManifoldLDTOracle K F m d₀)
    (fun _ => ManifoldLDTView K F m → MvPolynomial (Fin 3) F) where
  coe A := A.poly

omit [Algebra K F] in
/-- Forget the degree proof and view a bundled oracle as a raw `ManifoldLDTOracle`. -/
def toManifoldLDTOracle (A : LowDegreeManifoldLDTOracle K F m d₀) :
    ManifoldLDTOracle K F m :=
  A.poly

end LowDegreeManifoldLDTOracle

/-- A sample of the manifold low-degree test with nonzero distinguished parameter `t₀ ∈ Fˣ`. -/
abbrev ManifoldLDTNonzeroSample (K F : Type*) [Zero K] [Field F] (m : ℕ) :=
  Fˣ × ManifoldLDTRest K F m

/-- Forget that `t₀` is nonzero and view the sample in the full sampler. -/
def manifoldNonzeroToFull (R : ManifoldLDTNonzeroSample K F m) :
    ManifoldLDTSample K F m :=
  ((R.1 : F), R.2)

/--
The nonzero sampler is equivalent to the `t₀ ≠ 0` part of the full
Figure 8 sampler.
-/
def manifoldNonzeroEquivFullNonzero :
    ManifoldLDTNonzeroSample K F m ≃ {R : ManifoldLDTSample K F m // R.1 ≠ 0} where
  toFun := fun R => ⟨manifoldNonzeroToFull (K := K) (F := F) (m := m) R, R.1.ne_zero⟩
  invFun := fun R => (Units.mk0 R.1.1 R.2, R.1.2)
  left_inv := by
    intro R
    cases R with
    | mk t rest =>
      ext <;> rfl
  right_inv := by
    intro R
    cases R with
    | mk sample hsample =>
      cases sample
      rfl

/-- Trivariate parameter for the nonzero sampler. -/
def manifoldNonzeroParam (R : ManifoldLDTNonzeroSample K F m) : ManifoldParam F :=
  manifoldParam (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)

omit [Algebra K F] in
@[simp]
theorem manifoldNonzeroParam_zero (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroParam (K := K) (F := F) (m := m) R 0 = (R.1 : F) := by
  simp [manifoldNonzeroParam, manifoldNonzeroToFull]

omit [Algebra K F] in
@[simp]
theorem manifoldNonzeroParam_one (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroParam (K := K) (F := F) (m := m) R 1 = R.2.t₁ := by
  simp [manifoldNonzeroParam, manifoldNonzeroToFull]

omit [Algebra K F] in
@[simp]
theorem manifoldNonzeroParam_two (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroParam (K := K) (F := F) (m := m) R 2 = R.2.t₂ := by
  simp [manifoldNonzeroParam, manifoldNonzeroToFull]

/-- Query point for the nonzero manifold LDT sampler. -/
def manifoldNonzeroQuery (R : ManifoldLDTNonzeroSample K F m) :
    ManifoldAmbient F m :=
  manifoldQuery (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)

/-- Local view for the nonzero manifold LDT sampler. -/
def manifoldNonzeroView (R : ManifoldLDTNonzeroSample K F m) :
    ManifoldLDTView K F m :=
  manifoldView (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)

omit [Algebra K F] in
@[simp]
theorem manifoldNonzeroView_eq (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroView (K := K) (F := F) (m := m) R =
      (R.2.z, R.2.y₁, R.2.y₂) := by
  rfl

/-- Local oracle value for a bounded-degree manifold LDT oracle. -/
def manifoldNonzeroOracleValue
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (R : ManifoldLDTNonzeroSample K F m) : F :=
  MvPolynomial.eval (manifoldNonzeroParam (K := K) (F := F) (m := m) R)
    (A (manifoldNonzeroView (K := K) (F := F) (m := m) R))

/-- Acceptance predicate for the nonzero manifold-vs-point low-degree test. -/
def manifoldNonzeroLDTAccepts
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (R : ManifoldLDTNonzeroSample K F m) : Prop :=
  manifoldNonzeroOracleValue (K := K) (F := F) (m := m) A R =
    B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R)

/-- Outside-list event for the nonzero manifold LDT sampler. -/
def manifoldNonzeroOutsideList
    (B : ManifoldAmbient F m → F)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (R : ManifoldLDTNonzeroSample K F m) : Prop :=
  outsideLowDegreeList (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
    (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R

/-- Outside-list accepting probability for the nonzero manifold LDT sampler. -/
def manifoldNonzeroOutsideListAcceptProb
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (candidates : Finset (MvPolynomial (Fin m) F)) : ℝ :=
  eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
    manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A R ∧
      manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R)

/--
The full Figure 8 outside-list acceptance probability is at most the outside-list acceptance
probability of the nonzero sampler plus `1 / |F|`, the probability of `t₀ = 0`.
-/
theorem manifoldLDTOutsideListAcceptProb_le_nonzero_add_inv_card
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    manifoldLDTOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toManifoldLDTOracle candidates ≤
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B A candidates +
        1 / (Fintype.card F : ℝ) := by
  let E : ManifoldLDTSample K F m → Prop := fun R =>
    manifoldLDTAccepts B A.toManifoldLDTOracle R ∧ manifoldLDTOutsideList B candidates R
  have hbase :=
    eventProb_prod_event_le_nonzero_subtype_event_add_inv_card
      (A := F) (B := ManifoldLDTRest K F m) E
  have heq :
      eventProb (fun R : {R : ManifoldLDTSample K F m // R.1 ≠ 0} =>
        manifoldLDTAccepts B A.toManifoldLDTOracle R.1 ∧
          manifoldLDTOutsideList B candidates R.1) =
        manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B A candidates := by
    refine eventProb_equiv
      (manifoldNonzeroEquivFullNonzero (K := K) (F := F) (m := m)).symm
      (fun R : {R : ManifoldLDTSample K F m // R.1 ≠ 0} =>
        manifoldLDTAccepts B A.toManifoldLDTOracle R.1 ∧
          manifoldLDTOutsideList B candidates R.1)
      (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A R ∧
          manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R)
      ?_
    intro R
    simp [manifoldNonzeroEquivFullNonzero, manifoldNonzeroLDTAccepts,
      manifoldNonzeroOracleValue, manifoldNonzeroQuery, manifoldNonzeroView,
      manifoldNonzeroParam, manifoldNonzeroToFull, manifoldLDTOutsideList,
      manifoldNonzeroOutsideList, outsideLowDegreeList,
      LowDegreeManifoldLDTOracle.toManifoldLDTOracle, manifoldLDTAccepts,
      manifoldOracleValue]
  simpa [E, manifoldLDTOutsideListAcceptProb, heq] using hbase

end

end ReedMuller
end PCP.MRLowDegree
