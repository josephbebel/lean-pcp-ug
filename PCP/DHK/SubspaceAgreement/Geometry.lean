import PCP.DHK.SubspaceAgreement.Extraction
import Codes.ListDecoding.LocalDecoding

/-!
# Subspace-agreement geometry for the Moshkovitz–Raz extraction

The hypothesis `SubspaceAgreement.LinearExtraction` mentions only an arbitrary accepting
predicate and a sampled point.  The geometric argument of Moshkovitz–Raz for the
subspace-vs-point test needs more: a stitched global linear function attached to each local
view, agreement of accepted views with the point prover, and a domination bound on the point
marginal of the sampler.  `StitchedSubspaceGeometryData` records these, and this file proves the
finite-probability step from them to the extraction data `StitchedGlobalExtractionData` of
`PCP.DHK.SubspaceAgreement.Extraction`.  For a test whose randomness is a local view together
with an independent uniform point, the domination bound is proved
(`productStitchedSubspaceGeometryData`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability Codes

variable {K V Rand View : Type*}

section LinearMaps

variable [Semiring K] [AddCommMonoid V] [Module K V]

/--
Stitched-geometry data, in the shape of the Moshkovitz–Raz argument, for a subspace-vs-point
test.

`globalOf R` is the global linear functional stitched from the local answers of view `R`;
accepted views agree with the point prover `B` at the sampled point.  The field
`pointMarginalDomination` states that for each `g` and each point event `E`, the probability
that the test accepts outside the list, stitches to `g`, and samples a point in `E` is at most
the uniform probability of `E`.  This is a strong hypothesis on the sampler; this file proves it
only for product samplers (`productStitchedSubspaceGeometryData`).
-/
structure StitchedSubspaceGeometryData
    [Fintype Rand] [Fintype V]
    (B : V → K) (point : Rand → V) (accepts : Rand → Prop)
    (candidates : Finset (V →ₗ[K] K)) where
  globalOf : Rand → V →ₗ[K] K
  accepts_agrees :
    ∀ R : Rand, accepts R → B (point R) = globalOf R (point R)
  pointMarginalDomination :
    ∀ (g : V →ₗ[K] K) (E : V → Prop),
      eventProb (fun R : Rand =>
        accepts R ∧ outsideLinearList point B candidates R ∧ globalOf R = g ∧ E (point R)) ≤
        eventProb E

namespace StitchedSubspaceGeometryData

variable [Fintype Rand] [Fintype V]
variable {B : V → K} {point : Rand → V} {accepts : Rand → Prop}
variable {candidates : Finset (V →ₗ[K] K)}

/--
Stitched-geometry data give the extraction data used by the pigeonhole theorem: the mass of
accepted views outside the list stitched to `g` is at most the agreement of `g` with `B`,
by `pointMarginalDomination` applied to the event `B x = g x`.
-/
def toGlobalExtractionData
    (D : StitchedSubspaceGeometryData (K := K) (V := V)
      B point accepts candidates) :
    StitchedGlobalExtractionData (K := K) (V := V)
      B point accepts candidates where
  globalOf := D.globalOf
  accepts_agrees := D.accepts_agrees
  stitchedMass_le_linearAgreement := by
    intro g
    have hsubset :
        ∀ R : Rand,
          accepts R ∧ outsideLinearList point B candidates R ∧ D.globalOf R = g →
            accepts R ∧ outsideLinearList point B candidates R ∧
              D.globalOf R = g ∧ B (point R) = g (point R) := by
      intro R hR
      refine ⟨hR.1, hR.2.1, hR.2.2, ?_⟩
      have hagree := D.accepts_agrees R hR.1
      rw [hR.2.2] at hagree
      exact hagree
    exact (eventProb_mono hsubset).trans
      (D.pointMarginalDomination g (fun x : V => B x = g x))

variable [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]

/-- If the test accepts outside the candidate list with probability more than `ε > 0`, some
linear function outside the list agrees with `B` on at least an `ε / |V →ₗ[K] K|` fraction of
points. -/
theorem extracts
    (D : StitchedSubspaceGeometryData (K := K) (V := V)
      B point accepts candidates)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε :
      ε < eventProb (fun R : Rand =>
        accepts R ∧ outsideLinearList point B candidates R)) :
    ∃ g : V →ₗ[K] K,
      finiteGlobalExtractionThreshold (K := K) (V := V) ε ≤ linearAgreementProb B g ∧
        g ∉ candidates := by
  exact D.toGlobalExtractionData.extracts hε_pos hε

end StitchedSubspaceGeometryData

end LinearMaps

/-! ## Uniform product samplers -/

section ProductSampler

variable [Fintype View] [Fintype V] [Nonempty View]

omit [Nonempty View] in
/--
If the point coordinate is sampled independently and uniformly, restricting the
view coordinate cannot increase the probability of any point event.
-/
theorem product_leftFiber_pointMarginalDomination
    (A : View → Prop) (E : V → Prop) :
    eventProb (fun R : View × V => A R.1 ∧ E R.2) ≤ eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_left]
  change Probability.avg (fun v : V => eventProb (fun view : View => A view ∧ E v)) ≤
    Probability.avg (fun v : V => Agreement.propIndicator (E v))
  apply Probability.avg_le_avg'
  intro v
  by_cases hv : E v
  · calc
      eventProb (fun view : View => A view ∧ E v) ≤ 1 := eventProb_le_one _
      _ = Agreement.propIndicator (E v) := by simp [Agreement.propIndicator, hv]
  · have heq :
        (fun view : View => A view ∧ E v) = fun _view : View => False := by
      funext view
      apply propext
      constructor
      · intro h
        exact hv h.2
      · intro hfalse
        exact False.elim hfalse
    rw [heq, eventProb_false]
    simp [Agreement.propIndicator, hv]

end ProductSampler

section ProductGeometry

variable [Semiring K] [AddCommMonoid V] [Module K V]
variable [Fintype View] [Fintype V] [Nonempty View]

/--
Stitched-geometry data for a test whose randomness is a local view and an independent uniform
point, when the stitched function depends only on the view.  The marginal domination bound is
`product_leftFiber_pointMarginalDomination`.
-/
def productStitchedSubspaceGeometryData
    (B : V → K)
    (accepts : View × V → Prop)
    (candidates : Finset (V →ₗ[K] K))
    (globalOfView : View → V →ₗ[K] K)
    (haccepts_agrees :
      ∀ R : View × V, accepts R → B R.2 = globalOfView R.1 R.2) :
    StitchedSubspaceGeometryData (K := K) (V := V)
      B (fun R : View × V => R.2) accepts candidates where
  globalOf := fun R => globalOfView R.1
  accepts_agrees := haccepts_agrees
  pointMarginalDomination := by
    intro g E
    have hsubset :
        ∀ R : View × V,
          accepts R ∧
              outsideLinearList (fun R : View × V => R.2) B candidates R ∧
                globalOfView R.1 = g ∧ E R.2 →
            globalOfView R.1 = g ∧ E R.2 := by
      intro R hR
      exact ⟨hR.2.2.1, hR.2.2.2⟩
    exact (eventProb_mono hsubset).trans
      (product_leftFiber_pointMarginalDomination
        (View := View) (V := V) (fun view => globalOfView view = g) E)

end ProductGeometry

section FiniteFieldCertificate

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]
variable [Fintype Rand]

/--
The certificate for the Hadamard linearity test (`HadLintestCertificate`) obtained from
stitched-geometry data, the distance of the linear code over a finite field, and the stated
bounds relating `ε`, `δ` and `C`.
-/
def hadLintestCertificateOfStitchedSubspaceGeometry
    (B : V → K) (point : Rand → V) (accepts : Rand → Prop)
    {δ C ε : ℝ}
    (D : StitchedSubspaceGeometryData (K := K) (V := V)
      B point accepts
      (heavyLinearCandidates B (finiteGlobalExtractionThreshold (K := K) (V := V) ε)))
    (hδ_pos : 0 < δ)
    (hC_nonneg : 0 ≤ C)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hfield_tau :
      1 / (Fintype.card K : ℝ) ≤
        finiteGlobalExtractionThreshold (K := K) (V := V) ε ^ (2 : ℕ) / 2)
    (hcard_budget :
      2 / finiteGlobalExtractionThreshold (K := K) (V := V) ε ^ (2 : ℕ) ≤ C / δ ^ 3) :
    HadLintestCertificate (K := K) (V := V) (Rand := Rand) :=
  hadLintestCertificateOfStitchedGlobalExtraction
    (B := B) (point := point) (accepts := accepts)
    D.toGlobalExtractionData
    hδ_pos hC_nonneg hε_pos hε_budget hfield_tau hcard_budget

end FiniteFieldCertificate

end HadLintest

end

end PCP.DHK
