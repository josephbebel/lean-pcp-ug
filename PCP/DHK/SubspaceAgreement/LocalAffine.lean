import PCP.DHK.SubspaceAgreement.Geometry

/-!
# Local affine answers in the subspace-vs-point test

This file sets up the local objects of the subspace-vs-point test in the Hadamard linearity test
of Dinur–Harsha–Kindler: a sampler assigning an affine coset to each local view
(`AffineSubspaceSampler`), an affine-linear answer on each coset (`LocalAffineAnswers`), and the
test that compares the answer at a random point of the coset with a point table `B`.

`LocalAffineStitchingData` collects what a Moshkovitz–Raz style stitching theorem provides: a
global linear functional for each view that agrees with the local answer on accepted samples, and
point-marginal domination. From it the file builds `StitchedSubspaceGeometryData`
(`PCP.DHK.SubspaceAgreement.Geometry`), the extraction theorem, and a `HadLintestCertificate`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {K V View : Type*}

section LocalAffine

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]

/-- A subspace-vs-point sampler: each local view is the affine coset
`base view + direction view` of `V`. -/
structure AffineSubspaceSampler (K V View : Type*) [Field K] [AddCommGroup V] [Module K V] where
  base : View → V
  direction : View → Submodule K V

namespace AffineSubspaceSampler

variable (S : AffineSubspaceSampler K V View)

/-- Randomness of the subspace-vs-point test: a local view and a point in its affine coset. -/
def Rand : Type _ :=
  Σ view : View, AffineCoset (K := K) (S.base view) (S.direction view)

instance [Fintype View] : Fintype S.Rand := by
  classical
  unfold Rand
  infer_instance

/-- The ambient point queried by a random local view. -/
def point (R : S.Rand) : V :=
  R.2.1

end AffineSubspaceSampler

/-- Local affine-linear answers: on the coset of `view`, the answer is `x ↦ const view +
linear view (x - base view)`. -/
structure LocalAffineAnswers (S : AffineSubspaceSampler K V View) where
  const : View → K
  linear : ∀ view : View, S.direction view →ₗ[K] K

namespace LocalAffineAnswers

variable {S : AffineSubspaceSampler K V View}

/-- Evaluate the local affine-linear answer at the sampled point. -/
def value (A : LocalAffineAnswers S) (R : S.Rand) : K :=
  affineFunctionalOnCoset
    (K := K) (V := V)
    (S.base R.1) (S.direction R.1) (A.const R.1) (A.linear R.1) R.2

/-- The subspace-vs-point test accepts the sample `R` when the local answer at the sampled point
equals the point table `B` there. -/
def accepts (A : LocalAffineAnswers S) (B : V → K) (R : S.Rand) : Prop :=
  A.value R = B (S.point R)

end LocalAffineAnswers

/--
Stitching data for one subspace-vs-point test, in the form produced by a Moshkovitz–Raz style
stitching argument: a global linear functional `globalOfView view` for each view, agreeing with
the local answer at the sampled point whenever the test accepts, and point-marginal domination:
for each global `g` and point event `E`, the probability of accepting outside the list
`candidates` with stitched functional `g` and sampled point in `E` is at most `Pr_x[E x]`.
-/
structure LocalAffineStitchingData
    [Fintype View]
    (S : AffineSubspaceSampler K V View)
    (A : LocalAffineAnswers S)
    (B : V → K)
    (candidates : Finset (V →ₗ[K] K)) where
  globalOfView : View → V →ₗ[K] K
  local_eq_global_on_accept :
    ∀ R : S.Rand, A.accepts B R → A.value R = globalOfView R.1 (S.point R)
  pointMarginalDomination :
    ∀ (g : V →ₗ[K] K) (E : V → Prop),
      eventProb (fun R : S.Rand =>
        A.accepts B R ∧
          outsideLinearList S.point B candidates R ∧
            globalOfView R.1 = g ∧ E (S.point R)) ≤
        eventProb E

namespace LocalAffineStitchingData

variable [Fintype View]
variable {S : AffineSubspaceSampler K V View}
variable {A : LocalAffineAnswers S}
variable {B : V → K}
variable {candidates : Finset (V →ₗ[K] K)}

/-- The stitched subspace geometry data with `globalOf R = D.globalOfView R.1`. -/
def toStitchedSubspaceGeometryData
    (D : LocalAffineStitchingData S A B candidates) :
    StitchedSubspaceGeometryData (K := K) (V := V)
      B S.point (A.accepts B) candidates where
  globalOf := fun R => D.globalOfView R.1
  accepts_agrees := by
    intro R hacc
    have hB : A.value R = B (S.point R) := hacc
    have hG : A.value R = D.globalOfView R.1 (S.point R) :=
      D.local_eq_global_on_accept R hacc
    exact hB.symm.trans hG
  pointMarginalDomination := D.pointMarginalDomination

variable [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]

omit [Fintype K] [DecidableEq K] [Nonempty V] in
/-- Extraction: if the test accepts outside the list `candidates` with probability more than
`ε > 0`, some linear functional outside `candidates` agrees with `B` on at least a
`finiteGlobalExtractionThreshold ε = ε / |V →ₗ[K] K|` fraction of the points. -/
theorem extracts
    (D : LocalAffineStitchingData S A B candidates)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε :
      ε < eventProb (fun R : S.Rand =>
        A.accepts B R ∧ outsideLinearList S.point B candidates R)) :
    ∃ g : V →ₗ[K] K,
      finiteGlobalExtractionThreshold (K := K) (V := V) ε ≤ linearAgreementProb B g ∧
        g ∉ candidates := by
  exact D.toStitchedSubspaceGeometryData.extracts hε_pos hε

end LocalAffineStitchingData

end LocalAffine

section Certificate

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype View]
variable [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]

/--
The certificate for Lemma 6.11 of Dinur–Harsha–Kindler, with list
`heavyLinearCandidates B (finiteGlobalExtractionThreshold ε)`, built from local affine stitching
data for that list and the stated relations between `ε`, `δ`, `C` and `|K|`.
-/
def hadLintestCertificateOfLocalAffineStitching
    (S : AffineSubspaceSampler K V View)
    (A : LocalAffineAnswers S)
    (B : V → K)
    {δ C ε : ℝ}
    (D : LocalAffineStitchingData
      S A B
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
    HadLintestCertificate (K := K) (V := V) (Rand := S.Rand) :=
  hadLintestCertificateOfStitchedSubspaceGeometry
    (B := B) (point := S.point) (accepts := A.accepts B)
    D.toStitchedSubspaceGeometryData
    hδ_pos hC_nonneg hε_pos hε_budget hfield_tau hcard_budget

end Certificate

end HadLintest

end

end PCP.DHK
