import PCP.MRLowDegree.Section7.Selection.AgreementExtractor
import PCP.MRLowDegree.Section8.GoingUp.OffDiagonalEndpoint
import PCP.MRLowDegree.Section8.GoingUp.OffDiagonalSpotting
import PCP.MRLowDegree.DimensionInduction.GoingUp.Theorem21Budget

/-!
# Off-diagonal list decoding with large-clique polynomial candidates

This file proves the off-diagonal list-decoding statements of Sections 7–8 of Moshkovitz–Raz
(MR), *Sub-constant error low degree test of almost-linear size*, with the polynomial
candidates produced by the large-clique theorem (Lemma 7.3): under the Section 8 budget there is
a hyperplane-pair list certificate containing a heavy polynomial candidate. The geometry enters
only through pairwise cut agreement models for the large components; the clique structure of a
large component of the loopless off-diagonal graph is handled here.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability

noncomputable section

variable {Core Point K Ambient Direction Slice Rest : Type*}

namespace ComponentLargeClique

section Endpoint

variable [Field K] [AddCommGroup Ambient] [Module K Ambient]
variable [Fintype Core] [Nonempty Core]
variable [Fintype Point] [Nonempty Point]
variable [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
variable [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
variable [DecidableEq Rest] [Fintype K] [DecidableEq K]

/--
Off-diagonal list decoding of the MR going-up step, in the bad-or-zero form, with large-clique
polynomial candidates: the hyperplane-pair list certificate contains a polynomial `Q` with
`τ ≤ global Q`.

Compared to
`exists_heavy_candidate_of_offDiagonal_bad_or_zero_cliqueCandidates_mrSampler`,
this theorem has no abstract component `hcliqueCandidate` hypothesis.
The only large-clique geometry input is the family of pairwise cut agreement models
`hmodels`; the extractor in `PCP.MRLowDegree.Section7.Selection.AgreementExtractor`
turns those models and component clique consistency into the coordinate/cut
agreement data needed by MR Lemma 7.3.
-/
theorem exists_heavy_polynomial_candidate_of_offDiagonal_bad_or_zero_mrSampler
    [FiniteDimensional K Ambient]
    (dir : Direction → Submodule K Ambient)
    (hdir_codim : ∀ d : Direction, Module.finrank K (Ambient ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {polyDeg : ℕ}
    (success : Core → Direction × Slice → Point → Prop)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (density :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K →
        (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → ℝ)
    (global : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K → ℝ)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (BadAT ZeroAT :
      Direction × Slice → Direction × Slice → Direction × Slice → Prop)
    {βAT ζAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : Direction × Slice, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨ ZeroAT u v w)
    (hBadAT :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        eventProb (BadAT u v) ≤ βAT)
    (hZeroAT :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        eventProb (ZeroAT u v) ≤ ζAT)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : βAT + ζAT ≤ α ^ (2 : ℕ))
    (hδPair : 8 * α ≤ δPair)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (hmodels :
      ∀ {Efinal : Direction × Slice → Direction × Slice → Prop}
        {i : Finset (Direction × Slice)},
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
            ∀ F : SelectedRichTransverseFamilies
                (K := K) (V := Ambient) dir i (2 * polyDeg),
              SelectedRichTransverseFamilies.PairwiseCutAgreementModel
                (K := K) (V := Ambient) (Rest := Rest) F targetPoly Consistent)
    (BadGeom BadPoly :
      (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → Prop)
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
        (sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice))),
        pairSampleExplains
            (Core := Core) (Point := Point)
            (largeCliquePolynomialExplains (Rest := Rest) targetPoly) Q sample →
          level ≤ density Q sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice)),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Probability.avg (fun sample :
            (Core × Point) × ((Direction × Slice) × (Direction × Slice)) =>
          (density Q sample - global Q) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent)
        (largeCliquePolynomialExplains (Rest := Rest) targetPoly) δPair,
      ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Q ∈ cert.candidates ∧ τ ≤ global Q := by
  have hδPair_pos : 0 < δPair := by
    have hδ4_pos : 0 < δPair / 4 :=
      delta_div_four_pos_of_largeClique_threshold
        (Direction := Direction) (Slice := Slice) (d := polyDeg)
        hlargeCliqueThreshold
    linarith
  exact exists_heavy_candidate_of_offDiagonal_bad_or_zero_cliqueCandidates_mrSampler
    (Core := Core) (Point := Point) (V := Direction × Slice)
    (Candidate := MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    success Consistent
    (largeCliquePolynomialExplains (Rest := Rest) targetPoly) density global
    hsymmConsistent BadAT ZeroAT hcoverAT hBadAT hZeroAT
    hα_nonneg hAT_budget hδPair_pos hδPair
    (fun Efinal _hdesc _hpart i hi hclique =>
      exists_largeCliquePolynomialCandidate_for_component_from_pairwiseCutModels
        (K := K) (V := Ambient) (Direction := Direction) (Slice := Slice)
        (Rest := Rest) dir hdir_codim hdir_inj
        hlargeCliqueThreshold hi targetPoly Consistent hsymmConsistent
        (hmodels (Efinal := Efinal) (i := i) hi) hclique)
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar

/--
The bad-or-zero off-diagonal list decoding with large-clique polynomial candidates, with the
bad-geometry and zero events bounded by cardinalities inside the finite sampled hyperplane
family, as in the paper.
-/
theorem exists_heavy_polynomial_candidate_of_offDiagonal_bad_or_zero_card_mrSampler
    [FiniteDimensional K Ambient]
    (dir : Direction → Submodule K Ambient)
    (hdir_codim : ∀ d : Direction, Module.finrank K (Ambient ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {polyDeg : ℕ}
    (success : Core → Direction × Slice → Point → Prop)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (density :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K →
        (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → ℝ)
    (global : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K → ℝ)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (BadAT ZeroAT :
      Direction × Slice → Direction × Slice → Direction × Slice → Prop)
    {βAT ζAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : Direction × Slice, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨ ZeroAT u v w)
    (hBadAT :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card (Direction × Slice) : ℝ))
    (hZeroAT :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (ZeroAT u v) : ℝ) ≤
          ζAT * (Fintype.card (Direction × Slice) : ℝ))
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : βAT + ζAT ≤ α ^ (2 : ℕ))
    (hδPair : 8 * α ≤ δPair)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (hmodels :
      ∀ {Efinal : Direction × Slice → Direction × Slice → Prop}
        {i : Finset (Direction × Slice)},
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
            ∀ F : SelectedRichTransverseFamilies
                (K := K) (V := Ambient) dir i (2 * polyDeg),
              SelectedRichTransverseFamilies.PairwiseCutAgreementModel
                (K := K) (V := Ambient) (Rest := Rest) F targetPoly Consistent)
    (BadGeom BadPoly :
      (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → Prop)
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
        (sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice))),
        pairSampleExplains
            (Core := Core) (Point := Point)
            (largeCliquePolynomialExplains (Rest := Rest) targetPoly) Q sample →
          level ≤ density Q sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice)),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Probability.avg (fun sample :
            (Core × Point) × ((Direction × Slice) × (Direction × Slice)) =>
          (density Q sample - global Q) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent)
        (largeCliquePolynomialExplains (Rest := Rest) targetPoly) δPair,
      ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Q ∈ cert.candidates ∧ τ ≤ global Q := by
  have hδPair_pos : 0 < δPair := by
    have hδ4_pos : 0 < δPair / 4 :=
      delta_div_four_pos_of_largeClique_threshold
        (Direction := Direction) (Slice := Slice) (d := polyDeg)
        hlargeCliqueThreshold
    linarith
  exact exists_heavy_candidate_of_offDiagonal_bad_or_zero_card_cliqueCandidates_mrSampler
    (Core := Core) (Point := Point) (V := Direction × Slice)
    (Candidate := MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    success Consistent
    (largeCliquePolynomialExplains (Rest := Rest) targetPoly) density global
    hsymmConsistent BadAT ZeroAT hcoverAT hBadAT hZeroAT
    hα_nonneg hAT_budget hδPair_pos hδPair
    (fun Efinal _hdesc _hpart i hi hclique =>
      exists_largeCliquePolynomialCandidate_for_component_from_pairwiseCutModels
        (K := K) (V := Ambient) (Direction := Direction) (Slice := Slice)
        (Rest := Rest) dir hdir_codim hdir_inj
        hlargeCliqueThreshold hi targetPoly Consistent hsymmConsistent
        (hmodels (Efinal := Efinal) (i := i) hi) hclique)
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar

/--
Off-diagonal list decoding of the MR going-up step, in the polynomial-spotting form, with
large-clique polynomial candidates.

Instead of an abstract `ZeroAT` event as in
`exists_heavy_polynomial_candidate_of_offDiagonal_bad_or_zero_mrSampler`, common neighbors of an
inconsistent pair are covered by bad geometry or by vanishing of a nonzero bounded-degree
discrepancy polynomial at the sampled spotting point.
-/
theorem exists_heavy_polynomial_candidate_of_offDiagonal_spotting_mrSampler
    [FiniteDimensional K Ambient]
    (dir : Direction → Submodule K Ambient)
    (hdir_codim : ∀ d : Direction, Module.finrank K (Ambient ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {polyDeg spotDim spotDeg : ℕ}
    (success : Core → Direction × Slice → Point → Prop)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (density :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K →
        (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → ℝ)
    (global : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K → ℝ)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (BadAT :
      Direction × Slice → Direction × Slice → Direction × Slice → Prop)
    (spotPoint :
      Direction × Slice → Direction × Slice → Direction × Slice → Fin spotDim → K)
    (discrepancy :
      Direction × Slice → Direction × Slice → MvPolynomial (Fin spotDim) K)
    {βAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : Direction × Slice, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        eventProb (BadAT u v) ≤ βAT)
    (hpoint :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ spotDeg)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (spotDeg : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair : 8 * α ≤ δPair)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (hmodels :
      ∀ {Efinal : Direction × Slice → Direction × Slice → Prop}
        {i : Finset (Direction × Slice)},
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
            ∀ F : SelectedRichTransverseFamilies
                (K := K) (V := Ambient) dir i (2 * polyDeg),
              SelectedRichTransverseFamilies.PairwiseCutAgreementModel
                (K := K) (V := Ambient) (Rest := Rest) F targetPoly Consistent)
    (BadGeom BadPoly :
      (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → Prop)
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
        (sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice))),
        pairSampleExplains
            (Core := Core) (Point := Point)
            (largeCliquePolynomialExplains (Rest := Rest) targetPoly) Q sample →
          level ≤ density Q sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice)),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Probability.avg (fun sample :
            (Core × Point) × ((Direction × Slice) × (Direction × Slice)) =>
          (density Q sample - global Q) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent)
        (largeCliquePolynomialExplains (Rest := Rest) targetPoly) δPair,
      ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Q ∈ cert.candidates ∧ τ ≤ global Q := by
  have hδPair_pos : 0 < δPair := by
    have hδ4_pos : 0 < δPair / 4 :=
      delta_div_four_pos_of_largeClique_threshold
        (Direction := Direction) (Slice := Slice) (d := polyDeg)
        hlargeCliqueThreshold
    linarith
  exact exists_heavy_candidate_of_offDiagonal_spotting_cliqueCandidates_mrSampler
    (Core := Core) (Point := Point) (V := Direction × Slice)
    (Candidate := MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (K := K) (n := spotDim) (d := spotDeg)
    success Consistent
    (largeCliquePolynomialExplains (Rest := Rest) targetPoly) density global
    hsymmConsistent BadAT spotPoint discrepancy
    hcoverAT hBadAT hpoint hdisc_ne hdisc_deg
    hα_nonneg hAT_budget hδPair_pos hδPair
    (fun Efinal _hdesc _hpart i hi hclique =>
      exists_largeCliquePolynomialCandidate_for_component_from_pairwiseCutModels
        (K := K) (V := Ambient) (Direction := Direction) (Slice := Slice)
        (Rest := Rest) dir hdir_codim hdir_inj
        hlargeCliqueThreshold hi targetPoly Consistent hsymmConsistent
        (hmodels (Efinal := Efinal) (i := i) hi) hclique)
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar

/--
Cardinality bad-geometry form of
`exists_heavy_polynomial_candidate_of_offDiagonal_spotting_mrSampler`, the form closest to the
MR hyperplane incidence estimates: for each inconsistent pair, the bad common-neighbor event is
bounded as a count over the finite vertex family.
-/
theorem exists_heavy_polynomial_candidate_of_offDiagonal_spotting_card_mrSampler
    [FiniteDimensional K Ambient]
    (dir : Direction → Submodule K Ambient)
    (hdir_codim : ∀ d : Direction, Module.finrank K (Ambient ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {polyDeg spotDim spotDeg : ℕ}
    (success : Core → Direction × Slice → Point → Prop)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (density :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K →
        (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → ℝ)
    (global : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K → ℝ)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (BadAT :
      Direction × Slice → Direction × Slice → Direction × Slice → Prop)
    (spotPoint :
      Direction × Slice → Direction × Slice → Direction × Slice → Fin spotDim → K)
    (discrepancy :
      Direction × Slice → Direction × Slice → MvPolynomial (Fin spotDim) K)
    {βAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : Direction × Slice, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card (Direction × Slice) : ℝ))
    (hpoint :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ spotDeg)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (spotDeg : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair : 8 * α ≤ δPair)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (hmodels :
      ∀ {Efinal : Direction × Slice → Direction × Slice → Prop}
        {i : Finset (Direction × Slice)},
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
            ∀ F : SelectedRichTransverseFamilies
                (K := K) (V := Ambient) dir i (2 * polyDeg),
              SelectedRichTransverseFamilies.PairwiseCutAgreementModel
                (K := K) (V := Ambient) (Rest := Rest) F targetPoly Consistent)
    (BadGeom BadPoly :
      (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → Prop)
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
        (sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice))),
        pairSampleExplains
            (Core := Core) (Point := Point)
            (largeCliquePolynomialExplains (Rest := Rest) targetPoly) Q sample →
          level ≤ density Q sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice)),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Probability.avg (fun sample :
            (Core × Point) × ((Direction × Slice) × (Direction × Slice)) =>
          (density Q sample - global Q) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent)
        (largeCliquePolynomialExplains (Rest := Rest) targetPoly) δPair,
      ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Q ∈ cert.candidates ∧ τ ≤ global Q := by
  have hδPair_pos : 0 < δPair := by
    have hδ4_pos : 0 < δPair / 4 :=
      delta_div_four_pos_of_largeClique_threshold
        (Direction := Direction) (Slice := Slice) (d := polyDeg)
        hlargeCliqueThreshold
    linarith
  exact exists_heavy_candidate_of_offDiagonal_spotting_card_cliqueCandidates_mrSampler
    (Core := Core) (Point := Point) (V := Direction × Slice)
    (Candidate := MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (K := K) (n := spotDim) (d := spotDeg)
    success Consistent
    (largeCliquePolynomialExplains (Rest := Rest) targetPoly) density global
    hsymmConsistent BadAT spotPoint discrepancy
    hcoverAT hBadAT hpoint hdisc_ne hdisc_deg
    hα_nonneg hAT_budget hδPair_pos hδPair
    (fun Efinal _hdesc _hpart i hi hclique =>
      exists_largeCliquePolynomialCandidate_for_component_from_pairwiseCutModels
        (K := K) (V := Ambient) (Direction := Direction) (Slice := Slice)
        (Rest := Rest) dir hdir_codim hdir_inj
        hlargeCliqueThreshold hi targetPoly Consistent hsymmConsistent
        (hmodels (Efinal := Efinal) (i := i) hi) hclique)
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar

/--
The cardinality spotting form of the off-diagonal list decoding, with the MR Theorem 21
subfield-sampler budget absorbed into the displayed lower bound on `δ`.

Compared with
`exists_heavy_polynomial_candidate_of_offDiagonal_spotting_card_mrSampler`,
this theorem has no abstract variance scale `H`: the variance input is
the Corollary 5.6 scale `1 / |Base|`, and the remaining hypothesis is the paper's budget with
`2δ / ε²`.
-/
theorem exists_heavy_polynomial_candidate_of_offDiagonal_spotting_card_mrTheorem21Budget
    {Base : Type*} [Field Base] [Fintype Base] [Algebra Base K]
    [FiniteDimensional K Ambient]
    (dir : Direction → Submodule K Ambient)
    (hdir_codim : ∀ d : Direction, Module.finrank K (Ambient ⧸ dir d) = 1)
    (hdir_inj : Function.Injective dir)
    {polyDeg spotDim spotDeg : ℕ}
    (success : Core → Direction × Slice → Point → Prop)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (density :
      MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K →
        (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → ℝ)
    (global : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K → ℝ)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (BadAT :
      Direction × Slice → Direction × Slice → Direction × Slice → Prop)
    (spotPoint :
      Direction × Slice → Direction × Slice → Direction × Slice → Fin spotDim → K)
    (discrepancy :
      Direction × Slice → Direction × Slice → MvPolynomial (Fin spotDim) K)
    {βAT α δPair level τ ε γ βGeom ζPoly δ : ℝ}
    {m dMR : ℕ}
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound Base K m dMR ≤ δ)
    (hcoverAT :
      ∀ u v w : Direction × Slice, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card (Direction × Slice) : ℝ))
    (hpoint :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : Direction × Slice, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ spotDeg)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (spotDeg : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair : 8 * α ≤ δPair)
    (hlargeCliqueThreshold :
      ((2 * polyDeg : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δPair / 4)
    (hmodels :
      ∀ {Efinal : Direction × Slice → Direction × Slice → Prop}
        {i : Finset (Direction × Slice)},
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
            ∀ F : SelectedRichTransverseFamilies
                (K := K) (V := Ambient) dir i (2 * polyDeg),
              SelectedRichTransverseFamilies.PairwiseCutAgreementModel
                (K := K) (V := Ambient) (Rest := Rest) F targetPoly Consistent)
    (BadGeom BadPoly :
      (Core × Point) × ((Direction × Slice) × (Direction × Slice)) → Prop)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
        (sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice))),
        pairSampleExplains
            (Core := Core) (Point := Point)
            (largeCliquePolynomialExplains (Rest := Rest) targetPoly) Q sample →
          level ≤ density Q sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × ((Direction × Slice) × (Direction × Slice)),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (2 * δ / ε ^ (2 : ℕ)) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Probability.avg (fun sample :
            (Core × Point) × ((Direction × Slice) × (Direction × Slice)) =>
          (density Q sample - global Q) ^ (2 : ℕ)) ≤
            1 / (Fintype.card Base : ℝ)) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent)
        (largeCliquePolynomialExplains (Rest := Rest) targetPoly) δPair,
      ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
        Q ∈ cert.candidates ∧ τ ≤ global Q := by
  have hδPair_pos : 0 < δPair := by
    have hδ4_pos : 0 < δPair / 4 :=
      delta_div_four_pos_of_largeClique_threshold
        (Direction := Direction) (Slice := Slice) (d := polyDeg)
        hlargeCliqueThreshold
    linarith
  have hH_pos : 0 < (Fintype.card Base : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Base)
  have hrawBudget :
      (4 / δPair) *
          (1 / ((Fintype.card Base : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly) := by
    have hbudget_le :=
      subfieldLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
        (K := Base) (F := K) (m := m) (d := dMR)
        hm hδ_bound hε_pos
    have hfactor_nonneg : 0 ≤ 4 / δPair := by
      positivity
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hbudget_le hfactor_nonneg) hBudget
  exact
    exists_heavy_polynomial_candidate_of_offDiagonal_spotting_card_mrSampler
      (K := K) (Ambient := Ambient) (Direction := Direction) (Slice := Slice)
      (Rest := Rest) (Core := Core) (Point := Point)
      (dir := dir) hdir_codim hdir_inj
      (polyDeg := polyDeg) (spotDim := spotDim) (spotDeg := spotDeg)
      success Consistent targetPoly density global hsymmConsistent
      BadAT spotPoint discrepancy hcoverAT hBadAT hpoint hdisc_ne hdisc_deg
      hα_nonneg hAT_budget hδPair hlargeCliqueThreshold hmodels
      BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
      hExplains_le_density hnonedge_bad hBadGeom hBadPoly hrawBudget hvar

end Endpoint

end ComponentLargeClique

end

end
end PCP.MRLowDegree
