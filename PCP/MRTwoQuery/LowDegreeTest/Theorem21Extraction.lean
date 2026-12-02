import PCP.MRLowDegree.Theorem21.Surface
import PCP.MRLowDegree.Theorem21.Patching

/-!
# Theorem 21 of Moshkovitz–Raz: thresholded extraction

Finite consequences of the low-degree-test soundness theorem, Theorem 21 of Moshkovitz–Raz (MR),
"Two Query PCP with Sub-Constant Error" (after Raz–Safra). Every result takes as hypothesis
`hMR21` the bound that Theorem 21 provides: the nonzero sampler accepts outside the canonical
list of `δ`-heavy degree-`≤ d0` polynomials with probability at most `C·δ`. That bound is proved
under field-size conditions as `PCP.MRLowDegree.Section9.theorem21_outside_heavy_accept_bound`.

From it we derive thresholded extraction (`LowDegreeExtractionAt`: a list with large outside
acceptance omits a heavy low-degree polynomial) and list-decoder certificates with list size
`2/δ`, for the nonzero sampler and for the full sampler of Figure 8. The full sampler also
draws `t₀ = 0`, which costs an extra `1/|F| ≤ δ`.
-/

namespace PCP.MRTwoQuery
open PCP.MRLowDegree PCP.MRTwoQuery
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F]
variable [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The extraction statement for the canonical heavy list itself. Its hypotheses `hMR21` and
`hout` contradict each other, so the conclusion holds vacuously; the proof derives `False`.
-/
theorem mrTheorem21_omitted_heavy_of_outside_heavy_accept_gt
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ)
    (hout :
      mrTheorem21ErrorConstant * δ <
        manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        δ ≤ lowDegreeAgreementProb B P ∧
          P ∉ (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates := by
  let H :=
    mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound
  have hbound :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A H.candidates ≤ mrTheorem21ErrorConstant * δ := by
    simpa [H] using hMR21
  exact False.elim ((not_lt_of_ge hbound) (by simpa [H] using hout))

/--
The bound `hMR21` with `mrTheorem21ErrorConstant` replaced by any larger constant `C`.
-/
theorem mrTheorem21_outside_heavy_accept_bound_of_errorConstant_le
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ C : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ)
    (hC : mrTheorem21ErrorConstant ≤ C) :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A
        (mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
      C * δ := by
  exact hMR21.trans (mul_le_mul_of_nonneg_right hC hδ_pos.le)

/--
Theorem 21 on the full Figure 8 sampler: from the nonzero-sampler bound `hMR21`, the full
sampler accepts outside the canonical heavy list with probability at most
`(mrTheorem21ErrorConstant + 1)·δ`. The extra `δ` bounds the `1/|F|` probability of `t₀ = 0`.
-/
theorem mrTheorem21_fullSampler_outside_heavy_accept_bound
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ) :
    manifoldLDTOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toManifoldLDTOracle
        (mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
      (mrTheorem21ErrorConstant + 1) * δ := by
  let H :=
    mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound
  have hnonzero :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A H.candidates ≤ mrTheorem21ErrorConstant * δ := by
    simpa [H] using hMR21
  have hcomparison :=
    manifoldLDTOutsideListAcceptProb_le_nonzero_add_inv_card
      (K := K) (F := F) (m := m) (d₀ := d0) B A H.candidates
  have hzero :
      1 / (Fintype.card F : ℝ) ≤ δ :=
    inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d0) hm hδ_bound
  calc
    manifoldLDTOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toManifoldLDTOracle H.candidates
        ≤ manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
            B A H.candidates + 1 / (Fintype.card F : ℝ) := hcomparison
    _ ≤ mrTheorem21ErrorConstant * δ + δ := by linarith
    _ = (mrTheorem21ErrorConstant + 1) * δ := by ring

/--
Thresholded extraction for the full Figure 8 sampler with error
`(mrTheorem21ErrorConstant + 1)·δ`, the extra `δ` covering the case `t₀ = 0`.
-/
theorem mrTheorem21FullSamplerExtractionAt
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ) :
    LowDegreeExtractionAt (K := F) (Rand := ManifoldLDTSample K F m)
      (n := m) B manifoldQuery
      (manifoldLDTAccepts B A.toManifoldLDTOracle)
      d0 δ ((mrTheorem21ErrorConstant + 1) * δ) := by
  refine LowDegreeExtractionAt.ofOutsideHeavyListBound
    (K := F) (Rand := ManifoldLDTSample K F m) (n := m)
    (point := manifoldQuery)
    (accepts := manifoldLDTAccepts B A.toManifoldLDTOracle)
    (H := mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound) ?_
  simpa [manifoldLDTOutsideListAcceptProb, manifoldLDTOutsideList, outsideLowDegreeList]
    using
      mrTheorem21_fullSampler_outside_heavy_accept_bound
        (K := K) (F := F) (m := m) (d0 := d0)
        B A hδ_pos hδ_lt_two hm hδ_bound hMR21

/--
If the nonzero sampler accepts outside the canonical heavy list with probability at most `C·δ`,
then thresholded extraction holds for every candidate list with error `C·δ`.
-/
theorem mrTheorem21ExtractionAtOfOutsideHeavyBound
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ C : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        C * δ) :
    LowDegreeExtractionAt (K := F) (Rand := ManifoldLDTNonzeroSample K F m)
      (n := m) B
      (manifoldNonzeroQuery (K := K) (F := F) (m := m))
      (manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A)
      d0 δ (C * δ) := by
  refine LowDegreeExtractionAt.ofOutsideHeavyListBound
    (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
    (point := manifoldNonzeroQuery (K := K) (F := F) (m := m))
    (accepts := manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A)
    (H := mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound) ?_
  simpa [manifoldNonzeroOutsideListAcceptProb, manifoldNonzeroOutsideList]
    using hMR21

/-- Thresholded extraction for the nonzero sampler with error `mrTheorem21ErrorConstant·δ`. -/
theorem mrTheorem21ExtractionAt
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ) :
    LowDegreeExtractionAt (K := F) (Rand := ManifoldLDTNonzeroSample K F m)
      (n := m) B
      (manifoldNonzeroQuery (K := K) (F := F) (m := m))
      (manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A)
      d0 δ (mrTheorem21ErrorConstant * δ) :=
  mrTheorem21ExtractionAtOfOutsideHeavyBound
    (K := K) (F := F) (m := m) (d0 := d0)
    B A hδ_pos hδ_lt_two hm hδ_bound
    hMR21

/--
Extraction for an arbitrary candidate list: if the nonzero sampler accepts outside the list
with probability greater than `C·δ`, the list omits a polynomial of total degree at most `d0`
that agrees with `B` on at least a `δ` fraction of points.
-/
theorem mrTheorem21_extract_omitted_heavy
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ C : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        C * δ)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hout :
      C * δ <
        manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A candidates) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧ δ ≤ lowDegreeAgreementProb B P ∧ P ∉ candidates := by
  exact
    (mrTheorem21ExtractionAtOfOutsideHeavyBound
      (K := K) (F := F) (m := m) (d0 := d0)
      B A hδ_pos hδ_lt_two hm hδ_bound hMR21).extracts
        candidates (by
          simpa [manifoldNonzeroOutsideListAcceptProb, manifoldNonzeroOutsideList]
            using hout)

/--
`mrTheorem21_extract_omitted_heavy` with `C = mrTheorem21ErrorConstant`.
-/
theorem mrTheorem21_extract_omitted_heavy_paper
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hout :
      mrTheorem21ErrorConstant * δ <
        manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A candidates) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧ δ ≤ lowDegreeAgreementProb B P ∧ P ∉ candidates := by
  exact
    (mrTheorem21ExtractionAt
      (K := K) (F := F) (m := m) (d0 := d0)
      B A hδ_pos hδ_lt_two hm hδ_bound hMR21).extracts
        candidates (by
          simpa [manifoldNonzeroOutsideListAcceptProb, manifoldNonzeroOutsideList]
            using hout)

/--
Extraction for the full Figure 8 sampler: if it accepts outside an arbitrary candidate list
with probability greater than `(mrTheorem21ErrorConstant + 1)·δ`, the list omits a
`δ`-heavy polynomial of total degree at most `d0`.
-/
theorem mrTheorem21_fullSampler_extract_omitted_heavy_paper
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (hout :
      (mrTheorem21ErrorConstant + 1) * δ <
        manifoldLDTOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A.toManifoldLDTOracle candidates) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧ δ ≤ lowDegreeAgreementProb B P ∧ P ∉ candidates := by
  exact
    (mrTheorem21FullSamplerExtractionAt
      (K := K) (F := F) (m := m) (d0 := d0)
      B A hδ_pos hδ_lt_two hm hδ_bound hMR21).extracts
        candidates (by
          simpa [manifoldLDTOutsideListAcceptProb, manifoldLDTOutsideList, outsideLowDegreeList]
            using hout)

/--
A list-decoder certificate for the nonzero sampler, with candidates the canonical heavy list,
list error `C·δ` and list size `2/δ`, built from the outside-heavy-list bound `hMR21`.
-/
def manifoldNonzeroLDTListDecoderCertificateOfTheorem21OutsideHeavyBound
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ C : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        C * δ) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTNonzeroSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two hm hδ_bound).candidates} F :=
  LowDegreeExtractionAt.listDecoderCertificateOfHeavyListPlotkinDelta
    (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
    (B := B)
    (point := manifoldNonzeroQuery (K := K) (F := F) (m := m))
    (accepts := manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A)
    (d := d0) (δ := δ) (C := C) (error := C * δ) (τ := δ)
    (mrTheorem21ExtractionAtOfOutsideHeavyBound
      (K := K) (F := F) (m := m) (d0 := d0)
      B A hδ_pos hδ_lt_two hm hδ_bound hMR21)
    (mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound)
    hδ_pos le_rfl le_rfl
    (degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d0) hm
      (lt_of_le_of_lt hδ_bound hδ_lt_two) hδ_bound)

/--
The list-decoder certificate for the nonzero sampler with list error
`mrTheorem21ErrorConstant·δ`.
-/
def manifoldNonzeroLDTListDecoderCertificateOfTheorem21
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTNonzeroSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two hm hδ_bound).candidates} F :=
  manifoldNonzeroLDTListDecoderCertificateOfTheorem21OutsideHeavyBound
    (K := K) (F := F) (m := m) (d0 := d0)
    B A hδ_pos hδ_lt_two hm hδ_bound
    hMR21

/--
A list-decoder certificate for the full Figure 8 sampler, with candidates the canonical heavy
list, list error `(mrTheorem21ErrorConstant + 1)·δ` and list size `2/δ`.
-/
def manifoldLDTListDecoderCertificateOfTheorem21
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two hm hδ_bound).candidates} F := by
  let H :=
    mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound
  refine H.toListDecoderCertificate
    (Rand := ManifoldLDTSample K F m)
    (listError := (mrTheorem21ErrorConstant + 1) * δ)
    (listSizeBudget := 2 / δ)
    manifoldQuery
    (manifoldLDTAccepts B A.toManifoldLDTOracle)
    ?outside ?card
  · have houtside :=
      mrTheorem21_fullSampler_outside_heavy_accept_bound
        (K := K) (F := F) (m := m) (d0 := d0)
        B A hδ_pos hδ_lt_two hm hδ_bound hMR21
    simpa [H, manifoldLDTOutsideListAcceptProb, manifoldLDTOutsideList,
      outsideLowDegreeList] using houtside
  · have hdegreeField :
        (d0 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
      degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
        (K := K) (F := F) (m := m) (d := d0) hm
        (lt_of_le_of_lt hδ_bound hδ_lt_two) hδ_bound
    simpa [H] using H.card_le_two_div_tau hδ_pos hdegreeField

end

end
end PCP.MRTwoQuery
