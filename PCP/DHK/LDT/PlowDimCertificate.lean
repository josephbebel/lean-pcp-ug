import PCP.DHK.LDT.SubspaceCertificate
import PCP.MRLowDegree.Theorems

/-!
# Low-degree test certificates from the Moshkovitz–Raz subspace-vs-point test

This file restates the list-decoding clause of Theorem 2 (subspace vs. point soundness) of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*
(`PCP.MRLowDegree.subspaceVsPoint_soundness_listDecoding_fully_unconditional`), in the two forms
used by the Reed–Muller soundness argument of Dinur–Harsha–Kindler (DHK): a
`ExternalIngredients.ListDecoderCertificate` and the thresholded extraction property
`LowDegreeExtractionAt`. Both are stated for the accept predicate `manifoldNonzeroLDTAccepts` of
the low-degree manifold test, run with the oracle that a deterministic subspace-vs-point
("SpacePoint") oracle induces.
-/

namespace PCP.DHK
namespace ReedMuller
open PCP.MRLowDegree.ReedMuller Codes Probability Codes.ReedMuller

open scoped BigOperators
open PCP.MRLowDegree

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The list-decoding gap `δ' = δcov - 2 √(d₀/|F|) - c · Δ` of the Moshkovitz–Raz subspace-vs-point
theorem, where `c = mrSubspacePointSoundnessConstant` and `Δ = mrTheorem21DeltaLowerBound K F m d0`.
In the theorems below the list has at most `2/δ'` elements, and in the extraction form each
listed polynomial agrees with the point word on at least a `δ'` fraction of points.
-/
def subspaceVsPointListDeltaPrime
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) (δcov : ℝ) : ℝ :=
  δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) -
    mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 -
      Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))

/--
The low-degree manifold oracle induced by a deterministic SpacePoint oracle accepts a sample
exactly when the subspace value at the sampled point equals the point word there.
-/
theorem manifoldNonzeroLDTAccepts_toLowDegreeManifoldLDTOracle_iff_spacePointConsistency
    (A : DeterministicSpacePointOracle K F m d0)
    (B : ManifoldAmbient F m → F)
    (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
        A.toLowDegreeManifoldLDTOracle R ↔
      (PCP.MRLowDegree.spacePointSystemOfOracle
          (K := K) (F := F) (m := m) (d0 := d0) A).localVal R =
        B ((PCP.MRLowDegree.spacePointSystemOfOracle
          (K := K) (F := F) (m := m) (d0 := d0) A).pt R) := by
  classical
  unfold manifoldNonzeroLDTAccepts manifoldNonzeroOracleValue
  rw [DeterministicSpacePointOracle.eval_toLowDegreeManifoldLDTOracle]
  rfl

/--
Subspace-vs-point list decoding (Moshkovitz–Raz Theorem 2) as a list-decoder certificate: under
the field-size hypotheses and `√(d₀/|F|) < δcov < 1`, `2 √(d₀/|F|) ≤ δ'`, `0 < δ'`, there is a
list `L` of polynomials of total degree at most `d₀` and a certificate over
`ManifoldLDTNonzeroSample K F m` with list error `δcov` and list-size bound `2/δ'`, where
`δ' = subspaceVsPointListDeltaPrime K F m d0 δcov`.
-/
theorem exists_subspaceVsPoint_listDecoderCertificate_fully_unconditional
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0)
    (B : ManifoldAmbient F m → F)
    {δcov : ℝ}
    (hδ_lo : Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hδ' :
      2 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        subspaceVsPointListDeltaPrime K F m d0 δcov)
    (hδ'_pos : 0 < subspaceVsPointListDeltaPrime K F m d0 δcov) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      ∃ C : ExternalIngredients.ListDecoderCertificate
          (ManifoldLDTNonzeroSample K F m)
          {Q : MvPolynomial (Fin m) F // Q ∈ L} F,
        C.listError = δcov ∧
        C.listSizeBudget = 2 / subspaceVsPointListDeltaPrime K F m d0 δcov ∧
        (∀ Q ∈ L, Q.totalDegree ≤ d0) := by
  classical
  let S : PCP.SubspaceLDTSystem F m :=
    PCP.MRLowDegree.spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A
  obtain ⟨L, hLcard, hLdeg, hcover⟩ :=
    PCP.MRLowDegree.subspaceVsPoint_soundness_listDecoding_fully_unconditional
      (K := K) (F := F) (m := m) (d0 := d0)
      hm3 hd0 hK hFreg A hfield B
      hδ_lo hδ_hi
      (by simpa [subspaceVsPointListDeltaPrime, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using hδ')
      (by simpa [subspaceVsPointListDeltaPrime, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using hδ'_pos)
  let C :
      ExternalIngredients.ListDecoderCertificate
        S.Ω {Q : MvPolynomial (Fin m) F // Q ∈ L} F :=
    S.listDecoderCertificateOfCoverage B L
      (listError := δcov)
      (listSizeBudget := 2 / subspaceVsPointListDeltaPrime K F m d0 δcov)
      (by
        dsimp [S]
        exact hcover)
      (by
        dsimp [subspaceVsPointListDeltaPrime] at hLcard ⊢
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hLcard)
  exact ⟨L, C, rfl, rfl, hLdeg⟩

/--
The list-decoder certificate for the accept predicate `manifoldNonzeroLDTAccepts`, built from a
coverage bound: if with probability at least `1 - listError` the sample is inconsistent or
explained by some polynomial of `L`, then accepting with a value off every polynomial of `L` has
probability at most `listError`.
-/
def manifoldNonzeroListDecoderCertificateOfSpacePointCoverage
    (A : DeterministicSpacePointOracle K F m d0)
    (B : ManifoldAmbient F m → F)
    (L : Finset (MvPolynomial (Fin m) F))
    {listError listSizeBudget : ℝ}
    (hcover :
      1 - listError ≤ eventProb (fun R :
          (PCP.MRLowDegree.spacePointSystemOfOracle
            (K := K) (F := F) (m := m) (d0 := d0) A).Ω =>
        ¬ ((PCP.MRLowDegree.spacePointSystemOfOracle
              (K := K) (F := F) (m := m) (d0 := d0) A).localVal R =
            B ((PCP.MRLowDegree.spacePointSystemOfOracle
              (K := K) (F := F) (m := m) (d0 := d0) A).pt R)) ∨
          ∃ Q ∈ L,
            (PCP.MRLowDegree.spacePointSystemOfOracle
              (K := K) (F := F) (m := m) (d0 := d0) A).subExplains Q R))
    (hcard : (L.card : ℝ) ≤ listSizeBudget) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTNonzeroSample K F m)
      {Q : MvPolynomial (Fin m) F // Q ∈ L} F where
  accepts := fun R =>
    manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
      A.toLowDegreeManifoldLDTOracle R
  observed := fun R => B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R)
  candidateValue := fun Q R =>
    MvPolynomial.eval (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) Q.1
  listError := listError
  listSizeBudget := listSizeBudget
  outsideListBound := by
    classical
    let S : PCP.SubspaceLDTSystem F m :=
      PCP.MRLowDegree.spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A
    let cover : ManifoldLDTNonzeroSample K F m → Prop := fun R =>
      ¬ (S.localVal R = B (S.pt R)) ∨ ∃ Q ∈ L, S.subExplains Q R
    have houtside_subset :
        ∀ R : ManifoldLDTNonzeroSample K F m,
          manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
              A.toLowDegreeManifoldLDTOracle R ∧
              ListSoundness.missesAll
                (fun R => B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R))
                (fun Q : {Q : MvPolynomial (Fin m) F // Q ∈ L} =>
                  fun R =>
                    MvPolynomial.eval
                      (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) Q.1)
                R →
            ¬ cover R := by
      intro R hR hcov
      have hcons : S.localVal R = B (S.pt R) := by
        simpa [S] using
          (manifoldNonzeroLDTAccepts_toLowDegreeManifoldLDTOracle_iff_spacePointConsistency
            (K := K) (F := F) (m := m) (d0 := d0) A B R).mp hR.1
      rcases hcov with hnot | hexpl
      · exact hnot hcons
      · rcases hexpl with ⟨Q, hQ, hSQ⟩
        have hval : B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) =
            MvPolynomial.eval (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) Q := by
          simpa [S, PCP.MRLowDegree.spacePointSystemOfOracle, manifoldNonzeroQuery] using
            hcons.symm.trans (S.subExplains_pt Q R hSQ).symm
        exact hR.2 ⟨Q, hQ⟩ hval
    have hnot_cover :
        eventProb (fun R : ManifoldLDTNonzeroSample K F m => ¬ cover R) ≤
          listError := by
      have hnot_eq :
          eventProb (fun R : ManifoldLDTNonzeroSample K F m => ¬ cover R) =
            1 - eventProb cover :=
        eventProb_not_eq_one_sub cover
      have hcover_cover : 1 - listError ≤ eventProb cover := by
        exact hcover
      rw [hnot_eq]
      nlinarith
    exact (eventProb_mono houtside_subset).trans hnot_cover
  card_bound := by
    classical
    simpa using hcard

/--
The coverage bound of `manifoldNonzeroListDecoderCertificateOfSpacePointCoverage` gives
thresholded extraction (`LowDegreeExtractionAt`) with error `listError`, at any threshold `τ` met
by every polynomial of `L` (all of total degree at most `d`).
-/
theorem manifoldNonzeroLowDegreeExtractionAtOfSpacePointCoverage
    (A : DeterministicSpacePointOracle K F m d0)
    (B : ManifoldAmbient F m → F)
    (L : Finset (MvPolynomial (Fin m) F))
    {d : ℕ} {τ listError : ℝ}
    (hcover :
      1 - listError ≤ eventProb (fun R :
          (PCP.MRLowDegree.spacePointSystemOfOracle
            (K := K) (F := F) (m := m) (d0 := d0) A).Ω =>
        ¬ ((PCP.MRLowDegree.spacePointSystemOfOracle
              (K := K) (F := F) (m := m) (d0 := d0) A).localVal R =
            B ((PCP.MRLowDegree.spacePointSystemOfOracle
              (K := K) (F := F) (m := m) (d0 := d0) A).pt R)) ∨
          ∃ Q ∈ L,
            (PCP.MRLowDegree.spacePointSystemOfOracle
              (K := K) (F := F) (m := m) (d0 := d0) A).subExplains Q R))
    (hdeg : ∀ Q ∈ L, Q.totalDegree ≤ d)
    (hheavy : ∀ Q ∈ L, τ ≤ PCP.pointAgreementOracle B Q) :
    LowDegreeExtractionAt
      (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
      B (manifoldNonzeroQuery (K := K) (F := F) (m := m))
      (fun R =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R)
      d τ listError where
  extracts := by
    classical
    intro candidates hgt
    by_contra hnone
    let S : PCP.SubspaceLDTSystem F m :=
      PCP.MRLowDegree.spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A
    let cover : ManifoldLDTNonzeroSample K F m → Prop := fun R =>
      ¬ (S.localVal R = B (S.pt R)) ∨ ∃ Q ∈ L, S.subExplains Q R
    have hnot_cover :
        eventProb (fun R : ManifoldLDTNonzeroSample K F m => ¬ cover R) ≤
          listError := by
      have hnot_eq :
          eventProb (fun R : ManifoldLDTNonzeroSample K F m => ¬ cover R) =
            1 - eventProb cover :=
        eventProb_not_eq_one_sub cover
      have hcover_cover : 1 - listError ≤ eventProb cover := by
        exact hcover
      rw [hnot_eq]
      nlinarith
    have houtside_subset :
        ∀ R : ManifoldLDTNonzeroSample K F m,
          manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
              A.toLowDegreeManifoldLDTOracle R ∧
              ReedMuller.outsideLowDegreeList
                (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B
                candidates R →
            ¬ cover R := by
      intro R hR hcov
      have hcons : S.localVal R = B (S.pt R) := by
        simpa [S] using
          (manifoldNonzeroLDTAccepts_toLowDegreeManifoldLDTOracle_iff_spacePointConsistency
            (K := K) (F := F) (m := m) (d0 := d0) A B R).mp hR.1
      rcases hcov with hnot | hexpl
      · exact hnot hcons
      · rcases hexpl with ⟨Q, hQ, hSQ⟩
        have hQmem : Q ∈ candidates := by
          by_contra hQnot
          exact hnone ⟨Q, hdeg Q hQ, hheavy Q hQ, hQnot⟩
        have hval : B (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) =
            MvPolynomial.eval (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) Q := by
          simpa [S, PCP.MRLowDegree.spacePointSystemOfOracle, manifoldNonzeroQuery] using
            hcons.symm.trans (S.subExplains_pt Q R hSQ).symm
        exact hR.2 Q hQmem hval
    have hle :
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
              A.toLowDegreeManifoldLDTOracle R ∧
            ReedMuller.outsideLowDegreeList
              (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B
              candidates R) ≤
          listError :=
      (eventProb_mono houtside_subset).trans hnot_cover
    exact not_lt_of_ge hle hgt

/--
Subspace-vs-point list decoding (Moshkovitz–Raz Theorem 2) as a list-decoder certificate for the
accept predicate `manifoldNonzeroLDTAccepts`, with the same list error `δcov`, list-size bound
`2/δ'` and degree bound `d₀` as
`exists_subspaceVsPoint_listDecoderCertificate_fully_unconditional`.
-/
theorem exists_manifoldNonzero_listDecoderCertificate_fully_unconditional
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0)
    (B : ManifoldAmbient F m → F)
    {δcov : ℝ}
    (hδ_lo : Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hδ' :
      2 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        subspaceVsPointListDeltaPrime K F m d0 δcov)
    (hδ'_pos : 0 < subspaceVsPointListDeltaPrime K F m d0 δcov) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      ∃ C : ExternalIngredients.ListDecoderCertificate
          (ManifoldLDTNonzeroSample K F m)
          {Q : MvPolynomial (Fin m) F // Q ∈ L} F,
        C.listError = δcov ∧
        C.listSizeBudget = 2 / subspaceVsPointListDeltaPrime K F m d0 δcov ∧
        (∀ Q ∈ L, Q.totalDegree ≤ d0) := by
  classical
  obtain ⟨L, hLcard, hLdeg, hcover⟩ :=
    PCP.MRLowDegree.subspaceVsPoint_soundness_listDecoding_fully_unconditional
      (K := K) (F := F) (m := m) (d0 := d0)
      hm3 hd0 hK hFreg A hfield B
      hδ_lo hδ_hi
      (by simpa [subspaceVsPointListDeltaPrime, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using hδ')
      (by simpa [subspaceVsPointListDeltaPrime, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using hδ'_pos)
  let C :
      ExternalIngredients.ListDecoderCertificate
        (ManifoldLDTNonzeroSample K F m)
        {Q : MvPolynomial (Fin m) F // Q ∈ L} F :=
    manifoldNonzeroListDecoderCertificateOfSpacePointCoverage
      (K := K) (F := F) (m := m) (d0 := d0) A B L
      (listError := δcov)
      (listSizeBudget := 2 / subspaceVsPointListDeltaPrime K F m d0 δcov)
      hcover
      (by
        dsimp [subspaceVsPointListDeltaPrime] at hLcard ⊢
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hLcard)
  exact ⟨L, C, rfl, rfl, hLdeg⟩

/--
Subspace-vs-point list decoding (Moshkovitz–Raz Theorem 2) as thresholded extraction for the
accept predicate `manifoldNonzeroLDTAccepts`: under the same hypotheses there is a list `L` of at
most `2/δ'` polynomials of total degree at most `d₀`, each agreeing with `B` on at least a `δ'`
fraction of points, together with `LowDegreeExtractionAt` at degree `d₀`, threshold `δ'` and error
`δcov`.
-/
theorem exists_manifoldNonzero_lowDegreeExtractionAt_fully_unconditional
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0)
    (B : ManifoldAmbient F m → F)
    {δcov : ℝ}
    (hδ_lo : Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hδ' :
      2 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        subspaceVsPointListDeltaPrime K F m d0 δcov)
    (hδ'_pos : 0 < subspaceVsPointListDeltaPrime K F m d0 δcov) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      ∃ _ : LowDegreeExtractionAt
          (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
          B (manifoldNonzeroQuery (K := K) (F := F) (m := m))
          (fun R =>
            manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
              A.toLowDegreeManifoldLDTOracle R)
          d0 (subspaceVsPointListDeltaPrime K F m d0 δcov) δcov,
        (L.card : ℝ) ≤ 2 / subspaceVsPointListDeltaPrime K F m d0 δcov ∧
        (∀ Q ∈ L, Q.totalDegree ≤ d0) ∧
        (∀ Q ∈ L,
          subspaceVsPointListDeltaPrime K F m d0 δcov ≤
            PCP.pointAgreementOracle B Q) := by
  classical
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hm3
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt hmpos
  have hd3 : d0 + 3 ≤ Fintype.card F := by
    nlinarith [hFreg, hmpos, hd0]
  have hDecode :
      PCP.IsSubspaceDecoder
        (PCP.MRLowDegree.spacePointSystemOfOracle (K := K) (F := F) (m := m)
          (d0 := d0) A)
        d0
        (fun g => g - mrSubspacePointSoundnessConstant *
          mrTheorem21DeltaLowerBound K F m d0) :=
    PCP.MRLowDegree.isSubspaceDecoder_of_lemma10_2
      (K := K) (F := F) (m := m) (d0 := d0)
      hm3 hd0 hK hFreg A hfield
  have hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d0 →
      eventProb (fun R :
          (PCP.MRLowDegree.spacePointSystemOfOracle
            (K := K) (F := F) (m := m) (d0 := d0) A).Ω =>
        ¬ (PCP.MRLowDegree.spacePointSystemOfOracle
            (K := K) (F := F) (m := m) (d0 := d0) A).subExplains Q R ∧
          MvPolynomial.eval
              ((PCP.MRLowDegree.spacePointSystemOfOracle
                (K := K) (F := F) (m := m) (d0 := d0) A).pt R) Q =
            (PCP.MRLowDegree.spacePointSystemOfOracle
              (K := K) (F := F) (m := m) (d0 := d0) A).localVal R) ≤
        ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
    PCP.MRLowDegree.spacePointSystemOfOracle_hSZ
      (K := K) (F := F) (m := m) (d0 := d0) A
  obtain ⟨L, hLcard, hLdeg, hLheavy, hcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := m)
      (PCP.MRLowDegree.spacePointSystemOfOracle
        (K := K) (F := F) (m := m) (d0 := d0) A)
      (d' := d0) hd3 hd0 hm1
      (f := fun g => g - mrSubspacePointSoundnessConstant *
        mrTheorem21DeltaLowerBound K F m d0)
      hDecode hSZ B hδ_lo hδ_hi
      (by simpa [subspaceVsPointListDeltaPrime, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using hδ')
      (by simpa [subspaceVsPointListDeltaPrime, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using hδ'_pos)
  let E :
      LowDegreeExtractionAt
        (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
        B (manifoldNonzeroQuery (K := K) (F := F) (m := m))
        (fun R =>
          manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
            A.toLowDegreeManifoldLDTOracle R)
        d0 (subspaceVsPointListDeltaPrime K F m d0 δcov) δcov :=
    manifoldNonzeroLowDegreeExtractionAtOfSpacePointCoverage
      (K := K) (F := F) (m := m) (d0 := d0) A B L
      (d := d0)
      (τ := subspaceVsPointListDeltaPrime K F m d0 δcov)
      (listError := δcov)
      hcover hLdeg
      (by
        intro Q hQ
        simpa [subspaceVsPointListDeltaPrime, sub_eq_add_neg, add_assoc, add_comm,
          add_left_comm] using hLheavy Q hQ)
  refine ⟨L, E, ?_, hLdeg, ?_⟩
  · dsimp [subspaceVsPointListDeltaPrime] at hLcard ⊢
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hLcard
  · intro Q hQ
    simpa [subspaceVsPointListDeltaPrime, sub_eq_add_neg, add_assoc, add_comm,
      add_left_comm] using hLheavy Q hQ

end

end ReedMuller
end PCP.DHK
