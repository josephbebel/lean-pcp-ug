import PCP.MRLowDegree.SpacePoint.Decoding.Boundary
import PCP.MRLowDegree.Theorem21.Patching

/-!
# Patching for the high-degree space-point decoder list

Lemma 10.2 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
first uses Lemma 10.1 to obtain global candidates of degree `≤ m * d0`, then prunes and
consolidates them down to degree `≤ d0`.  This file proves the patched-word step for the
intermediate high-degree list: outside the complete degree-`≤ m*d0` heavy list,
deterministic space-point acceptance is at most the Lemma 10.1 decoding error plus the
heaviness threshold plus `(m·d0 + 1)/|F|`
(`outside_highDegreeHeavyList_accept_prob_le_of_lemma10_1`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 D : ℕ}

omit [DecidableEq F] in
/--
An accepting outside-list space-point sample for `B` remains accepting after
patching the point word on the explained set: dependent triples still accept
automatically, and independent outside-list query points are not patched.
-/
theorem outside_spacePoint_accept_prob_le_patched_accept_prob
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (Q0 : MvPolynomial (Fin m) F) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) ≤
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m)
          (ppcptoPatchedWord (K := F) B candidates Q0) A R) := by
  classical
  apply eventProb_mono
  intro R hR
  rcases hR with ⟨haccept, houtside⟩
  unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts at haccept ⊢
  rcases haccept with hdep | haccept
  · exact Or.inl hdep
  · right
    have hnot :
        ¬ ppcptoExplainedBy (K := F) B candidates
            (manifoldQuery (K := K) (F := F)
              (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)) := by
      intro hexplained
      rcases hexplained with ⟨P, hPmem, hPeq⟩
      exact houtside P hPmem (by
        simpa [manifoldNonzeroQuery] using hPeq)
    simpa [ppcptoPatchedWord, hnot] using haccept

/--
Decoding certificate for the deterministic nonzero space-point sampler, with separate
local-oracle degree and global output degree: for every point word `B'` and oracle `A` of local
degree `localDegree`, some polynomial of degree `≤ globalDegree` agrees with `B'` on at least
the acceptance probability minus `decodeError`.

The paper uses this with local degree `d0` and global degree `m*d0` for
Lemma 10.1, before Lemma 10.2 performs degree consolidation.
-/
structure DeterministicSpacePointNonzeroGlobalDecodingCertificate
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (m localDegree globalDegree : ℕ) (decodeError : ℝ) where
  decodes :
    ∀ (B' : ManifoldAmbient F m → F)
      (A : DeterministicSpacePointOracle K F m localDegree),
      ∃ P : MvPolynomial (Fin m) F,
        P.totalDegree ≤ globalDegree ∧
          eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
              deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B' A R) -
            decodeError ≤ lowDegreeAgreementProb B' P

namespace DeterministicSpacePointNonzeroGlobalDecodingCertificate

omit [DecidableEq F] in
/--
Patched-word bound for a high-degree deterministic space-point decoder.  If the decoder outputs
candidates of degree `≤ D` with error `decodeError`, then outside the complete degree-`≤ D`
heavy list (threshold `δ ≥ 0`), deterministic space-point acceptance is at most
`decodeError + δ + E/|F|`, where the patching word `Q0` has degree `≤ E`, differs from every
degree-`≤ D` polynomial, and `E` bounds the degree of every degree-`≤ D` polynomial.
-/
theorem outside_heavyList_accept_prob_le_of_global_patching
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {δ decodeError : ℝ}
    (H : LowDegreeHeavyList (K := F) (n := m) B D δ)
    (Dec :
      DeterministicSpacePointNonzeroGlobalDecodingCertificate
        K F m d0 D decodeError)
    (Q0 : MvPolynomial (Fin m) F) {E : ℕ}
    (hδ_nonneg : 0 ≤ δ)
    (hQ0_ne_low : ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ D → Q0 ≠ P)
    (hQ0deg : Q0.totalDegree ≤ E)
    (hlow_degE : ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ D → P.totalDegree ≤ E) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) ≤
      decodeError + δ + (E : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let B' : ManifoldAmbient F m → F :=
    ppcptoPatchedWord (K := F) B H.candidates Q0
  let patchedAcceptProb : ℝ :=
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B' A R)
  have houtside_le :
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
            outsideLowDegreeList
              (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) ≤
        patchedAcceptProb := by
    simpa [B', patchedAcceptProb] using
      outside_spacePoint_accept_prob_le_patched_accept_prob
        (K := K) (F := F) (m := m) (d0 := d0) B A H.candidates Q0
  by_contra hle
  have houtside_gt :
      decodeError + δ + (E : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
            outsideLowDegreeList
              (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) :=
    not_le.mp hle
  have hpatched_gt :
      decodeError + δ + (E : ℝ) / (Fintype.card F : ℝ) <
        patchedAcceptProb :=
    houtside_gt.trans_le houtside_le
  rcases Dec.decodes B' A with ⟨P, hPdeg, hdecode⟩
  have hagree_gt :
      δ + (E : ℝ) / (Fintype.card F : ℝ) <
        lowDegreeAgreementProb B' P := by
    linarith
  have hpatch_le :
      lowDegreeAgreementProb B' P ≤
        δ + (E : ℝ) / (Fintype.card F : ℝ) := by
    simpa [B'] using
      ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_degree_div_card
        (K := F) (n := m) (d := D) B H hδ_nonneg P Q0
        (hQ0_ne_low P hPdeg) hPdeg (hlow_degE P hPdeg) hQ0deg
  exact not_lt_of_ge hpatch_le hagree_gt

omit [DecidableEq F] in
/--
The high-degree patched-word bound with a coordinate power of degree exactly `D + 1` as the
patching word (so it is distinct from every degree-`≤ D` candidate), giving the collision term
`(D + 1)/|F|`.  This is the usual choice in Moshkovitz–Raz patching.
-/
theorem outside_heavyList_accept_prob_le_of_global_coordinatePower
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {δ decodeError : ℝ}
    (H : LowDegreeHeavyList (K := F) (n := m) B D δ)
    (Dec :
      DeterministicSpacePointNonzeroGlobalDecodingCertificate
        K F m d0 D decodeError)
    (hm : 0 < m) (hδ_nonneg : 0 ≤ δ) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) ≤
      decodeError + δ + ((D + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  exact outside_heavyList_accept_prob_le_of_global_patching
    (K := K) (F := F) (m := m) (d0 := d0) (D := D)
    B A H Dec
    (ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial
      (F := F) hm D)
    (E := D + 1) hδ_nonneg
    (fun P hPdeg =>
      ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial_ne_lowDegree
        (F := F) hm D P hPdeg)
    (by
      rw [ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial_totalDegree])
    (fun P hPdeg =>
      ManifoldNonzeroDecodingCertificate.lowDegree_totalDegree_le_succ
        (F := F) (d0 := D) P hPdeg)

end DeterministicSpacePointNonzeroGlobalDecodingCertificate

/--
Lemma 10.1 supplies the high-degree deterministic decoder certificate used
before Lemma 10.2 degree consolidation.
-/
theorem highDegreeDecodingCertificate_of_lemma10_1
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0) (hm3 : 3 ≤ m) :
    DeterministicSpacePointNonzeroGlobalDecodingCertificate
      K F m d0 (m * d0)
        (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) where
  decodes := by
    intro B A
    exact H10_1 hm3 B A

/--
High-degree outside-heavy-list bound from Lemma 10.1.

This is the first list-production step of Lemma 10.2: before degree consolidation, the
deterministic space-point accept probability outside the complete degree-`≤ m*d0` heavy list
is at most the Lemma 10.1 decoding loss `C·Δ`, plus the heaviness threshold `δ`, plus the
coordinate-power collision term `(m·d0 + 1)/|F|`.
-/
theorem outside_highDegreeHeavyList_accept_prob_le_of_lemma10_1
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {δ : ℝ}
    (H : LowDegreeHeavyList (K := F) (n := m) B (m * d0) δ)
    (hδ_nonneg : 0 ≤ δ) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) ≤
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 + δ +
        (((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  exact
    DeterministicSpacePointNonzeroGlobalDecodingCertificate.outside_heavyList_accept_prob_le_of_global_coordinatePower
      (K := K) (F := F) (m := m) (d0 := d0) (D := m * d0)
      B A H
      (highDegreeDecodingCertificate_of_lemma10_1
        (K := K) (F := F) (m := m) (d0 := d0) H10_1 hm3)
      hm hδ_nonneg

end

end
end PCP.MRLowDegree
