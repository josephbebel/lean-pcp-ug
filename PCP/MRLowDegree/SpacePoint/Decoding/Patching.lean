import PCP.MRLowDegree.SpacePoint.Decoding.Final
import PCP.MRLowDegree.Theorem21.Surface
import PCP.MRLowDegree.Theorem21.Patching

/-!
# The patching argument of MR Theorem 21 for the subspace-vs-point test

Theorem 21 of Moshkovitz–Raz (MR), *Sub-constant error probabilistically checkable proof of
almost-linear size*, bounds the probability that the low degree test accepts with a polynomial
outside the list of heavy low-degree polynomials.  Its proof patches the received word on the
points explained by the list and applies the decoding theorem to the patched word (see
`PCP.MRLowDegree.Theorem21.Patching`).  This file carries out that argument for the
deterministic oracle indexed by affine subspaces (the subspace-vs-point test).  The decoding
theorem itself, Theorem 2 / Lemma 10.2 of Moshkovitz–Raz, *Sub-constant error low degree test
of almost-linear size*, enters as the hypothesis
`DeterministicSpacePointNonzeroDecodingCertificate`.

## Main results

* `outside_heavyList_accept_prob_le_of_patching`: decoding error `e` gives acceptance outside a
  complete heavy list at threshold `δ` at most `e + δ + D/|F|`.
* `outside_heavy_accept_bound_of_decodingCertificate` and its version
  `outside_heavy_accept_bound_of_decodingCertificate_paperTight` at the paper's constants: the
  bound `(mrTheorem21ErrorConstant / 2) · δ` for the canonical heavy list.
* `outside_heavy_accept_bound_of_geometricStepFamily`: the same bound from the geometric step of
  Lemma 9.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The decoding statement of MR Theorem 2 / Lemma 10.2 for the deterministic subspace-indexed
oracle and the nonzero sampler, with error `decodeError`: for every point function `B'` and
every space oracle `A` there is a polynomial of total degree at most `d0` whose agreement with
`B'` is at least the acceptance probability minus `decodeError`.
-/
structure DeterministicSpacePointNonzeroDecodingCertificate
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (m d0 : ℕ) (decodeError : ℝ) where
  decodes :
    ∀ (B' : ManifoldAmbient F m → F)
      (A : DeterministicSpacePointOracle K F m d0),
      ∃ P : MvPolynomial (Fin m) F,
        P.totalDegree ≤ d0 ∧
          eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
              deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B' A R) -
            decodeError ≤ lowDegreeAgreementProb B' P

namespace DeterministicSpacePointNonzeroDecodingCertificate

omit [DecidableEq F] in
/--
An accepting outside-list sample for `B` remains accepting for the patched
word, because dependent triples accept automatically and independent
outside-list query points are not patched.
-/
theorem outside_accept_prob_le_patched_accept_prob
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
The patching step of MR Theorem 21 for the subspace-vs-point test.

If decoding holds with error `decodeError`, `H` is a complete heavy list at threshold `δ ≥ 0`,
and `Q0` has total degree at most `D` and differs from every polynomial of degree at most `d0`,
then the probability of accepting with a query point outside `H` is at most
`decodeError + δ + D / |F|`.
-/
theorem outside_heavyList_accept_prob_le_of_patching
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {δ decodeError : ℝ}
    (H : LowDegreeHeavyList (K := F) (n := m) B d0 δ)
    (Dec : DeterministicSpacePointNonzeroDecodingCertificate K F m d0 decodeError)
    (Q0 : MvPolynomial (Fin m) F) {D : ℕ}
    (hδ_nonneg : 0 ≤ δ)
    (hQ0_ne_low : ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d0 → Q0 ≠ P)
    (hQ0deg : Q0.totalDegree ≤ D)
    (hlow_degD : ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d0 → P.totalDegree ≤ D) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) ≤
      decodeError + δ + (D : ℝ) / (Fintype.card F : ℝ) := by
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
      outside_accept_prob_le_patched_accept_prob
        (K := K) (F := F) (m := m) (d0 := d0) B A H.candidates Q0
  by_contra hle
  have houtside_gt :
      decodeError + δ + (D : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
            outsideLowDegreeList
              (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) :=
    not_le.mp hle
  have hpatched_gt :
      decodeError + δ + (D : ℝ) / (Fintype.card F : ℝ) <
        patchedAcceptProb :=
    houtside_gt.trans_le houtside_le
  rcases Dec.decodes B' A with ⟨P, hPdeg, hdecode⟩
  have hagree_gt :
      δ + (D : ℝ) / (Fintype.card F : ℝ) <
        lowDegreeAgreementProb B' P := by
    linarith
  have hpatch_le :
      lowDegreeAgreementProb B' P ≤
        δ + (D : ℝ) / (Fintype.card F : ℝ) := by
    simpa [B'] using
      ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_degree_div_card
        (K := F) (n := m) (d := d0) B H hδ_nonneg P Q0
        (hQ0_ne_low P hPdeg) hPdeg (hlow_degD P hPdeg) hQ0deg
  exact not_lt_of_ge hpatch_le hagree_gt

/--
The decoding statement at error `384 · Δ` in dimension `k + 1`, from the fixed-core geometric
step family `PlowDimLemma9FixedCoreGeometricStepFamily` of Lemma 9 and the field-size
hypothesis `formalMR21QuarticFieldBudget`, via the Lemma 10.1 and 10.2 argument
(`PlowDimLemma9FixedCoreGeometricStepFamily.deterministicSpacePointNonzero_decoding`).
-/
theorem paper_decodingCertificate_of_geometricStepFamily
    {View Point : Type*} [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (family :
      PlowDimLemma9FixedCoreGeometricStepFamily
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk)
    (hfield : formalMR21QuarticFieldBudget K F (k + 1) d0) :
    DeterministicSpacePointNonzeroDecodingCertificate K F (k + 1) d0
      (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F (k + 1) d0) := by
  exact
    { decodes := fun B A =>
        PlowDimLemma9FixedCoreGeometricStepFamily.deterministicSpacePointNonzero_decoding
          (K := K) (F := F) (d0 := d0) hk family B A hfield }

/--
MR Theorem 21 for the subspace-vs-point test: if decoding holds at error `384 · Δ` and
`Δ ≤ δ < 2`, the probability of accepting with a query point outside the canonical heavy list
at threshold `δ` is at most `(mrTheorem21ErrorConstant / 2) · δ`.  The proof is the patching
argument `outside_heavyList_accept_prob_le_of_patching`.
-/
theorem outside_heavy_accept_bound_of_decodingCertificate
    (Dec :
      DeterministicSpacePointNonzeroDecodingCertificate K F m d0
        (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B
            (mrTheorem21CanonicalNonzeroHeavyList
              (K := K) (F := F) (m := m) (d0 := d0) B
              hδ_pos hδ_lt_two hm hδ_bound).candidates R) ≤
      (mrTheorem21ErrorConstant / 2) * δ := by
  let H :=
    mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound
  let Q0 : MvPolynomial (Fin m) F :=
    ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial
      (F := F) hm d0
  have hpatch :
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
            outsideLowDegreeList
              (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) ≤
        mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 + δ +
          (((d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    exact
      outside_heavyList_accept_prob_le_of_patching
        (K := K) (F := F) (m := m) (d0 := d0)
        B A H Dec Q0 (D := d0 + 1)
        hδ_pos.le
        (by
          intro P hPdeg
          exact
            ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial_ne_lowDegree
              (F := F) hm d0 P hPdeg)
        (by
          dsimp [Q0]
          rw [ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial_totalDegree])
        (by
          intro P hPdeg
          exact ManifoldNonzeroDecodingCertificate.lowDegree_totalDegree_le_succ
            (F := F) P hPdeg)
  have hdecode :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 ≤
        mrSubspacePointSoundnessConstant * δ := by
    nlinarith
  have hcollision :
      (((d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤ 2 * δ :=
    ManifoldNonzeroDecodingCertificate.coordinatePowerPatching_collisionBudget_le_two_delta
      (K := K) (F := F) (m := m) (d0 := d0)
      hm hδ_pos hδ_lt_two hδ_bound
  have hbig :
      (mrSubspacePointSoundnessConstant + 3) * δ ≤
          (mrTheorem21ErrorConstant / 2) * δ := by
    have hδ_nonneg : 0 ≤ δ := hδ_pos.le
    unfold mrTheorem21ErrorConstant
    norm_num [mrSubspacePointSoundnessConstant, mrPlanePointSoundnessConstant]
    nlinarith
  have hbudget :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 + δ +
          (((d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        (mrTheorem21ErrorConstant / 2) * δ := by
    nlinarith
  simpa [H] using hpatch.trans hbudget

/--
The version of `outside_heavy_accept_bound_of_decodingCertificate` at the paper's constants:
from decoding at error `384 · Δ_paper` with `Δ_paper = mrTheorem21DeltaLowerBoundPaper`, and
`Δ_paper ≤ δ < 2`, the probability of accepting outside the canonical heavy list
`mrTheorem21CanonicalNonzeroHeavyListPaper` is at most `(mrTheorem21ErrorConstant / 2) · δ`.

The degree and collision estimates come from the paper-constant bounds
`degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBoundPaper_le` and
`inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBoundPaper_le`.  The theorem assumes
`3 ≤ m`, as `mrTheorem21CanonicalNonzeroHeavyListPaper` does. -/
theorem outside_heavy_accept_bound_of_decodingCertificate_paperTight
    (Dec :
      DeterministicSpacePointNonzeroDecodingCertificate K F m d0
        (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm3 : 3 ≤ m)
    (hδ_bound : mrTheorem21DeltaLowerBoundPaper K F m d0 ≤ δ) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B
            (mrTheorem21CanonicalNonzeroHeavyListPaper
              (K := K) (F := F) (m := m) (d0 := d0) B
              hδ_pos hδ_lt_two hm3 hδ_bound).candidates R) ≤
      (mrTheorem21ErrorConstant / 2) * δ := by
  have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  let H :=
    mrTheorem21CanonicalNonzeroHeavyListPaper
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm3 hδ_bound
  let Q0 : MvPolynomial (Fin m) F :=
    ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial
      (F := F) hm d0
  have hpatch :
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
            outsideLowDegreeList
              (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B H.candidates R) ≤
        mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 + δ +
          (((d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    exact
      outside_heavyList_accept_prob_le_of_patching
        (K := K) (F := F) (m := m) (d0 := d0)
        B A H Dec Q0 (D := d0 + 1)
        hδ_pos.le
        (by
          intro P hPdeg
          exact
            ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial_ne_lowDegree
              (F := F) hm d0 P hPdeg)
        (by
          dsimp [Q0]
          rw [ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial_totalDegree])
        (by
          intro P hPdeg
          exact ManifoldNonzeroDecodingCertificate.lowDegree_totalDegree_le_succ
            (F := F) P hPdeg)
  have hdecode :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 ≤
        mrSubspacePointSoundnessConstant * δ := by
    nlinarith
  have hcollision :
      (((d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤ 2 * δ := by
    have hdegree :
        (d0 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
      degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBoundPaper_le
        (K := K) (F := F) (m := m) (d := d0) hm3 hδ_pos hδ_lt_two hδ_bound
    have hone :
        1 / (Fintype.card F : ℝ) ≤ δ :=
      inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBoundPaper_le
        (K := K) (F := F) (m := m) (d := d0) hm hδ_bound
    have hδsq_le : δ ^ (2 : ℕ) / 4 ≤ δ := by
      nlinarith [hδ_pos, hδ_lt_two]
    have hsplit :
        ((d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) =
          (d0 : ℝ) / (Fintype.card F : ℝ) +
            1 / (Fintype.card F : ℝ) := by
      have hcard_ne : (Fintype.card F : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
      field_simp [hcard_ne]
      norm_num
    rw [hsplit]
    nlinarith
  have hbig :
      (mrSubspacePointSoundnessConstant + 3) * δ ≤
          (mrTheorem21ErrorConstant / 2) * δ := by
    have hδ_nonneg : 0 ≤ δ := hδ_pos.le
    unfold mrTheorem21ErrorConstant
    norm_num [mrSubspacePointSoundnessConstant, mrPlanePointSoundnessConstant]
    nlinarith
  have hbudget :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 + δ +
          (((d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        (mrTheorem21ErrorConstant / 2) * δ := by
    nlinarith
  simpa [H] using hpatch.trans hbudget

/--
MR Theorem 21 for the subspace-vs-point test in dimension `k + 1`, from the fixed-core geometric
step family of Lemma 9 and the field-size hypothesis `formalMR21QuarticFieldBudget`: the
probability of accepting outside the canonical heavy list is at most
`(mrTheorem21ErrorConstant / 2) · δ`.  It combines
`paper_decodingCertificate_of_geometricStepFamily` with
`outside_heavy_accept_bound_of_decodingCertificate`.
-/
theorem outside_heavy_accept_bound_of_geometricStepFamily
    {View Point : Type*} [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (family :
      PlowDimLemma9FixedCoreGeometricStepFamily
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ_bound : mrTheorem21DeltaLowerBound K F (k + 1) d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F (k + 1) d0) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F (k + 1) =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := k + 1) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := k + 1)) B
            (mrTheorem21CanonicalNonzeroHeavyList
              (K := K) (F := F) (m := k + 1) (d0 := d0) B
              hδ_pos hδ_lt_two (Nat.succ_pos k) hδ_bound).candidates R) ≤
      (mrTheorem21ErrorConstant / 2) * δ :=
  outside_heavy_accept_bound_of_decodingCertificate
    (K := K) (F := F) (m := k + 1) (d0 := d0)
    (paper_decodingCertificate_of_geometricStepFamily
      (K := K) (F := F) (d0 := d0) hk family hfield)
    B A hδ_pos hδ_lt_two (Nat.succ_pos k) hδ_bound

end DeterministicSpacePointNonzeroDecodingCertificate

end

end
end PCP.MRLowDegree
