import Mathlib.Algebra.MvPolynomial.Degrees
import PCP.LDT.PatchedWord
import PCP.MRLowDegree.ManifoldLDT.Nonzero
import PCP.MRLowDegree.Theorem21.Parameters

/-!
# Patched-word argument for Theorem 21

Moshkovitz–Raz, "Sub-Constant Error Probabilistically Checkable Proof of Almost-Linear Size",
proves the oracle-independent low-degree list by patching the
received word on points already explained by the heavy list, applying the
decoding theorem to the patched word, and then using Schwartz–Zippel to show
that a low-degree decoder cannot agree with the patching polynomial except on
a small set.

This file proves the finite part of that argument for the nonzero manifold
low-degree-test sampler.  The input is a decoding certificate
(`ManifoldNonzeroDecodingCertificate`): acceptance of a point word against any bounded local
oracle produces a global degree-`≤ d` polynomial with point agreement up to a stated
additive error.  With the coordinate-power patching polynomial `X₀^(d0+1)` the
Schwartz–Zippel term is at most `2δ`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
A decoding certificate for the nonzero manifold low-degree-test sampler with additive error
`decodeError`: for every point word `B'` and every local oracle `A` of degree `≤ d0` there is a
global polynomial `P` of degree `≤ d0` whose agreement with `B'` is at least the acceptance
probability of `(B', A)` minus `decodeError`.

This is the decoding part of Theorem 2/Lemma 10.2 of Moshkovitz–Raz, "Sub-Constant Error Low
Degree Test of Almost Linear Size", in the form used by the patched-word proof; it is a strong
universal statement and is taken as a hypothesis.
-/
structure ManifoldNonzeroDecodingCertificate
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (m d0 : ℕ) (decodeError : ℝ) where
  decodes :
    ∀ (B' : ManifoldAmbient F m → F)
      (A : LowDegreeManifoldLDTOracle K F m d0),
      ∃ P : MvPolynomial (Fin m) F,
        P.totalDegree ≤ d0 ∧
          eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
              manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B' A R) -
            decodeError ≤ lowDegreeAgreementProb B' P

namespace ManifoldNonzeroDecodingCertificate

omit [DecidableEq F] in
/--
An accepting outside-heavy-list sample for `B` is an accepting sample for the
patched word, because the sampled point is outside the list and hence is not
patched.
-/
theorem outside_accept_prob_le_patched_accept_prob
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (Q0 : MvPolynomial (Fin m) F) :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A candidates ≤
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m)
          (ppcptoPatchedWord (K := F) B candidates Q0) A R) := by
  classical
  unfold manifoldNonzeroOutsideListAcceptProb
  apply eventProb_mono
  intro R hR
  rcases hR with ⟨haccept, houtside⟩
  have hnot :
      ¬ ppcptoExplainedBy (K := F) B candidates
          (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) := by
    intro hexplained
    rcases hexplained with ⟨P, hPmem, hPeq⟩
    exact houtside P hPmem hPeq
  simpa [manifoldNonzeroLDTAccepts, ppcptoPatchedWord, hnot] using haccept

/--
Finite patching theorem for the nonzero manifold sampler.

Given `0 ≤ δ`, a decoding certificate with additive error `decodeError`, a `δ`-heavy list `H`
for `B`, and a patching polynomial `Q0` of degree `≤ D` that differs from every polynomial of
degree `≤ d0` (every such polynomial also having degree `≤ D`), acceptance outside `H` is at most
`decodeError + δ + D / |F|`; the last term is the Schwartz–Zippel collision bound.
-/
theorem outside_heavyList_accept_prob_le_of_patching
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ decodeError : ℝ}
    (H : LowDegreeHeavyList (K := F) (n := m) B d0 δ)
    (Dec : ManifoldNonzeroDecodingCertificate K F m d0 decodeError)
    (Q0 : MvPolynomial (Fin m) F) {D : ℕ}
    (hδ_nonneg : 0 ≤ δ)
    (hQ0_ne_low : ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d0 → Q0 ≠ P)
    (hQ0deg : Q0.totalDegree ≤ D)
    (hlow_degD : ∀ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d0 → P.totalDegree ≤ D) :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A H.candidates ≤
      decodeError + δ + (D : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let B' : ManifoldAmbient F m → F :=
    ppcptoPatchedWord (K := F) B H.candidates Q0
  let patchedAcceptProb : ℝ :=
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
      manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B' A R)
  have houtside_le : manifoldNonzeroOutsideListAcceptProb
      (K := K) (F := F) (m := m) B A H.candidates ≤ patchedAcceptProb := by
    simpa [B', patchedAcceptProb] using
      outside_accept_prob_le_patched_accept_prob
        (K := K) (F := F) (m := m) (d0 := d0) B A H.candidates Q0
  by_contra hle
  have houtside_gt :
      decodeError + δ + (D : ℝ) / (Fintype.card F : ℝ) <
        manifoldNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B A H.candidates :=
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

/-- The monomial `X₀^(d0+1)`, used as the patching polynomial. -/
def coordinatePowerPatchingPolynomial (hm : 0 < m) (d0 : ℕ) :
    MvPolynomial (Fin m) F :=
  MvPolynomial.X ⟨0, hm⟩ ^ (d0 + 1)

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem coordinatePowerPatchingPolynomial_totalDegree
    (hm : 0 < m) (d0 : ℕ) :
    (coordinatePowerPatchingPolynomial (F := F) hm d0).totalDegree = d0 + 1 := by
  simp [coordinatePowerPatchingPolynomial, MvPolynomial.totalDegree_X_pow]

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem coordinatePowerPatchingPolynomial_ne_lowDegree
    (hm : 0 < m) (d0 : ℕ)
    (P : MvPolynomial (Fin m) F) (hPdeg : P.totalDegree ≤ d0) :
    coordinatePowerPatchingPolynomial (F := F) hm d0 ≠ P := by
  intro hEq
  have hdeg :
      d0 + 1 = P.totalDegree := by
    rw [← hEq]
    exact (coordinatePowerPatchingPolynomial_totalDegree (F := F) hm d0).symm
  omega

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem lowDegree_totalDegree_le_succ
    (P : MvPolynomial (Fin m) F) (hPdeg : P.totalDegree ≤ d0) :
    P.totalDegree ≤ d0 + 1 := by
  omega

omit [DecidableEq F] [Fintype Fˣ] in
/--
The Schwartz–Zippel collision term for the coordinate-power patching
polynomial, `(d0 + 1) / |F|`, is at most `2δ` when `0 < m`, `0 < δ < 2` and
`mrTheorem21DeltaLowerBound K F m d0 ≤ δ`.
-/
theorem coordinatePowerPatching_collisionBudget_le_two_delta
    {δ : ℝ} (hm : 0 < m) (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ) :
    ((d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 2 * δ := by
  have hdegree :
      (d0 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
    degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d0) hm
      (lt_of_le_of_lt hδ_bound hδ_lt_two) hδ_bound
  have hone :
      1 / (Fintype.card F : ℝ) ≤ δ :=
    inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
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

end ManifoldNonzeroDecodingCertificate

end

end
end PCP.MRLowDegree
