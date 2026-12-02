import PCP.MRLowDegree.Section9.Lemma9

/-!
# Theorem 18 of Moshkovitz–Raz: the candidate-list form

This file states the low-degree test of Figure 8 in the list-decoding form used by the
decodable-PCP construction of Dinur–Harsha–Kindler (arXiv:1505.06362): an explicit finite list of
global degree-`≤ d0` Reed–Muller candidates, completeness for all `δ`-heavy candidates, the
Plotkin `2 / δ` list-size bound, and the outside-list acceptance estimate. The acceptance
estimate comes from `PCP.MRLowDegree.Section9.theorem21_outside_heavy_accept_bound`.

The statements correspond to the list-decoding conclusion of Theorem 18 of Moshkovitz–Raz,
*Two-query PCP with subconstant error*.
-/

namespace PCP.MRTwoQuery
open PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller PCP.MRLowDegree.ReedMuller Codes.ReedMuller PCP.MRLowDegree.ReedMuller Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The proposition that plane-table consistency is inherited by the patched word of the flat-indexed
Lemma 6.1 modified-oracle argument (`PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord`):
for every `q ≥ 2`, every subfield affine flat `s`, word `B'` and plane oracle `A'` with
`2 (q - 1) d0 / |F| < 1`, if `A'` is stable on the two-flat restrictions of `s`, then the
pulled-back flat oracle is stable on the two-flat restrictions of the canonical patched word.
This is a universal claim about the construction; the Theorem 18 statements below (and
`theorem21_outside_heavy_accept_bound`) assume it as the hypothesis `hPatchedStable`.
-/
def Theorem18PatchedStable (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] (d0 : ℕ) : Prop :=
  ∀ {q : ℕ}, 2 ≤ q →
    ∀ {m' : ℕ}
      (s : SubfieldAffineFlat K F q m')
      (B' : ManifoldAmbient F m' → F)
      (A' : PlowDimPlanePointOracle K F m' d0)
      (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0) s B' A' →
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0)
          (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
          (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
            (K := K) (F := F) (d0 := d0) s B' hdeg)
          (PCP.MRLowDegree.Section6.planeOracleFlatOracle
            (K := K) (F := F) (d0 := d0) s A')

/--
Theorem 18 in candidate-list form, with the formalized threshold
`mrTheorem21DeltaLowerBound K F m d0 ≤ δ`.

The returned list is the canonical complete `δ`-heavy degree-`≤ d0`
Reed–Muller list. Its size bound is the Plotkin `2 / δ`
estimate, while the acceptance estimate is `theorem21_outside_heavy_accept_bound`.
-/
theorem theorem18_formal_candidates
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable : Theorem18PatchedStable K F d0)
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ P : MvPolynomial (Fin m) F, P ∈ Qs → P.totalDegree ≤ d0) ∧
        (∀ P : MvPolynomial (Fin m) F,
          P.totalDegree ≤ d0 → δ ≤ lowDegreeAgreementProb B P → P ∈ Qs) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        manifoldNonzeroOutsideListAcceptProb
            (K := K) (F := F) (m := m) B A Qs ≤
          mrTheorem21ErrorConstant * δ := by
  classical
  let hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  let H :=
    mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound
  refine ⟨H.candidates, H.degree_mem, H.complete, ?_, ?_⟩
  · have hfield_plotkin :
        (d0 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
      degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
        (K := K) (F := F) (m := m) (d := d0) hm
        (lt_of_le_of_lt hδ_bound hδ_lt_two) hδ_bound
    exact
      LowDegreeHeavyList.card_le_two_div_tau
        (K := F) (n := m) (d := d0) H hδ_pos hfield_plotkin
  · simpa [H] using
      PCP.MRLowDegree.Section9.theorem21_outside_heavy_accept_bound
        (K := K) (F := F) (m := m) (d0 := d0)
        hm3 hd0 hK hFreg hPatchedStable B A hδ_pos hδ_lt_two hδ_bound hfield

/--
Theorem 18 candidate list under the conservative threshold
`formalMR21DeltaLowerBound K F m d0 ≤ δ`. This threshold implies the one of
`theorem18_formal_candidates`, and the field budget `formalMR21QuarticFieldBudget` holds
automatically (`formalMR21QuarticFieldBudget_of_pos`).
-/
theorem theorem18_formal_candidates_of_formalMR21DeltaLowerBound
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable : Theorem18PatchedStable K F d0)
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hδ_bound : formalMR21DeltaLowerBound K F m d0 ≤ δ) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ P : MvPolynomial (Fin m) F, P ∈ Qs → P.totalDegree ≤ d0) ∧
        (∀ P : MvPolynomial (Fin m) F,
          P.totalDegree ≤ d0 → δ ≤ lowDegreeAgreementProb B P → P ∈ Qs) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        manifoldNonzeroOutsideListAcceptProb
            (K := K) (F := F) (m := m) B A Qs ≤
          mrTheorem21ErrorConstant * δ := by
  exact
    theorem18_formal_candidates
      (K := K) (F := F) (m := m) (d0 := d0)
      hm3 hd0 hK hFreg hPatchedStable B A hδ_pos hδ_lt_two
      (mrTheorem21DeltaLowerBound_le_of_formalMR21DeltaLowerBound_le
        (K := K) (F := F) (m := m) (d := d0) hδ_bound)
      (formalMR21QuarticFieldBudget_of_pos
        (K := K) (F := F) (m := m) (d0 := d0)
        Fintype.card_pos Fintype.card_pos (by omega) hd0)

/--
Existential-list form of Theorem 18.

For each word `B` and threshold `δ < 1`, there exists a degree-`≤ d0` list of
size at most `2 / δ` that contains every `δ`-heavy degree-`≤ d0` polynomial,
and every admissible Figure-8 oracle has outside-list mass `O(δ)` against that
same list.
-/
theorem theorem18_exists_candidates_for_all_oracles
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable : Theorem18PatchedStable K F d0)
    (B : ManifoldAmbient F m → F)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ P : MvPolynomial (Fin m) F, P ∈ Qs → P.totalDegree ≤ d0) ∧
        (∀ P : MvPolynomial (Fin m) F,
          P.totalDegree ≤ d0 → δ ≤ lowDegreeAgreementProb B P → P ∈ Qs) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        (∀ A : LowDegreeManifoldLDTOracle K F m d0,
          manifoldNonzeroOutsideListAcceptProb
              (K := K) (F := F) (m := m) B A Qs ≤
            mrTheorem21ErrorConstant * δ) := by
  classical
  have hδ_lt_two : δ < 2 := by linarith
  let hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  let H :=
    mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound
  refine ⟨H.candidates, H.degree_mem, H.complete, ?_, ?_⟩
  · have hfield_plotkin :
        (d0 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
      degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
        (K := K) (F := F) (m := m) (d := d0) hm
        (lt_of_le_of_lt hδ_bound hδ_lt_two) hδ_bound
    exact
      LowDegreeHeavyList.card_le_two_div_tau
        (K := F) (n := m) (d := d0) H hδ_pos hfield_plotkin
  · intro A
    simpa [H] using
      PCP.MRLowDegree.Section9.theorem21_outside_heavy_accept_bound
        (K := K) (F := F) (m := m) (d0 := d0)
        hm3 hd0 hK hFreg hPatchedStable B A hδ_pos hδ_lt_two hδ_bound hfield

/--
Existential-list form of Theorem 18 under the conservative threshold
`formalMR21DeltaLowerBound K F m d0 ≤ δ`.
-/
theorem theorem18_formal_exists_candidates_for_all_oracles_of_formalMR21DeltaLowerBound
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable : Theorem18PatchedStable K F d0)
    (B : ManifoldAmbient F m → F)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hδ_bound : formalMR21DeltaLowerBound K F m d0 ≤ δ) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ P : MvPolynomial (Fin m) F, P ∈ Qs → P.totalDegree ≤ d0) ∧
        (∀ P : MvPolynomial (Fin m) F,
          P.totalDegree ≤ d0 → δ ≤ lowDegreeAgreementProb B P → P ∈ Qs) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        (∀ A : LowDegreeManifoldLDTOracle K F m d0,
          manifoldNonzeroOutsideListAcceptProb
              (K := K) (F := F) (m := m) B A Qs ≤
            mrTheorem21ErrorConstant * δ) := by
  have hδ_lt_two : δ < 2 := by linarith
  exact
    theorem18_exists_candidates_for_all_oracles
      (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg hPatchedStable B
      hδ_pos hδ_lt_one
      (mrTheorem21DeltaLowerBound_le_of_formalMR21DeltaLowerBound_le
        (K := K) (F := F) (m := m) (d := d0) hδ_bound)
      (formalMR21QuarticFieldBudget_of_pos
        (K := K) (F := F) (m := m) (d0 := d0)
        Fintype.card_pos Fintype.card_pos (by omega) hd0)

/--
**Theorem 18 of Moshkovitz–Raz, with the paper's displayed threshold.**

The candidate list and its Plotkin `2/δ` size bound are built from the paper's displayed
threshold `δ ≥ m(⁸√(1/|𝕂|) + ⁴√(m·d'/|𝔽|))` (`mrTheorem21DeltaLowerBoundPaper`, hypothesis
`hδ_bound`): there is a degree-`≤ d0` list of size `≤ 2/δ` containing every `δ`-heavy
polynomial. The paper's Theorem 18 has no field-size conditions beyond that threshold, but the
acceptance-mass conclusion is proved through `theorem21_outside_heavy_accept_bound`, which needs
more, so the statement carries extra hypotheses:

* `hK`/`hFreg`/`hPatchedStable`/`hfield`: the field-size conditions under which
  `theorem21_outside_heavy_accept_bound` proves the Appendix B soundness claim.
* `hδ_boundFormalized : mrTheorem21DeltaLowerBound K F m d0 ≤ δ`. This is **not** implied by
  `hδ_bound`: `mrTheorem21DeltaLowerBoundPaper_le` only gives
  `mrTheorem21DeltaLowerBoundPaper ≤ mrTheorem21DeltaLowerBound` (the formalized Theorem 21 has
  constants `8`, `4` in place of the paper's displayed `1`, `1`, looser by up to a factor of
  `8`). Removing this hypothesis would require proving Theorem 21 with the paper's constants.

Compared with `theorem18_exists_candidates_for_all_oracles`, which uses the formalized bound
throughout (`mrTheorem21CanonicalNonzeroHeavyList`, under `hm`), this statement builds the list
from the displayed bound (`mrTheorem21CanonicalNonzeroHeavyListPaper`, under `hm3`). The two
lists are definitionally equal for the same `B`, `δ`: both unfold to
`lowDegreeHeavyListOfDegreeLtCard (K := F) (n := m) (d := d0) B δ <proof>`, differing only in
the proof of `d0/|F| < 1`, which is how the acceptance bound transfers to `H.candidates`.
-/
theorem theorem18_paper_exists_candidates_for_all_oracles
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable : Theorem18PatchedStable K F d0)
    (B : ManifoldAmbient F m → F)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hδ_bound : mrTheorem21DeltaLowerBoundPaper K F m d0 ≤ δ)
    (hδ_boundFormalized : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ P : MvPolynomial (Fin m) F, P ∈ Qs → P.totalDegree ≤ d0) ∧
        (∀ P : MvPolynomial (Fin m) F,
          P.totalDegree ≤ d0 → δ ≤ lowDegreeAgreementProb B P → P ∈ Qs) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        (∀ A : LowDegreeManifoldLDTOracle K F m d0,
          manifoldNonzeroOutsideListAcceptProb
              (K := K) (F := F) (m := m) B A Qs ≤
            mrTheorem21ErrorConstant * δ) := by
  classical
  have hδ_lt_two : δ < 2 := by linarith
  let H :=
    mrTheorem21CanonicalNonzeroHeavyListPaper
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm3 hδ_bound
  refine ⟨H.candidates, H.degree_mem, H.complete, ?_, ?_⟩
  · -- Plotkin `2/δ` card bound: provable from the displayed `δ` threshold alone.
    have hfield_plotkin :
        (d0 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
      degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBoundPaper_le
        (K := K) (F := F) (m := m) (d := d0) hm3 hδ_pos hδ_lt_two hδ_bound
    exact
      LowDegreeHeavyList.card_le_two_div_tau
        (K := F) (n := m) (d := d0) H hδ_pos hfield_plotkin
  · -- Acceptance bound (Appendix B), from `theorem21_outside_heavy_accept_bound`. That lemma is
    -- stated for the list built from `mrTheorem21DeltaLowerBound`, while `H.candidates` is built
    -- from `mrTheorem21DeltaLowerBoundPaper`; both unfold to the same
    -- `lowDegreeHeavyListOfDegreeLtCard` application (the two `d0/|F| < 1` witnesses are equal
    -- by proof irrelevance), so `simpa [H]` identifies them.
    have hcand :
        H.candidates =
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B hδ_pos hδ_lt_two
            (Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3) hδ_boundFormalized).candidates :=
      rfl
    intro A
    rw [hcand]
    exact
      PCP.MRLowDegree.Section9.theorem21_outside_heavy_accept_bound
        (K := K) (F := F) (m := m) (d0 := d0)
        hm3 hd0 hK hFreg hPatchedStable B A hδ_pos hδ_lt_two hδ_boundFormalized hfield

end

end
end PCP.MRTwoQuery
