import UniqueGames.ConstantRegime.CompressedQary.Incidence.Soundness
import UniqueGames.ConstantRegime.CompressedQary.Local.PairDecoder

/-!
# Pair-list decoder soundness for the affine-projection incidence sampler

This file packages the pre-frontier compressed-soundness chain now tracked in
`UniqueGames/ConstantRegime/docs/status/compressed_qary_incidence_todo.md`: once a local pair-list decoder is
available for the incidence edges, all remaining steps up to the analytic/geometric frontiers are
finite algebra plus the incidence fiber-cover theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

open scoped BigOperators

namespace AffineProjectionIncidenceCompressedEdge

variable {q deg r : ℕ} [NeZero q] {G : AffineProjectionOuter q deg}
variable {Table Patch : Type*}

/--
Pair-list decoder plus incidence geometry, before applying ordinary outer soundness.

The arbitrary `decoded` witness selects one small quotient label for each compressed incidence
edge.  The incidence fiber-cover step only needs each selected quotient fiber to have the
standard density, so this selection is deliberately kept sampler-independent.
-/
theorem exists_leftLists_pairDecoderValue_le_tau_eta_outerListValue
    (Dloc :
      SmallLocalPairListDecoder (SmallLabelSpace q r) Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {η : ℝ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmass_le_one : Dloc.compatibleMass w left right ℓ ≤ 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        Dloc.compressedValue w left right ℓ ≤
          Dloc.tau + (1 - Dloc.tau) *
            (η + G.listValue LU (G.rightListsFromLeft LU)) := by
  classical
  rcases exists_leftLists_value_le_tau_eta_outerListValue
      (G := G) (r := r) w
      (fun e : AffineProjectionIncidenceCompressedEdge G r =>
        Dloc.localValue e (ℓ (left e)) (ℓ (right e)))
      (Dloc.Compatible left right ℓ)
      decoded
      hη0 hsum (le_of_lt Dloc.tau_lt_one)
      (by
        intro e
        simpa [SmallLocalPairListDecoder.Compatible] using
          Dloc.sound e (ℓ (left e)) (ℓ (right e)))
      hmass_le_one hmarg with
    ⟨LU, hLUcard, hvalue⟩
  refine ⟨LU, hLUcard, ?_⟩
  exact hvalue

/--
Pair-list decoder plus incidence geometry after applying ordinary affine-projection outer
soundness.
-/
theorem exists_leftLists_pairDecoderValue_le_tau_eta_outerSound
    (Dloc :
      SmallLocalPairListDecoder (SmallLabelSpace q r) Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {η s : ℝ} {B : ℕ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmass_le_one : Dloc.compatibleMass w left right ℓ ≤ 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hright : G.RightDegreeBound B)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        Dloc.compressedValue w left right ℓ ≤
          Dloc.tau + (1 - Dloc.tau) *
            (η + (quotientFiberCoverListSize q r η : ℝ) *
              ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s) := by
  classical
  rcases exists_leftLists_value_le_tau_eta_outerSound
      (G := G) (r := r) w
      (fun e : AffineProjectionIncidenceCompressedEdge G r =>
        Dloc.localValue e (ℓ (left e)) (ℓ (right e)))
      (Dloc.Compatible left right ℓ)
      decoded
      hη0 hsum (le_of_lt Dloc.tau_lt_one)
      (by
        intro e
        simpa [SmallLocalPairListDecoder.Compatible] using
          Dloc.sound e (ℓ (left e)) (ℓ (right e)))
      hmass_le_one hmarg hright hSound with
    ⟨LU, hLUcard, hvalue⟩
  refine ⟨LU, hLUcard, ?_⟩
  exact hvalue

/--
Final `δ/4`-budget soundness package for a local pair-list decoder on incidence compressed
edges.
-/
theorem exists_leftLists_pairDecoderValue_le_delta_of_outerSound_budget
    (Dloc :
      SmallLocalPairListDecoder (SmallLabelSpace q r) Table
        (AffineProjectionIncidenceCompressedEdge G r))
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (left right : AffineProjectionIncidenceCompressedEdge G r → Patch)
    (ℓ : Patch → Table)
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {η s δ : ℝ} {B : ℕ}
    (hδ0 : 0 ≤ δ)
    (hτδ : Dloc.tau ≤ δ / 4)
    (hη0 : 0 < η) (hηδ : η ≤ δ / 4)
    (hs0 : 0 ≤ s)
    (houterBudget :
      (quotientFiberCoverListSize q r η : ℝ) *
          ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s ≤ δ / 4)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hmass_le_one : Dloc.compatibleMass w left right ℓ ≤ 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hright : G.RightDegreeBound B)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        Dloc.compressedValue w left right ℓ ≤ δ := by
  classical
  rcases exists_leftLists_value_le_delta_of_outerSound_budget
      (G := G) (r := r) w
      (fun e : AffineProjectionIncidenceCompressedEdge G r =>
        Dloc.localValue e (ℓ (left e)) (ℓ (right e)))
      (Dloc.Compatible left right ℓ)
      decoded
      hδ0 Dloc.tau_nonneg hτδ hη0 hηδ hs0 houterBudget hsum
      (le_of_lt Dloc.tau_lt_one)
      (by
        intro e
        simpa [SmallLocalPairListDecoder.Compatible] using
          Dloc.sound e (ℓ (left e)) (ℓ (right e)))
      hmass_le_one hmarg hright hSound with
    ⟨LU, hLUcard, hvalue⟩
  refine ⟨LU, hLUcard, ?_⟩
  exact hvalue

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
