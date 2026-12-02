import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.NormalizedExpansions
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RetainedAcceptance

/-!
# Relating coefficient decoding to actual verifier acceptance

The full expansion partitions into the constant atom, codebook mass, off-codebook rank-one
mass, and mass outside the rank-one image. A bound on the codebook zero probabilities therefore
gives a decoding bound for the verifier with a measured correction for the two outside sectors.
-/

namespace UniqueGames.ConstantRegime

open Boolean

noncomputable section

/-- The contribution to self-acceptance from rank-one frequencies whose tails are off codebook. -/
def filteredDiagOffCodebookAcceptance
    {q m r ℓ : ℕ} [NeZero q] (μ : FilteredDiagAmbient q m r → NNReal)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) : ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y => ¬filteredDiagCodebookPred y),
    filteredDiagAmbientZeroProb μ y * filteredDiagNormalizedProofMass F y

theorem filteredDiagOffCodebookAcceptance_le_mass
    {q m r ℓ : ℕ} [NeZero q] (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b, (μ b : ℝ) = 1)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagOffCodebookAcceptance μ F ≤
      filteredDiagOffCodebookMass (filteredDiagNormalizedProofMass F) := by
  unfold filteredDiagOffCodebookAcceptance filteredDiagOffCodebookMass
  refine Finset.sum_le_sum fun y _ => mul_le_of_le_one_left
    (filteredDiagNormalizedProofMass_nonneg F y) ?_
  refine le_trans ?_ (le_of_eq hμ)
  unfold filteredDiagAmbientZeroProb wavg
  refine Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (by positivity) ?_
  dsimp only
  split <;> norm_num

theorem filteredDiagEdgeAcceptance_self_eq_codebook_add_outside
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b, (μ b : ℝ) = 1)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagEdgeAcceptance μ F F (Equiv.refl (Fin m)) =
      1 / filteredDiagAnswerSize q ℓ +
        (∑ c : Fin m → ZMod q, filteredDiagCodebookZeroProb μ c *
          filteredDiagAmbientCoeffProfile (filteredDiagNormalizedProofMass F) c) +
        filteredDiagOffCodebookAcceptance μ F +
        filteredDiagOmittedRankOneAcceptance μ F := by
  classical
  let g (y : FilteredDiagAmbient q m r) :=
    filteredDiagAmbientZeroProb μ y * filteredDiagNormalizedProofMass F y
  have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := filteredDiagCodebookPred (q := q) (m := m) (r := r)) (f := g)
  rw [← sum_filteredDiagAmbientCoeffProfile_eq_sum_filter_codebook g] at h
  change (∑ c : Fin m → ZMod q, filteredDiagAmbientCoeffProfile g c) +
    filteredDiagOffCodebookAcceptance μ F = ∑ y, g y at h
  rw [filteredDiagEdgeAcceptance_self_eq_retained_add_omitted μ hμ F]
  change 1 / filteredDiagAnswerSize q ℓ + (∑ y, g y) +
    filteredDiagOmittedRankOneAcceptance μ F = _
  rw [← h, ← add_assoc]
  simp only [filteredDiagAmbientCoeffProfile, g, filteredDiagAmbientZeroProb_codebook]

theorem filteredDiagAugmentedCoeffAcceptance_eq_codebook_add_empty
    {q m r Q d : ℕ} [NeZero q] (ν : FilteredDiagAmbient q m r → ℝ)
    (hν : ν 0 = 0) :
    filteredDiagCoeffAcceptance d (filteredDiagAugmentedCoeffMass (Q := Q) ν) =
      1 / Q + (∑ c : Fin m → ZMod q, filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card *
        filteredDiagAmbientCoeffProfile ν c) + filteredDiagOffCodebookMass ν := by
  classical
  rw [filteredDiagCoeffAcceptance_eq_sum_mul]
  let s := (Finset.univ : Finset (Fin m → ZMod q)).erase 0
  let A (c : Fin m → ZMod q) := filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card
  let f (c : Fin m → ZMod q) := filteredDiagAugmentedCoeffMass (Q := Q) ν c * A c
  let g (c : Fin m → ZMod q) := A c * filteredDiagAmbientCoeffProfile ν c
  change (∑ c, f c) = 1 / Q + (∑ c, g c) + filteredDiagOffCodebookMass ν
  have hfg : (∑ c ∈ s, f c) = ∑ c ∈ s, g c := by
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [f, g, filteredDiagAugmentedCoeffMass, ite_eq_right (Finset.mem_erase.mp hc).1]
    exact mul_comm _ _
  have hA : A 0 = 1 := by
    simp [A, filteredDiagCoeffSupport, filteredDiagAcceptCoeff_zero (NeZero.ne q)]
  have hf : f 0 = 1 / Q + filteredDiagOffCodebookMass ν := by
    simp [f, filteredDiagAugmentedCoeffMass, hA]
  have hg : g 0 = 0 := by
    simp [g, filteredDiagAmbientCoeffProfile, filteredDiagCodebookFreq_zero, hν]
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ 0),
    ← Finset.sum_erase_add _ g (Finset.mem_univ 0)]
  change (∑ c ∈ s, f c) + f 0 = 1 / Q + ((∑ c ∈ s, g c) + g 0) + _
  rw [hfg, hf, hg]
  ring

theorem filteredDiagEdgeAcceptance_self_le_coeffAcceptance_add_omittedMass
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b, (μ b : ℝ) = 1)
    (hcode : ∀ c : Fin m → ZMod q, filteredDiagCodebookZeroProb μ c ≤
      filteredDiagAcceptCoeff q (r + 2) (filteredDiagCoeffSupport c).card)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F) :
    filteredDiagEdgeAcceptance μ F F (Equiv.refl (Fin m)) ≤
      filteredDiagCoeffAcceptance (r + 2)
        (filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
          (filteredDiagNormalizedProofMass F)) +
      filteredDiagOmittedRankOneMass F := by
  let ν := filteredDiagNormalizedProofMass F
  have hz : ν 0 = 0 := by
    unfold ν filteredDiagNormalizedProofMass
    rw [filteredDiagProofMass_zero_eq_zero F hF, zero_div]
  rw [filteredDiagEdgeAcceptance_self_eq_codebook_add_outside μ hμ F,
    filteredDiagAugmentedCoeffAcceptance_eq_codebook_add_empty _ hz]
  have hterms : (∑ c : Fin m → ZMod q,
      filteredDiagCodebookZeroProb μ c * filteredDiagAmbientCoeffProfile ν c) ≤
      ∑ c : Fin m → ZMod q, filteredDiagAcceptCoeff q (r + 2) (filteredDiagCoeffSupport c).card *
        filteredDiagAmbientCoeffProfile ν c := by
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hcode c)
      (filteredDiagNormalizedProofMass_nonneg F _)
  linarith [filteredDiagOffCodebookAcceptance_le_mass μ hμ F,
    filteredDiagOmittedRankOneAcceptance_le_mass μ hμ F]

/-- A margin above the verifier baseline gives singleton mass after charging for both outside
sectors, even when the normalized augmented coefficient table has total mass below one. -/
theorem exists_filteredDiagSingletonLineMass_ge_of_actualAcceptance
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b, (μ b : ℝ) = 1)
    (hcode : ∀ c : Fin m → ZMod q, filteredDiagCodebookZeroProb μ c ≤
      filteredDiagAcceptCoeff q (r + 2) (filteredDiagCoeffSupport c).card)
    (hq : 2 ≤ q) (hm : 1 ≤ m)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F) {ε : ℝ}
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hacc :
      filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
        (1 - filteredDiagBadCoeff q (r + 2)) *
          (filteredDiagOffCodebookMass (filteredDiagNormalizedProofMass F) +
            filteredDiagOmittedRankOneMass F) + ε ≤
      filteredDiagEdgeAcceptance μ F F (Equiv.refl (Fin m))) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))) ≤
        filteredDiagAmbientBasisMass (filteredDiagNormalizedProofMass F) i := by
  apply exists_filteredDiagBasisMass_ge_of_normalizedCoeffAcceptance hq hm F hF hgap
  have hupper := filteredDiagEdgeAcceptance_self_le_coeffAcceptance_add_omittedMass μ hμ hcode F hF
  nlinarith only [hacc, hupper]

end

end UniqueGames.ConstantRegime
