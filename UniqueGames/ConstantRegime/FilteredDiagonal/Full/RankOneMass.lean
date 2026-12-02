import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ToCoeffAcceptance

/-!
# Fourier mass outside the answer-aligned rank-one frequencies

For each nonzero answer frequency `α`, the retained frequencies have the form
`(z,j) ↦ y z * α j`. The missing mass is the sum of the full joint Fourier masses over the
complement of this image. Retained mass, omitted mass, and the constant atom sum to one.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The mass at nonzero answer frequencies omitted by the rank-one profile. -/
def filteredDiagOmittedRankOneMass {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) : ℝ := by
  classical
  exact ∑ α ∈ Finset.univ.erase 0,
    ∑ β ∈ (Finset.univ.image
      (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α))ᶜ,
      filteredDiagFullJointMass F α β

theorem filteredDiagFullJointMass_nonneg {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :
    0 ≤ filteredDiagFullJointMass F α β := by
  unfold filteredDiagFullJointMass filteredDiagFullProofMassAt
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

theorem filteredDiagOmittedRankOneMass_nonneg {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    0 ≤ filteredDiagOmittedRankOneMass F := by
  unfold filteredDiagOmittedRankOneMass
  exact Finset.sum_nonneg (fun α _ => Finset.sum_nonneg
    (fun β _ => filteredDiagFullJointMass_nonneg F α β))

theorem filteredDiagOmittedRankOneMass_eq_zero_iff {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagOmittedRankOneMass F = 0 ↔
      ∀ (α : FilteredDiagAnswer q ℓ), α ≠ 0 →
        ∀ β ∉ Set.range (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α),
          filteredDiagFullJointMass F α β = 0 := by
  classical
  unfold filteredDiagOmittedRankOneMass
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun α _ => Finset.sum_nonneg
    (fun β _ => filteredDiagFullJointMass_nonneg F α β))]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_range]
  congr! 3 with α _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun β _ => filteredDiagFullJointMass_nonneg F α β)]
  simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]

theorem sum_filteredDiagNormalizedProofMass_add_omittedRankOneMass
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    (∑ y : FilteredDiagAmbient q m r, filteredDiagNormalizedProofMass F y) +
      filteredDiagOmittedRankOneMass F = 1 - 1 / filteredDiagAnswerSize q ℓ := by
  classical
  let A := (Finset.univ : Finset (FilteredDiagAnswer q ℓ)).erase 0
  let J := filteredDiagFullJointMass F
  let e (α : FilteredDiagAnswer q ℓ) :=
    filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
  let S (α : FilteredDiagAnswer q ℓ) := Finset.univ.image (e α)
  have hpart (α : FilteredDiagAnswer q ℓ) (hα : α ∈ A) :
      (∑ y : FilteredDiagAmbient q m r, J α (e α y)) + (∑ β ∈ (S α)ᶜ, J α β) =
        ∑ β, J α β := by
    have himage : (∑ β ∈ S α, J α β) = ∑ y : FilteredDiagAmbient q m r, J α (e α y) := by
      apply Finset.sum_image
      intro y _ y' _ he
      exact filteredDiagQueryCharCoeff_injective_of_nonzero_answer (Finset.mem_erase.mp hα).1 he
    rw [← himage, Finset.sum_add_sum_compl]
  have hzero : (∑ β, J 0 β) = 1 / filteredDiagAnswerSize q ℓ := by
    rw [Finset.sum_eq_single 0]
    · exact filteredDiagFullJointMass_zero_zero F
    · intro β _ hβ
      exact filteredDiagFullJointMass_zero_of_zero_answer_ne_zero_freq F hβ
    · simp
  have htotal : (∑ α ∈ A, ∑ β, J α β) + (∑ β, J 0 β) = 1 := by
    unfold A
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
    exact sum_filteredDiagFullJointMass_eq_one F
  simp_rw [filteredDiagNormalizedProofMass_eq_sum_fullJointMass_rankOne]
  rw [Finset.sum_comm]
  change (∑ α ∈ A, ∑ y : FilteredDiagAmbient q m r, J α (e α y)) +
    (∑ α ∈ A, ∑ β ∈ (S α)ᶜ, J α β) = _
  rw [← Finset.sum_add_distrib, ← hzero, eq_sub_iff_add_eq]
  rw [← htotal]
  exact congrArg (· + ∑ β, J 0 β) (Finset.sum_congr rfl hpart)

theorem sum_filteredDiagNormalizedProofMass_le_one_sub_uniform
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    (∑ y : FilteredDiagAmbient q m r, filteredDiagNormalizedProofMass F y) ≤
      1 - 1 / filteredDiagAnswerSize q ℓ := by
  rw [← sum_filteredDiagNormalizedProofMass_add_omittedRankOneMass F]
  exact le_add_of_nonneg_right (filteredDiagOmittedRankOneMass_nonneg F)

theorem filteredDiagNormalizedProofMass_le_one
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r) :
    filteredDiagNormalizedProofMass F y ≤ 1 := by
  calc
    filteredDiagNormalizedProofMass F y ≤
        ∑ z : FilteredDiagAmbient q m r, filteredDiagNormalizedProofMass F z :=
      Finset.single_le_sum
        (fun z _ => div_nonneg (filteredDiagProofMass_nonneg F z) (by positivity)) (Finset.mem_univ y)
    _ ≤ 1 - 1 / filteredDiagAnswerSize q ℓ :=
      sum_filteredDiagNormalizedProofMass_le_one_sub_uniform F
    _ ≤ 1 := sub_le_self _ (by positivity)

end

end UniqueGames.ConstantRegime
