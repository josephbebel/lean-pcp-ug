import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RankOneMass

/-!
# Retained and omitted contributions to one-proof acceptance

The retained part of the full joint Fourier expansion is the rank-one profile weighted by
ambient zero probabilities. The remaining contribution is between zero and the omitted mass
for any normalized tail law.
-/

namespace UniqueGames.ConstantRegime

open Boolean

noncomputable section

/-- The weighted probability that the ambient pairing with a tail increment is zero. -/
def filteredDiagAmbientZeroProb {q m r : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal) (y : FilteredDiagAmbient q m r) : ℝ :=
  wavg (μ := μ) (fun b => if (∑ z, y z * b z) = 0 then 1 else 0)

theorem filteredDiagAmbientZeroProb_codebook {q m r : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal) (c : Fin m → ZMod q) :
    filteredDiagAmbientZeroProb μ (filteredDiagCodebookFreq c) =
      filteredDiagCodebookZeroProb μ c := by
  unfold filteredDiagAmbientZeroProb filteredDiagCodebookZeroProb
  simp_rw [filteredDiagCodebookFreq_weightedSum]

theorem filteredDiagFullEdgeCoeff_rankOne_eq_ambientZeroProb
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) (y : FilteredDiagAmbient q m r) :
    filteredDiagFullEdgeCoeff μ (Equiv.refl (Fin m)) (filteredDiagQueryCharCoeff α y) =
      filteredDiagAmbientZeroProb μ y := by
  have hperm : filteredDiagPermuteQueryFrequency (Equiv.refl (Fin m))
      (filteredDiagQueryCharCoeff α y) = filteredDiagQueryCharCoeff α y := by
    funext p
    rfl
  unfold filteredDiagFullEdgeCoeff filteredDiagAmbientZeroProb
  simp_rw [hperm, filteredDiagFullAnswerProjection_queryCharCoeff, smul_answer_eq_zero_iff hα]

theorem filteredDiagFullEdgeCoeff_nonneg {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal) (σ : Equiv.Perm (Fin m))
    (β : FilteredDiagQueryFrequency q m r ℓ) :
    0 ≤ filteredDiagFullEdgeCoeff μ σ β := by
  unfold filteredDiagFullEdgeCoeff wavg
  refine Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) ?_
  dsimp only
  split <;> norm_num

theorem filteredDiagFullEdgeCoeff_le_one {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal) (σ : Equiv.Perm (Fin m))
    (β : FilteredDiagQueryFrequency q m r ℓ) (hμ : ∑ b, (μ b : ℝ) = 1) :
    filteredDiagFullEdgeCoeff μ σ β ≤ 1 := by
  refine le_trans ?_ (le_of_eq hμ)
  unfold filteredDiagFullEdgeCoeff wavg
  refine Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (by positivity) ?_
  dsimp only
  split <;> norm_num

/-- The exact contribution to self-acceptance from the frequencies outside the rank-one image. -/
def filteredDiagOmittedRankOneAcceptance
    {q m r ℓ : ℕ} [NeZero q] (μ : FilteredDiagAmbient q m r → NNReal)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) : ℝ := by
  classical
  exact ∑ α ∈ Finset.univ.erase 0,
    ∑ β ∈ (Finset.univ.image (filteredDiagQueryCharCoeff α))ᶜ,
      filteredDiagFullEdgeCoeff μ (Equiv.refl (Fin m)) β * filteredDiagFullJointMass F α β

theorem filteredDiagOmittedRankOneAcceptance_nonneg
    {q m r ℓ : ℕ} [NeZero q] (μ : FilteredDiagAmbient q m r → NNReal)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    0 ≤ filteredDiagOmittedRankOneAcceptance μ F := by
  unfold filteredDiagOmittedRankOneAcceptance
  exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
    mul_nonneg (filteredDiagFullEdgeCoeff_nonneg μ _ β) (filteredDiagFullJointMass_nonneg F α β)

theorem filteredDiagOmittedRankOneAcceptance_le_mass
    {q m r ℓ : ℕ} [NeZero q] (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b, (μ b : ℝ) = 1)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagOmittedRankOneAcceptance μ F ≤ filteredDiagOmittedRankOneMass F := by
  unfold filteredDiagOmittedRankOneAcceptance filteredDiagOmittedRankOneMass
  exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
    mul_le_of_le_one_left (filteredDiagFullJointMass_nonneg F α β)
      (filteredDiagFullEdgeCoeff_le_one μ _ β hμ)

/-- The exact full expansion split into its constant atom, retained part and omitted part. -/
theorem filteredDiagEdgeAcceptance_self_eq_retained_add_omitted
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b, (μ b : ℝ) = 1)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagEdgeAcceptance μ F F (Equiv.refl (Fin m)) =
      1 / filteredDiagAnswerSize q ℓ +
        (∑ y, filteredDiagAmbientZeroProb μ y * filteredDiagNormalizedProofMass F y) +
        filteredDiagOmittedRankOneAcceptance μ F := by
  classical
  let A := (Finset.univ : Finset (FilteredDiagAnswer q ℓ)).erase 0
  let J := filteredDiagFullJointMass F
  let e (α : FilteredDiagAnswer q ℓ) :=
    filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
  let S (α : FilteredDiagAnswer q ℓ) := Finset.univ.image (e α)
  let K (β : FilteredDiagQueryFrequency q m r ℓ) :=
    filteredDiagFullEdgeCoeff μ (Equiv.refl (Fin m)) β
  have hpart (α : FilteredDiagAnswer q ℓ) (hα : α ∈ A) :
      (∑ β, K β * J α β) =
        (∑ y, filteredDiagAmbientZeroProb μ y * J α (e α y)) +
        ∑ β ∈ (S α)ᶜ, K β * J α β := by
    have hn := (Finset.mem_erase.mp hα).1
    rw [← Finset.sum_add_sum_compl (S α)]
    congr 1
    unfold S
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun y _ => by
        rw [show K (e α y) = _ from filteredDiagFullEdgeCoeff_rankOne_eq_ambientZeroProb μ α hn y]
    · intro y _ y' _ hy
      exact filteredDiagQueryCharCoeff_injective_of_nonzero_answer hn hy
  have hnonzero : (∑ α ∈ A, ∑ β, K β * J α β) =
      (∑ y, filteredDiagAmbientZeroProb μ y * filteredDiagNormalizedProofMass F y) +
      filteredDiagOmittedRankOneAcceptance μ F := by
    simp_rw [filteredDiagNormalizedProofMass_eq_sum_fullJointMass_rankOne, Finset.mul_sum]
    change (∑ α ∈ A, ∑ β, K β * J α β) =
      (∑ y, ∑ α ∈ A, filteredDiagAmbientZeroProb μ y * J α (e α y)) +
        (∑ α ∈ A, ∑ β ∈ (S α)ᶜ, K β * J α β)
    rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpart
  have hzero : (∑ β, K β * J 0 β) = 1 / filteredDiagAnswerSize q ℓ := by
    rw [Finset.sum_eq_single 0]
    · change filteredDiagFullEdgeCoeff μ (Equiv.refl (Fin m)) (0 : FilteredDiagQueryFrequency q m r ℓ)
          * filteredDiagFullJointMass F 0 0 = _
      rw [filteredDiagFullEdgeCoeff_zero μ hμ, filteredDiagFullJointMass_zero_zero F, one_mul]
    · intro β _ hβ
      change K β * filteredDiagFullJointMass F 0 β = 0
      rw [filteredDiagFullJointMass_zero_of_zero_answer_ne_zero_freq F hβ, mul_zero]
    · simp
  rw [filteredDiagEdgeAcceptance_self_eq_fullJointMassSum μ F]
  change (∑ α, ∑ β, K β * J α β) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : FilteredDiagAnswer q ℓ)),
    hnonzero, hzero]
  ring

end

end UniqueGames.ConstantRegime
