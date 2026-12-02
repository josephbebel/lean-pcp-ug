import UniqueGames.ConstantRegime.FilteredDiagonal.Full.CrossMass

/-!
# Rank-one frequencies on a permuted edge

A label permutation preserves the answer-aligned rank-one image. On its complement, the
absolute cross contribution is bounded by the geometric mean of the two omitted masses.
-/

namespace UniqueGames.ConstantRegime

open Boolean

noncomputable section

/-- Pull back an ambient frequency by the tuple permutation of the edge. -/
def filteredDiagPermuteAmbient {q m r : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (y : FilteredDiagAmbient q m r) : FilteredDiagAmbient q m r :=
  fun z => y (filteredDiagPermuteTuple σ z)

theorem filteredDiagPermuteQueryFrequency_rankOne
    {q m r ℓ : ℕ} [NeZero q] (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r) :
    filteredDiagPermuteQueryFrequency σ (filteredDiagQueryCharCoeff α y) =
      filteredDiagQueryCharCoeff α (filteredDiagPermuteAmbient σ y) := rfl

theorem filteredDiagPermuteQueryFrequency_mem_rankOne_iff
    {q m r ℓ : ℕ} [NeZero q] (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :
    filteredDiagPermuteQueryFrequency σ β ∈ Set.range (filteredDiagQueryCharCoeff α) ↔
      β ∈ Set.range (filteredDiagQueryCharCoeff α) := by
  let e := filteredDiagPermuteQueryFrequencyEquiv (q := q) (r := r) (ℓ := ℓ) σ
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨filteredDiagPermuteAmbient σ.symm y, ?_⟩
    change e.symm (filteredDiagQueryCharCoeff α y) = β
    rw [hy]
    exact e.symm_apply_apply β
  · rintro ⟨y, rfl⟩
    exact ⟨filteredDiagPermuteAmbient σ y, rfl⟩

theorem filteredDiagCodebookPred_permuteAmbient_iff
    {q m r : ℕ} [NeZero q] (σ : Equiv.Perm (Fin m)) (y : FilteredDiagAmbient q m r) :
    filteredDiagCodebookPred (filteredDiagPermuteAmbient σ y) ↔ filteredDiagCodebookPred y := by
  have hdiag (τ : Equiv.Perm (Fin m)) (z : FilteredDiagTuple m r) :
      filteredDiagIsDiagTuple (filteredDiagPermuteTuple τ z) ↔ filteredDiagIsDiagTuple z := by
    change (∀ j, τ (z j) = τ (z 0)) ↔ _
    simp [filteredDiagIsDiagTuple]
  constructor
  · intro h z hz
    have he : filteredDiagPermuteTuple σ (filteredDiagPermuteTuple σ.symm z) = z := by
      funext j
      simp [filteredDiagPermuteTuple]
    have hzero := h (filteredDiagPermuteTuple σ.symm z)
      (fun hd => hz ((hdiag σ.symm z).mp hd))
    simpa only [filteredDiagPermuteAmbient, he] using hzero
  · intro h z hz
    exact h (filteredDiagPermuteTuple σ z) (fun hd => hz ((hdiag σ z).mp hd))

theorem filteredDiagFullEdgeCoeff_rankOne_permuted_eq_ambientZeroProb
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal) (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) (y : FilteredDiagAmbient q m r) :
    filteredDiagFullEdgeCoeff μ σ (filteredDiagQueryCharCoeff α y) =
      filteredDiagAmbientZeroProb μ (filteredDiagPermuteAmbient σ y) := by
  unfold filteredDiagFullEdgeCoeff filteredDiagAmbientZeroProb
  simp_rw [filteredDiagPermuteQueryFrequency_rankOne, filteredDiagFullAnswerProjection_queryCharCoeff,
    smul_answer_eq_zero_iff hα]

/-- The phase-independent mass of cross terms outside the two aligned rank-one images. -/
def filteredDiagOmittedCrossMass
    {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) : ℝ := by
  classical
  exact ∑ α ∈ Finset.univ.erase 0,
    ∑ β ∈ (Finset.univ.image (filteredDiagQueryCharCoeff α))ᶜ, filteredDiagCrossMass Fu Fv σ α β

theorem filteredDiagOmittedCrossMass_le_sqrt
    {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) :
    filteredDiagOmittedCrossMass Fu Fv σ ≤
      Real.sqrt (filteredDiagOmittedRankOneMass Fu * filteredDiagOmittedRankOneMass Fv) := by
  classical
  let A := (Finset.univ : Finset (FilteredDiagAnswer q ℓ)).erase 0
  let O (α : FilteredDiagAnswer q ℓ) :=
    (Finset.univ.image (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) α))ᶜ
  let e := filteredDiagPermuteQueryFrequencyEquiv (q := q) (r := r) (ℓ := ℓ) σ
  have hu (α : FilteredDiagAnswer q ℓ) :
      (∑ β ∈ O α, filteredDiagFullJointMass Fu α (e β)) =
        ∑ β ∈ O α, filteredDiagFullJointMass Fu α β := by
    apply Finset.sum_equiv e
    · intro β
      have h := filteredDiagPermuteQueryFrequency_mem_rankOne_iff σ α β
      simp only [O, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
      exact not_congr h.symm
    · intro β _
      rfl
  have hc := ForMathlib.sum_sum_sqrt_product_le A O
    (fun α β => filteredDiagFullJointMass Fu α (e β)) (filteredDiagFullJointMass Fv)
    (fun α β => filteredDiagFullJointMass_nonneg Fu α _) (filteredDiagFullJointMass_nonneg Fv)
  simp_rw [hu] at hc
  exact hc

end

end UniqueGames.ConstantRegime
