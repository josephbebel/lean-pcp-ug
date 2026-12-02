import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTailDecoding
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.SingletonCrossMass
import UniqueGames.ConstantRegime.FilteredDiagonal.General.CodebookZeroProbLaw

/-!
# Two-proof decoding for the product tail sampler

The retained non-singleton terms have coefficients at most the bad baseline coefficient.
An omitted term can cost up to one, so its excess over that coefficient is charged to the
geometric mean of the two omitted masses.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagProductTail_edgeCoeff_mul_crossMass_le_of_omitted_bound
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : filteredDiagFoldedProof Fv) (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) (β : FilteredDiagQueryFrequency q m r ℓ)
    {b c : ℝ} (hb : filteredDiagBadCoeff q (r + 2) ≤ b)
    (hh : b ≤ filteredDiagHonestCoeff q (r + 2))
    (hc : β ∉ Set.range (filteredDiagQueryCharCoeff α) →
      filteredDiagFullJointMass Fv α β ≠ 0 →
      filteredDiagFullEdgeCoeff (filteredDiagProductTailLaw q m r).p σ β ≤ c) :
    let μ := (filteredDiagProductTailLaw q m r).p
    let x := filteredDiagCrossMass Fu Fv σ α β
    let g := filteredDiagHonestCoeff q (r + 2) - b
    filteredDiagFullEdgeCoeff μ σ β * x ≤ b * x +
      (c - b) * (if β ∈ Set.range (filteredDiagQueryCharCoeff α) then 0 else x) +
      g * (∑ i : Fin m, if β = filteredDiagQueryCharCoeff α (filteredDiagBasisVector (σ i))
        then x else 0) := by
  classical
  let : Fact (1 < q) := ⟨by omega⟩
  dsimp only
  let μ := (filteredDiagProductTailLaw q m r).p
  let x := filteredDiagCrossMass Fu Fv σ α β
  let h := filteredDiagHonestCoeff q (r + 2)
  let g := h - b
  let K := filteredDiagFullEdgeCoeff μ σ β
  let I (i : Fin m) := if β = filteredDiagQueryCharCoeff α (filteredDiagBasisVector (σ i))
    then x else 0
  change K * x ≤ b * x + (c - b) * (if β ∈ Set.range (filteredDiagQueryCharCoeff α)
    then 0 else x) + g * (∑ i, I i)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hg : 0 ≤ g := sub_nonneg.mpr hh
  have hI (i : Fin m) : 0 ≤ I i := by
    unfold I
    split <;> first | exact hx | exact le_rfl
  have hG : 0 ≤ g * (∑ i, I i) := mul_nonneg hg (Finset.sum_nonneg fun i _ => hI i)
  by_cases hv : filteredDiagFullJointMass Fv α β = 0
  · have hx0 : x = 0 := by
      unfold x filteredDiagCrossMass
      rw [hv, mul_zero, Real.sqrt_zero]
    rw [hx0]
    simpa using hG
  by_cases hrange : β ∈ Set.range (filteredDiagQueryCharCoeff α)
  · rw [ite_eq_left hrange, mul_zero, add_zero]
    · obtain ⟨y, hy⟩ := hrange
      by_cases hycode : filteredDiagCodebookPred y
      · let c := filteredDiagDiagCoeff y
        have himage : filteredDiagQueryCharCoeff α (filteredDiagCodebookFreq c) = β := by
          rw [filteredDiagCodebookFreq_eq_of_pred hycode, hy]
        have hfold : filteredDiagFoldedCoeff c :=
          filteredDiagFoldedCoeff_of_nonzero_codebookJointMass Fv hFv α hα c (by rwa [himage])
        have hK : K = filteredDiagAcceptCoeff q (r + 2) (filteredDiagCoeffSupport c).card := by
          unfold K
          rw [← himage]
          exact filteredDiagFullEdgeCoeff_eq_acceptCoeff_of_codebookZeroProbLaw μ σ
            (filteredDiagCodebookZeroProb_productTailLaw hq) α hα c
        by_cases hcard : (filteredDiagCoeffSupport c).card = 1
        · obtain ⟨j, hj⟩ :=
            (filteredDiagCoeffSupport_card_one_iff_singleton_of_folded hq hfold).mp hcard
          let i := σ.symm j
          have hi : β = filteredDiagQueryCharCoeff α (filteredDiagBasisVector (σ i)) := by
            rw [← himage, show σ i = j from σ.apply_symm_apply j, hj]
            rfl
          have hbound : x ≤ ∑ i, I i := by
            have hs : I i ≤ ∑ i, I i := Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ i)
            simpa only [I, ite_eq_left hi] using hs
          rw [hK, hcard, filteredDiagAcceptCoeff_one]
          change h * x ≤ b * x + g * ∑ i, I i
          have := mul_le_mul_of_nonneg_left hbound hg
          dsimp [g] at this ⊢
          linarith only [this]
        · have hc0 : c ≠ 0 := by
            intro hz
            simp [hz, filteredDiagFoldedCoeff] at hfold
          have hk_le : K ≤ b := by
            rw [hK]
            exact (filteredDiagAcceptCoeff_le_of_support_ge hq
              (filteredDiagFoldedMinSupport_le_support_card_of_nonzero_not_singleton
                hq hc0 hfold hcard)).trans hb
          linarith only [mul_le_mul_of_nonneg_right hk_le hx, hG]
      · have hperm : ¬ filteredDiagCodebookPred (filteredDiagPermuteAmbient σ y) :=
          fun hc => hycode ((filteredDiagCodebookPred_permuteAmbient_iff σ y).mp hc)
        have hK : K = 1 / q := by
          unfold K
          rw [← hy, filteredDiagFullEdgeCoeff_rankOne_permuted_eq_ambientZeroProb μ σ α hα]
          exact filteredDiagAmbientZeroProb_productTailLaw_offCodebook _ hperm
        have hk_le : K ≤ b := hK.le.trans ((filteredDiagUniformCoeff_le_badCoeff hq).trans hb)
        linarith only [mul_le_mul_of_nonneg_right hk_le hx, hG]
  · rw [ite_eq_right hrange]
    linarith only [mul_le_mul_of_nonneg_right (hc hrange hv) hx, hG]

theorem filteredDiagProductTailEdgeAcceptance_le_alignedSingletonMass_of_omitted_bound
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : filteredDiagFoldedProof Fv) (σ : Equiv.Perm (Fin m))
    {b c : ℝ} (hb : filteredDiagBadCoeff q (r + 2) ≤ b)
    (hh : b ≤ filteredDiagHonestCoeff q (r + 2)) (hbc : b ≤ c)
    (hc : ∀ (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ),
      α ≠ 0 → β ∉ Set.range (filteredDiagQueryCharCoeff α) →
      filteredDiagFullJointMass Fv α β ≠ 0 →
      filteredDiagFullEdgeCoeff (filteredDiagProductTailLaw q m r).p σ β ≤ c) :
    filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p Fu Fv σ ≤
      1 / filteredDiagAnswerSize q ℓ + (1 - 1 / filteredDiagAnswerSize q ℓ) * b +
      (c - b) *
        Real.sqrt (filteredDiagOmittedRankOneMass Fu * filteredDiagOmittedRankOneMass Fv) +
      (filteredDiagHonestCoeff q (r + 2) - b) *
        ∑ i : Fin m, Real.sqrt
          (filteredDiagNormalizedProofMass Fu (filteredDiagBasisVector i) *
            filteredDiagNormalizedProofMass Fv (filteredDiagBasisVector (σ i))) := by
  classical
  let μ := (filteredDiagProductTailLaw q m r).p
  let A := (Finset.univ : Finset (FilteredDiagAnswer q ℓ)).erase 0
  let x := filteredDiagCrossMass Fu Fv σ
  let g := filteredDiagHonestCoeff q (r + 2) - b
  let Q : ℝ := filteredDiagAnswerSize q ℓ
  let y (α : FilteredDiagAnswer q ℓ) (i : Fin m) :=
    filteredDiagQueryCharCoeff α (filteredDiagBasisVector (r := r) (σ i))
  let O (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :=
    if β ∈ Set.range (filteredDiagQueryCharCoeff α) then 0 else x α β
  let I (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :=
    ∑ i : Fin m, if β = y α i then x α β else 0
  have hsum :
      (∑ α ∈ A, ∑ β, filteredDiagFullEdgeCoeff μ σ β * x α β) ≤
        b * (∑ α ∈ A, ∑ β, x α β) +
        (c - b) * (∑ α ∈ A, ∑ β, O α β) +
        g * (∑ α ∈ A, ∑ β, I α β) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β _ => ?_
    have hα0 := (Finset.mem_erase.mp hα).1
    exact filteredDiagProductTail_edgeCoeff_mul_crossMass_le_of_omitted_bound hq Fu Fv hFv σ
      α hα0 β hb hh (hc α β hα0)
  have hO : (∑ α ∈ A, ∑ β, O α β) = filteredDiagOmittedCrossMass Fu Fv σ := by
    unfold filteredDiagOmittedCrossMass
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show (Finset.univ.image (filteredDiagQueryCharCoeff α))ᶜ =
      Finset.univ.filter (fun β => β ∉ Set.range (filteredDiagQueryCharCoeff α)) by
        ext β
        simp [Set.mem_range]]
    rw [Finset.sum_filter]
    unfold O
    exact Finset.sum_congr rfl fun β _ => by
      by_cases hβ : β ∈ Set.range (filteredDiagQueryCharCoeff α) <;> simp [hβ, x]
  have hI : (∑ α ∈ A, ∑ β, I α β) = ∑ i : Fin m, ∑ α ∈ A, x α (y α i) := by
    calc
      (∑ α ∈ A, ∑ β, I α β) = ∑ α ∈ A, ∑ i : Fin m, x α (y α i) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        unfold I
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by simp
      _ = _ := Finset.sum_comm
  rw [hO, hI] at hsum
  have hb0 : 0 ≤ b :=
    (by positivity : (0 : ℝ) ≤ 1 / q).trans ((filteredDiagUniformCoeff_le_badCoeff hq).trans hb)
  have hg : 0 ≤ g := sub_nonneg.mpr hh
  have hmain := filteredDiagEdgeAcceptance_le_crossMass μ filteredDiagProductTailLaw_sum Fu Fv σ
  change filteredDiagEdgeAcceptance μ Fu Fv σ ≤ 1 / Q +
    (∑ α ∈ A, ∑ β, filteredDiagFullEdgeCoeff μ σ β * x α β) at hmain
  have htotal : b * (∑ α ∈ A, ∑ β, x α β) ≤ b * (1 - 1 / Q) :=
    mul_le_mul_of_nonneg_left (sum_filteredDiagCrossMass_nonzero_answer_le Fu Fv σ) hb0
  have hom := mul_le_mul_of_nonneg_left (filteredDiagOmittedCrossMass_le_sqrt Fu Fv σ) (sub_nonneg.mpr hbc)
  let L := ∑ i : Fin m, Real.sqrt
    (filteredDiagNormalizedProofMass Fu (filteredDiagBasisVector i) *
      filteredDiagNormalizedProofMass Fv (filteredDiagBasisVector (σ i)))
  have hsingle : g * (∑ i : Fin m, ∑ α ∈ A, x α (y α i)) ≤ g * L :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => sum_filteredDiagCrossMass_singleton_le Fu Fv σ i)) hg
  change filteredDiagEdgeAcceptance μ Fu Fv σ ≤ 1 / Q + (1 - 1 / Q) * b +
    (c - b) * Real.sqrt (filteredDiagOmittedRankOneMass Fu * filteredDiagOmittedRankOneMass Fv) + g * L
  linarith only [hmain, hsum, htotal, hom, hsingle]

theorem filteredDiagProductTail_edgeCoeff_mul_crossMass_le
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : filteredDiagFoldedProof Fv) (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) (β : FilteredDiagQueryFrequency q m r ℓ) :
    let μ := (filteredDiagProductTailLaw q m r).p
    let x := filteredDiagCrossMass Fu Fv σ α β
    let b := filteredDiagBadCoeff q (r + 2)
    let g := filteredDiagHonestCoeff q (r + 2) - b
    filteredDiagFullEdgeCoeff μ σ β * x ≤ b * x +
      (1 - b) * (if β ∈ Set.range (filteredDiagQueryCharCoeff α) then 0 else x) +
      g * (∑ i : Fin m, if β = filteredDiagQueryCharCoeff α (filteredDiagBasisVector (σ i))
        then x else 0) := by
  apply filteredDiagProductTail_edgeCoeff_mul_crossMass_le_of_omitted_bound
    hq Fu Fv hFv σ α hα β le_rfl
  · apply filteredDiagAcceptCoeff_le_of_support_ge hq
    unfold filteredDiagFoldedMinSupport
    split <;> omega
  · intro _ _
    exact filteredDiagFullEdgeCoeff_le_one _ σ β filteredDiagProductTailLaw_sum

theorem filteredDiagProductTailEdgeAcceptance_le_alignedSingletonMass
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : filteredDiagFoldedProof Fv) (σ : Equiv.Perm (Fin m)) :
    filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p Fu Fv σ ≤
      filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
      (1 - filteredDiagBadCoeff q (r + 2)) *
        Real.sqrt (filteredDiagOmittedRankOneMass Fu * filteredDiagOmittedRankOneMass Fv) +
      (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) *
        ∑ i : Fin m, Real.sqrt
          (filteredDiagNormalizedProofMass Fu (filteredDiagBasisVector i) *
            filteredDiagNormalizedProofMass Fv (filteredDiagBasisVector (σ i))) := by
  apply filteredDiagProductTailEdgeAcceptance_le_alignedSingletonMass_of_omitted_bound
    hq Fu Fv hFv σ le_rfl
  · apply filteredDiagAcceptCoeff_le_of_support_ge hq
    unfold filteredDiagFoldedMinSupport
    split <;> omega
  · rw [← filteredDiagAcceptCoeff_zero (q := q) (d := r + 2) (NeZero.ne q)]
    exact filteredDiagAcceptCoeff_le_of_support_ge hq (Nat.zero_le _)
  · intro α β _ _ _
    exact filteredDiagFullEdgeCoeff_le_one _ σ β filteredDiagProductTailLaw_sum

/-- A corrected acceptance margin forces matching singleton labels on both ends of the edge. -/
theorem exists_aligned_filteredDiagSingletonMass_ge_of_productTailEdgeAcceptance
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFv : filteredDiagFoldedProof Fv) (σ : Equiv.Perm (Fin m))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hacc : filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
        (1 - filteredDiagBadCoeff q (r + 2)) *
          Real.sqrt (filteredDiagOmittedRankOneMass Fu * filteredDiagOmittedRankOneMass Fv) + ε ≤
      filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p Fu Fv σ) :
    ∃ i : Fin m,
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2 ≤
        filteredDiagNormalizedProofMass Fu (filteredDiagBasisVector i) ∧
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2 ≤
        filteredDiagNormalizedProofMass Fv (filteredDiagBasisVector (σ i)) := by
  let g := filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)
  have hg : 0 < g := filteredDiagGap_pos_of_arity hq (by omega)
  have hs : ε / g ≤ ∑ i : Fin m, Real.sqrt
      (filteredDiagNormalizedProofMass Fu (filteredDiagBasisVector i) *
        filteredDiagNormalizedProofMass Fv (filteredDiagBasisVector (σ i))) := by
    refine (div_le_iff₀ hg).mpr ?_
    have h := filteredDiagProductTailEdgeAcceptance_le_alignedSingletonMass hq Fu Fv hFv σ
    rw [mul_comm]
    linarith only [hacc, h]
  obtain ⟨i, hiu, hiv⟩ :=
    filteredDiag_exists_aligned_label_with_sq_mass hm σ
      (fun i => filteredDiagNormalizedProofMass Fu (filteredDiagBasisVector i))
      (fun i => filteredDiagNormalizedProofMass Fv (filteredDiagBasisVector i))
      (fun i => filteredDiagNormalizedProofMass_nonneg Fu _)
      (fun i => filteredDiagNormalizedProofMass_nonneg Fv _)
      (fun i => filteredDiagNormalizedProofMass_le_one Fu _)
      (fun i => filteredDiagNormalizedProofMass_le_one Fv _)
      (ε / g) (div_nonneg hε hg.le) hs
  rw [div_div] at hiu hiv
  exact ⟨i, hiu, hiv⟩

end

end UniqueGames.ConstantRegime
