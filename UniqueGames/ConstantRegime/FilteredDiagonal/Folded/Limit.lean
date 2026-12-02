import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.MixedProofMass

/-!
# Limits of foldedness

The mixed-coordinate example gives an explicit obstruction to universal
rank-one codebook support, even when restricted to folded proofs.
-/

namespace UniqueGames.ConstantRegime

/-- The assertion that every folded proof has rank-one codebook support
at each nonzero answer frequency. -/
def filteredDiagFoldedRankOneCodebookSupport
    {q m r ℓ : ℕ} [NeZero q] : Prop :=
  ∀ (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ),
    filteredDiagFoldedProof F →
    ∀ (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ),
      α ≠ 0 → filteredDiagFullJointMass F α β ≠ 0 →
        ∃ c : Fin m → ZMod q,
          β = filteredDiagQueryCharCoeff α (filteredDiagCodebookFreq c)

/-- An explicit folded proof has Fourier coefficient one at a frequency
outside the answer-aligned rank-one profile over any nontrivial residue ring. -/
theorem exists_foldedProof_nonrankOne_fullCoeff_of_two_answers
    {q m r ℓ : ℕ} [NeZero q] [Nontrivial (ZMod q)] (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ∃ (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
      (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ),
      filteredDiagFoldedProof F ∧ α ≠ 0 ∧ filteredDiagFullProofCoeff F α β = 1 ∧
        β ∉ Set.range (filteredDiagQueryCharCoeff α) := by
  classical
  let u : Fin m := ⟨0, by omega⟩
  let v : Fin m := ⟨1, by omega⟩
  let j₀ : Fin ℓ := ⟨0, by omega⟩
  let j₁ : Fin ℓ := ⟨1, by omega⟩
  have huv : v ≠ u := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  have hj : j₁ ≠ j₀ := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  let α : FilteredDiagAnswer q ℓ := Pi.single j₀ 1
  let F := filteredDiagMixedProof (q := q) (r := r) u v j₀ j₁
  let β := filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α
  refine ⟨F, α, β, filteredDiagMixedProof_folded u v j₀ j₁, ?_, ?_, ?_⟩
  · intro h
    have h₀ := congrFun h j₀
    simp [α] at h₀
  · change filteredDiagFullProofCoeff (filteredDiagMixedProof u v j₀ j₁) α β = 1
    rw [filteredDiagFullProofCoeff_mixedProof, ite_eq_left rfl]
  · intro h
    obtain ⟨x, hx⟩ := (filteredDiagMixedFullFrequency_mem_rankOne_iff_exists_mul huv α).mp h
    have h₁ := hx j₁
    simp [α, hj] at h₁

theorem not_filteredDiagFoldedRankOneCodebookSupport_of_two_answers
    {q m r ℓ : ℕ} [NeZero q] [Nontrivial (ZMod q)] (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ¬ filteredDiagFoldedRankOneCodebookSupport (q := q) (m := m) (r := r) (ℓ := ℓ) := by
  intro hsupp
  obtain ⟨F, α, β, hfold, hα, hcoeff, hβ⟩ :=
    exists_foldedProof_nonrankOne_fullCoeff_of_two_answers (q := q) (r := r) hm hℓ
  have hmass : filteredDiagFullJointMass F α β ≠ 0 := by
    unfold filteredDiagFullJointMass filteredDiagFullProofMassAt
    rw [hcoeff]
    apply div_ne_zero (by simp)
    show (filteredDiagAnswerSize q ℓ : ℝ) ≠ 0
    exact_mod_cast (show filteredDiagAnswerSize q ℓ ≠ 0 by
      unfold filteredDiagAnswerSize
      exact pow_ne_zero ℓ (NeZero.ne q))
  obtain ⟨c, hc⟩ := hsupp F hfold α β hα hmass
  exact hβ ⟨filteredDiagCodebookFreq c, hc.symm⟩

theorem not_filteredDiagRankOneCodebookSupport_of_two_answers
    {q m r ℓ : ℕ} [NeZero q] [Nontrivial (ZMod q)] (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ¬ filteredDiagRankOneCodebookSupport (q := q) (m := m) (r := r) (ℓ := ℓ) := by
  intro hsupp
  exact not_filteredDiagFoldedRankOneCodebookSupport_of_two_answers (q := q) (r := r) hm hℓ
    (fun F _ => hsupp F)

end UniqueGames.ConstantRegime
