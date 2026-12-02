import UniqueGames.ConstantRegime.FilteredDiagonal.Full.QueryOrthogonality

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.Inversion

Fourier inversion on the full filtered-diagonal query-frequency space.

This is the next concrete step after full-query orthogonality: summing the full Fourier
coefficients of a proof against the query characters reconstructs the projected answer character.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

lemma filteredDiagCavg_mul_const_complex
    {α : Type*} [Fintype α]
    (f : α → ℂ) (z : ℂ) :
    filteredDiagCavg (fun x => f x * z) = filteredDiagCavg f * z := by
  unfold filteredDiagCavg
  change (∑ x : α, f x * z) / (Fintype.card α : ℂ)
      = (∑ x : α, f x) / (Fintype.card α : ℂ) * z
  rw [← Finset.sum_mul]
  ring

theorem sum_filteredDiagFullQueryChar_mul_conj_eq_card_indicator
    {q m r ℓ : ℕ} [NeZero q]
    (X X' : FilteredDiagQuerySpace q m r ℓ) :
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
      filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
        * Complex.conj
            (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X')
      =
    if X = X' then (Fintype.card (FilteredDiagQueryFrequency q m r ℓ) : ℂ) else 0 := by
  have h :=
    filteredDiagCavg_fullQueryChar_mul_conj_eq_indicator
      (q := q) (m := m) (r := r) (ℓ := ℓ) X X'
  unfold filteredDiagCavg at h
  have hcard :
      (Fintype.card (FilteredDiagQueryFrequency q m r ℓ) : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hXX' : X = X'
  · rw [ite_eq_left hXX']
    rw [ite_eq_left hXX'] at h
    have hsum := (div_eq_iff hcard).mp h
    simpa using hsum
  · rw [ite_eq_right hXX']
    rw [ite_eq_right hXX'] at h
    rcases (div_eq_zero_iff.mp h) with hsum | hden
    · exact hsum
    · exact False.elim (hcard hden)

theorem sum_filteredDiagFullProofCoeff_mul_queryChar_eq_answerChar
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ)
    (X : FilteredDiagQuerySpace q m r ℓ) :
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
        * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
      =
    filteredDiagAnswerChar (q := q) α (F X) := by
  let f : FilteredDiagQuerySpace q m r ℓ → ℂ := fun X =>
    filteredDiagAnswerChar (q := q) α (F X)
  calc
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
          * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
      =
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        filteredDiagCavg (fun X' : FilteredDiagQuerySpace q m r ℓ =>
          f X'
            * (Complex.conj
                (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X')
              * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        rw [filteredDiagFullProofCoeff]
        change
          filteredDiagCavg (fun X' : FilteredDiagQuerySpace q m r ℓ =>
            f X' * Complex.conj
              (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X'))
            * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
            =
          filteredDiagCavg (fun X' : FilteredDiagQuerySpace q m r ℓ =>
            f X'
              * (Complex.conj
                  (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X')
                * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X))
        rw [← filteredDiagCavg_mul_const_complex]
        refine congrArg filteredDiagCavg ?_
        funext X'
        ring
    _ =
      filteredDiagCavg (fun X' : FilteredDiagQuerySpace q m r ℓ =>
        ∑ β : FilteredDiagQueryFrequency q m r ℓ,
          f X'
            * (Complex.conj
                (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X')
              * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)) := by
        unfold filteredDiagCavg
        have hsumcomm :
            (∑ β : FilteredDiagQueryFrequency q m r ℓ,
              ∑ X' : FilteredDiagQuerySpace q m r ℓ,
                f X'
                  * (Complex.conj
                      (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X')
                    * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X))
              =
            ∑ X' : FilteredDiagQuerySpace q m r ℓ,
              ∑ β : FilteredDiagQueryFrequency q m r ℓ,
                f X'
                  * (Complex.conj
                      (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X')
                    * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X) := by
          exact Finset.sum_comm
        rw [← Finset.sum_div]
        rw [hsumcomm]
    _ =
      filteredDiagCavg (fun X' : FilteredDiagQuerySpace q m r ℓ =>
        f X'
          * ∑ β : FilteredDiagQueryFrequency q m r ℓ,
              filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
                * Complex.conj
                    (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X')) := by
        refine congrArg filteredDiagCavg ?_
        funext X'
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro β hβ
        ring
    _ =
      filteredDiagCavg (fun X' : FilteredDiagQuerySpace q m r ℓ =>
        f X'
          * (if X = X' then (Fintype.card (FilteredDiagQueryFrequency q m r ℓ) : ℂ) else 0)) := by
        refine congrArg filteredDiagCavg ?_
        funext X'
        rw [sum_filteredDiagFullQueryChar_mul_conj_eq_card_indicator
          (q := q) (m := m) (r := r) (ℓ := ℓ) X X']
    _ =
      filteredDiagCavg (fun X' : FilteredDiagQuerySpace q m r ℓ =>
        f X' * ((Fintype.card (FilteredDiagQuerySpace q m r ℓ)) : ℂ)
          * (if X = X' then (1 : ℂ) else 0)) := by
        refine congrArg filteredDiagCavg ?_
        funext X'
        have hcard :
            (Fintype.card (FilteredDiagQueryFrequency q m r ℓ) : ℂ)
              =
            (Fintype.card (FilteredDiagQuerySpace q m r ℓ) : ℂ) := by
          have hcardNat :
              Fintype.card (FilteredDiagQueryFrequency q m r ℓ)
                =
              Fintype.card (FilteredDiagQuerySpace q m r ℓ) :=
            (Fintype.card_congr
              (filteredDiagFlattenQueryEquiv (q := q) (m := m) (r := r) (ℓ := ℓ))).symm
          exact_mod_cast hcardNat
        by_cases hXX' : X = X'
        · rw [ite_eq_left hXX', ite_eq_left hXX', hcard]
          ring
        · rw [ite_eq_right hXX', ite_eq_right hXX']
          ring
    _ =
      filteredDiagAnswerChar (q := q) α (F X) := by
        unfold filteredDiagCavg
        let C : ℂ := (Fintype.card (FilteredDiagQuerySpace q m r ℓ) : ℂ)
        change
          (∑ X' : FilteredDiagQuerySpace q m r ℓ,
            f X' * C * (if X = X' then (1 : ℂ) else 0)) / C
            =
          filteredDiagAnswerChar (q := q) α (F X)
        have hsum :
            ∑ X' : FilteredDiagQuerySpace q m r ℓ,
              f X' * C * (if X = X' then (1 : ℂ) else 0)
              =
            f X * C := by
          rw [Finset.sum_eq_single X]
          · simp [C]
          · intro X' hX' hne
            simp [hne.symm]
          · intro hX
            exact False.elim (hX (Finset.mem_univ X))
        rw [hsum]
        have hC : C ≠ 0 := by
          dsimp [C]
          exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [mul_div_cancel_right₀ (f X) hC]

end

end UniqueGames.ConstantRegime
