import UniqueGames.ConstantRegime.FilteredDiagonal.Full.Inversion

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.Parseval

Parseval identities for the full filtered-diagonal query-frequency expansion.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

lemma conj_filteredDiagCavg
    {α : Type*} [Fintype α]
    (f : α → ℂ) :
    Complex.conj (filteredDiagCavg f) = filteredDiagCavg (fun x => Complex.conj (f x)) := by
  unfold filteredDiagCavg
  simp

lemma conj_filteredDiagFullProofCoeff
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ) :
    Complex.conj (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
      =
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
      Complex.conj (filteredDiagAnswerChar (q := q) α (F X))
        * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X) := by
  rw [filteredDiagFullProofCoeff, conj_filteredDiagCavg]
  refine congrArg filteredDiagCavg ?_
  funext X
  simp [Complex.conj_mul, mul_comm]

theorem sum_filteredDiagFullProofCoeff_mul_conj_eq_cavg
    {q m r ℓ : ℕ} [NeZero q]
    (F G : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) :
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
        * Complex.conj
            (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) G α β)
      =
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
      filteredDiagAnswerChar (q := q) α (F X)
        * Complex.conj (filteredDiagAnswerChar (q := q) α (G X))) := by
  let coeffF : FilteredDiagQueryFrequency q m r ℓ → ℂ := fun β =>
    filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
  let coeffG : FilteredDiagQueryFrequency q m r ℓ → ℂ := fun β =>
    filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) G α β
  let f : FilteredDiagQuerySpace q m r ℓ → ℂ := fun X =>
    filteredDiagAnswerChar (q := q) α (F X)
  let g : FilteredDiagQuerySpace q m r ℓ → ℂ := fun X =>
    filteredDiagAnswerChar (q := q) α (G X)
  have hsum :
      filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
        (∑ β : FilteredDiagQueryFrequency q m r ℓ,
            coeffF β
              * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)
          * Complex.conj (g X))
        =
      ∑ β : FilteredDiagQueryFrequency q m r ℓ, coeffF β * Complex.conj (coeffG β) := by
    calc
      filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
          (∑ β : FilteredDiagQueryFrequency q m r ℓ,
              coeffF β
                * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)
            * Complex.conj (g X))
        =
      filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
          ∑ β : FilteredDiagQueryFrequency q m r ℓ,
            coeffF β
              * (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
                * Complex.conj (g X))) := by
          refine congrArg filteredDiagCavg ?_
          funext X
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro β hβ
          ring
      _ =
      ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        coeffF β
          * filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
              filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
                * Complex.conj (g X)) := by
          unfold filteredDiagCavg
          have hsumcomm :
              (∑ X : FilteredDiagQuerySpace q m r ℓ,
                ∑ β : FilteredDiagQueryFrequency q m r ℓ,
                  coeffF β
                    * (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
                      * Complex.conj (g X)))
                =
              ∑ β : FilteredDiagQueryFrequency q m r ℓ,
                ∑ X : FilteredDiagQuerySpace q m r ℓ,
                  coeffF β
                    * (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
                      * Complex.conj (g X)) := by
            exact Finset.sum_comm
          rw [hsumcomm]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro β hβ
          have hmulsum :
              (∑ X : FilteredDiagQuerySpace q m r ℓ,
                coeffF β
                  * (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
                    * Complex.conj (g X)))
                =
              coeffF β
                * ∑ X : FilteredDiagQuerySpace q m r ℓ,
                  filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
                    * Complex.conj (g X) := by
            exact (Finset.mul_sum (Finset.univ)
              (fun X : FilteredDiagQuerySpace q m r ℓ =>
                filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
                  * Complex.conj (g X)) (coeffF β)).symm
          rw [hmulsum]
          ring
      _ =
      ∑ β : FilteredDiagQueryFrequency q m r ℓ, coeffF β * Complex.conj (coeffG β) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          rw [conj_filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) G α β]
          simp [g, mul_comm]
  calc
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        coeffF β * Complex.conj (coeffG β)
      =
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
      (∑ β : FilteredDiagQueryFrequency q m r ℓ,
          coeffF β
            * filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)
        * Complex.conj (g X)) := by
        exact hsum.symm
    _ =
      filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
        f X * Complex.conj (g X)) := by
        refine congrArg filteredDiagCavg ?_
        funext X
        rw [sum_filteredDiagFullProofCoeff_mul_queryChar_eq_answerChar
          (q := q) (m := m) (r := r) (ℓ := ℓ) F α X]
    _ = _ := by rfl

theorem sum_filteredDiagFullProofCoeff_mul_conj_eq_one
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) :
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
        * Complex.conj
            (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
      =
    1 := by
  calc
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
          * Complex.conj
              (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
      =
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
      filteredDiagAnswerChar (q := q) α (F X)
        * Complex.conj (filteredDiagAnswerChar (q := q) α (F X))) := by
        simpa using sum_filteredDiagFullProofCoeff_mul_conj_eq_cavg
          (q := q) (m := m) (r := r) (ℓ := ℓ) F F α
    _ = 1 := by
        unfold filteredDiagCavg
        refine (div_eq_iff ?_).2 ?_
        · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp [filteredDiagAnswerChar_mul_conj_eq_subChar]

theorem sum_normSq_filteredDiagFullProofCoeff_eq_one
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) :
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
      Complex.normSq
        (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
      =
    1 := by
  have h :=
    sum_filteredDiagFullProofCoeff_mul_conj_eq_one
      (q := q) (m := m) (r := r) (ℓ := ℓ) F α
  have h' :
      ((∑ β : FilteredDiagQueryFrequency q m r ℓ,
          Complex.normSq
            (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)) : ℂ)
        = 1 := by
    simpa [Complex.mul_conj] using h
  exact_mod_cast h'

theorem sum_normSq_filteredDiagFullProofCoeff_eq_one_on_diagAnswerSum
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ) :
    ∑ β ∈ Finset.univ.filter
        (fun β : FilteredDiagQueryFrequency q m r ℓ =>
          filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β = α),
      Complex.normSq
        (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
      =
    1 := by
  classical
  calc
    ∑ β ∈ Finset.univ.filter
        (fun β : FilteredDiagQueryFrequency q m r ℓ =>
          filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β = α),
        Complex.normSq
          (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
      =
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
      Complex.normSq
        (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β) := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro β hβ
        by_cases hβα :
            filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β = α
        · simp [hβα]
        · simp [hβα,
            filteredDiagFullProofCoeff_eq_zero_of_diagAnswerSum_ne
              (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α β hβα]
    _ = 1 := sum_normSq_filteredDiagFullProofCoeff_eq_one
      (q := q) (m := m) (r := r) (ℓ := ℓ) F α

end

end UniqueGames.ConstantRegime
