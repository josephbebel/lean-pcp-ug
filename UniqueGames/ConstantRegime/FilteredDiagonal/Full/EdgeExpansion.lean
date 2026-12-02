import UniqueGames.ConstantRegime.FilteredDiagonal.Full.EdgeCoefficients

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.EdgeExpansion

Fixed-answer-frequency Fourier expansion of the verifier correlation under the right-query map.

This is the first exact full-frequency expansion step for the general two-proof acceptance.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- The permutation action on full query frequencies is an equivalence. -/
def filteredDiagPermuteQueryFrequencyEquiv
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) :
    FilteredDiagQueryFrequency q m r ℓ ≃ FilteredDiagQueryFrequency q m r ℓ where
  toFun := filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ
  invFun := filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ.symm
  left_inv := by
    intro β
    funext p
    rcases p with ⟨z, j⟩
    have hz :
        filteredDiagPermuteTuple (m := m) (r := r) σ
            (filteredDiagPermuteTuple (m := m) (r := r) σ.symm z)
          =
        z := by
      ext k
      simp [filteredDiagPermuteTuple]
    simp [filteredDiagPermuteQueryFrequency, hz]
  right_inv := by
    intro β
    funext p
    rcases p with ⟨z, j⟩
    have hz :
        filteredDiagPermuteTuple (m := m) (r := r) σ.symm
            (filteredDiagPermuteTuple (m := m) (r := r) σ z)
          =
        z := by
      ext k
      simp [filteredDiagPermuteTuple]
    simp [filteredDiagPermuteQueryFrequency, hz]

theorem filteredDiagCavg_answerChar_mul_conj_rightQuery_eq_sum_fullCoeffs
    {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ)
    (a : FilteredDiagAnswer q ℓ)
    (b : FilteredDiagAmbient q m r) :
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
      filteredDiagAnswerChar (q := q) α (Fu X)
        * Complex.conj
            (filteredDiagAnswerChar (q := q) α
              (Fv (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))))
      =
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α
          (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)
        * Complex.conj
            (stdLinearAddCharPi (q := q) (ι := Fin ℓ)
              (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
                (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ)
                  σ β) b) a)
        * Complex.conj
            (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fv α β) := by
  let G : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ :=
    fun X => Fv (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)
  have hparseval :=
    sum_filteredDiagFullProofCoeff_mul_conj_eq_cavg
      (q := q) (m := m) (r := r) (ℓ := ℓ) Fu G α
  calc
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
        filteredDiagAnswerChar (q := q) α (Fu X)
          * Complex.conj
              (filteredDiagAnswerChar (q := q) α
                (Fv (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))))
      =
    ∑ γ : FilteredDiagQueryFrequency q m r ℓ,
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α γ
        * Complex.conj
            (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) G α γ) := by
        simpa [G] using hparseval.symm
    _ =
      ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α
            (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)
          * Complex.conj
                (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) G α
                  (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)) := by
        symm
        change
          (∑ β : FilteredDiagQueryFrequency q m r ℓ,
            filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α
                ((filteredDiagPermuteQueryFrequencyEquiv
                  (q := q) (m := m) (r := r) (ℓ := ℓ) σ) β)
              * Complex.conj
                  (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) G α
                    ((filteredDiagPermuteQueryFrequencyEquiv
                      (q := q) (m := m) (r := r) (ℓ := ℓ) σ) β))) =
            ∑ γ : FilteredDiagQueryFrequency q m r ℓ,
              filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α γ
                * Complex.conj
                    (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) G α γ)
        exact
          Equiv.sum_comp
            (filteredDiagPermuteQueryFrequencyEquiv (q := q) (m := m) (r := r) (ℓ := ℓ) σ)
            (g := fun γ : FilteredDiagQueryFrequency q m r ℓ =>
              filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α γ
                * Complex.conj
                    (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) G α γ))
    _ =
      ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α
            (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)
          * Complex.conj
              (stdLinearAddCharPi (q := q) (ι := Fin ℓ)
                (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
                  (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ)
                    σ β) b) a)
          * Complex.conj
              (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fv α β) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        rw [filteredDiagFullProofCoeff_precomp_rightQuery
          (q := q) (m := m) (r := r) (ℓ := ℓ) Fv σ α β a b]
        rw [Complex.conj_mul]
        ring

theorem ofReal_filteredDiagEdgeAcceptance_eq_fullCoeffAverage
    {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) :
    Complex.ofReal (filteredDiagEdgeAcceptance (q := q) (m := m) (r := r) (ℓ := ℓ) μ Fu Fv σ)
      =
    filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
      filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
        filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
          ∑ β : FilteredDiagQueryFrequency q m r ℓ,
            filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α
                (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)
              * Complex.conj
                  (stdLinearAddCharPi (q := q) (ι := Fin ℓ)
                    (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
                      (filteredDiagPermuteQueryFrequency
                        (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b) a)
              * Complex.conj
                  (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fv α β)))) := by
  rw [ofReal_filteredDiagEdgeAcceptance_eq_filteredDiagCavg
    (q := q) (m := m) (r := r) (ℓ := ℓ) μ Fu Fv σ]
  calc
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
        filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
          filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
            filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
              filteredDiagAnswerChar (q := q) α (Fu X)
                * Complex.conj
                    (filteredDiagAnswerChar (q := q) α
                      (Fv (filteredDiagRightQuery
                        (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)))))))
        =
      filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
        filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
          filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
            filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
              filteredDiagAnswerChar (q := q) α (Fu X)
                * Complex.conj
                    (filteredDiagAnswerChar (q := q) α
                      (Fv (filteredDiagRightQuery
                        (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))))))) := by
        exact filteredDiagCavg_comm
          (f := fun X (a : FilteredDiagAnswer q ℓ) =>
            filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
              filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
                filteredDiagAnswerChar (q := q) α (Fu X)
                  * Complex.conj
                      (filteredDiagAnswerChar (q := q) α
                        (Fv (filteredDiagRightQuery
                          (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))))))
    _ =
      filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
        filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
          filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
            filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
              filteredDiagAnswerChar (q := q) α (Fu X)
                * Complex.conj
                    (filteredDiagAnswerChar (q := q) α
                      (Fv (filteredDiagRightQuery
                        (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))))))) := by
        refine congrArg (filteredDiagCavg (α := FilteredDiagAnswer q ℓ)) ?_
        funext a
        rw [filteredDiagCavg_CWavg_comm (μ := μ)
          (f := fun X (b : FilteredDiagAmbient q m r) =>
            filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
              filteredDiagAnswerChar (q := q) α (Fu X)
                * Complex.conj
                    (filteredDiagAnswerChar (q := q) α
                      (Fv (filteredDiagRightQuery
                        (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)))))]
        refine congrArg (filteredDiagCWavg μ) ?_
        funext b
        exact filteredDiagCavg_comm
          (f := fun X (α : FilteredDiagAnswer q ℓ) =>
            filteredDiagAnswerChar (q := q) α (Fu X)
              * Complex.conj
                  (filteredDiagAnswerChar (q := q) α
                    (Fv (filteredDiagRightQuery
                      (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))))
    _ =
      filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
        filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
          filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
            ∑ β : FilteredDiagQueryFrequency q m r ℓ,
              filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α
                  (filteredDiagPermuteQueryFrequency
                    (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)
                * Complex.conj
                    (stdLinearAddCharPi (q := q) (ι := Fin ℓ)
                      (filteredDiagFullAnswerProjection
                        (q := q) (m := m) (r := r) (ℓ := ℓ)
                        (filteredDiagPermuteQueryFrequency
                          (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b) a)
                * Complex.conj
                    (filteredDiagFullProofCoeff
                      (q := q) (m := m) (r := r) (ℓ := ℓ) Fv α β)))) := by
        refine congrArg (filteredDiagCavg (α := FilteredDiagAnswer q ℓ)) ?_
        funext a
        refine congrArg (filteredDiagCWavg μ) ?_
        funext b
        refine congrArg (filteredDiagCavg (α := FilteredDiagAnswer q ℓ)) ?_
        funext α
        exact filteredDiagCavg_answerChar_mul_conj_rightQuery_eq_sum_fullCoeffs
          (q := q) (m := m) (r := r) (ℓ := ℓ) Fu Fv σ α a b

/-- Full-frequency edge coefficient after averaging over the verifier tail increment law. -/
def filteredDiagFullEdgeCoeff
    {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (σ : Equiv.Perm (Fin m))
    (β : FilteredDiagQueryFrequency q m r ℓ) : ℝ :=
  wavg (μ := μ) (fun b =>
    if filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
        (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
    then (1 : ℝ) else 0)

theorem filteredDiagCavg_answerChar_eq_indicator_zero
    {q ℓ : ℕ} [NeZero q]
    (a0 : FilteredDiagAnswer q ℓ) :
    filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
      stdLinearAddCharPi (q := q) (ι := Fin ℓ) a0 a)
      =
    if a0 = 0 then (1 : ℂ) else 0 := by
  unfold filteredDiagCavg
  rw [sum_stdLinearAddCharPi_eq_ite (q := q) (ι := Fin ℓ) a0]
  by_cases h0 : a0 = 0
  · simp [h0]
  · simp [h0]

theorem filteredDiagCavg_conj_answerChar_eq_indicator_zero
    {q ℓ : ℕ} [NeZero q]
    (a0 : FilteredDiagAnswer q ℓ) :
    filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
      Complex.conj (stdLinearAddCharPi (q := q) (ι := Fin ℓ) a0 a))
      =
    if a0 = 0 then (1 : ℂ) else 0 := by
  unfold filteredDiagCavg
  rw [show
      (∑ a : FilteredDiagAnswer q ℓ,
        Complex.conj (stdLinearAddCharPi (q := q) (ι := Fin ℓ) a0 a))
        =
      Complex.conj
        (∑ a : FilteredDiagAnswer q ℓ,
          stdLinearAddCharPi (q := q) (ι := Fin ℓ) a0 a) by
        simp]
  rw [sum_stdLinearAddCharPi_eq_ite (q := q) (ι := Fin ℓ) a0]
  by_cases h0 : a0 = 0
  · simp [h0]
  · simp [h0]

theorem ofReal_filteredDiagEdgeAcceptance_eq_fullCoeffExpansion
    {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) :
    Complex.ofReal (filteredDiagEdgeAcceptance (q := q) (m := m) (r := r) (ℓ := ℓ) μ Fu Fv σ)
      =
    filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
      ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α
            (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)
          * (filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ β : ℂ)
          * Complex.conj
              (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fv α β)) := by
  rw [ofReal_filteredDiagEdgeAcceptance_eq_fullCoeffAverage
    (q := q) (m := m) (r := r) (ℓ := ℓ) μ Fu Fv σ]
  let U : FilteredDiagAnswer q ℓ → FilteredDiagQueryFrequency q m r ℓ → ℂ :=
    fun α β =>
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fu α
        (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)
  let V : FilteredDiagAnswer q ℓ → FilteredDiagQueryFrequency q m r ℓ → ℂ :=
    fun α β =>
      Complex.conj
        (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) Fv α β)
  let C :
      FilteredDiagQueryFrequency q m r ℓ →
        FilteredDiagAmbient q m r → FilteredDiagAnswer q ℓ → ℂ :=
    fun β b a =>
      Complex.conj
        (stdLinearAddCharPi (q := q) (ι := Fin ℓ)
          (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
            (filteredDiagPermuteQueryFrequency
              (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b) a)
  change
    filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
      filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
        filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
          ∑ β : FilteredDiagQueryFrequency q m r ℓ, U α β * C β b a * V α β)))
      =
    filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
      ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        U α β
          * (filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ β : ℂ)
          * V α β)
  calc
    filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
        filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
          filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
            ∑ β : FilteredDiagQueryFrequency q m r ℓ, U α β * C β b a * V α β)))
        =
      filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
        filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
          filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
            ∑ β : FilteredDiagQueryFrequency q m r ℓ, U α β * C β b a * V α β))) := by
        refine congrArg (filteredDiagCavg (α := FilteredDiagAnswer q ℓ)) ?_
        funext a
        exact (filteredDiagCavg_CWavg_comm
          (μ := μ)
          (f := fun α (b : FilteredDiagAmbient q m r) =>
            ∑ β : FilteredDiagQueryFrequency q m r ℓ, U α β * C β b a * V α β)).symm
    _ =
      filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
        filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
          filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
            ∑ β : FilteredDiagQueryFrequency q m r ℓ, U α β * C β b a * V α β))) := by
        exact filteredDiagCavg_comm
          (f := fun a (α : FilteredDiagAnswer q ℓ) =>
            filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
              ∑ β : FilteredDiagQueryFrequency q m r ℓ, U α β * C β b a * V α β))
    _ =
      filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
        filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
          filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
            ∑ β : FilteredDiagQueryFrequency q m r ℓ, U α β * C β b a * V α β))) := by
        refine congrArg (filteredDiagCavg (α := FilteredDiagAnswer q ℓ)) ?_
        funext α
        exact filteredDiagCavg_CWavg_comm
          (μ := μ)
          (f := fun a (b : FilteredDiagAmbient q m r) =>
            ∑ β : FilteredDiagQueryFrequency q m r ℓ, U α β * C β b a * V α β)
    _ =
      filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
        filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
          ∑ β : FilteredDiagQueryFrequency q m r ℓ,
            U α β
              * (if filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
                    (filteredDiagPermuteQueryFrequency
                      (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                 then (1 : ℂ) else 0)
              * V α β)) := by
        refine congrArg (filteredDiagCavg (α := FilteredDiagAnswer q ℓ)) ?_
        funext α
        refine congrArg (filteredDiagCWavg μ) ?_
        funext b
        rw [filteredDiagCavg_sum
          (f := fun β (a : FilteredDiagAnswer q ℓ) => U α β * C β b a * V α β)]
        refine Finset.sum_congr rfl ?_
        intro β _hβ
        calc
          filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ => U α β * C β b a * V α β)
              =
            U α β * filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ => C β b a) * V α β := by
              exact filteredDiagCavg_const_mul_mul (U α β) (V α β) (fun a => C β b a)
          _ =
            U α β
              * (if filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
                    (filteredDiagPermuteQueryFrequency
                      (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                 then (1 : ℂ) else 0)
              * V α β := by
              dsimp [C]
              rw [filteredDiagCavg_conj_answerChar_eq_indicator_zero
                (q := q) (ℓ := ℓ)
                (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
                  (filteredDiagPermuteQueryFrequency
                    (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b)]
    _ =
      filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
        ∑ β : FilteredDiagQueryFrequency q m r ℓ,
          U α β
            * (filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ β : ℂ)
            * V α β) := by
        refine congrArg (filteredDiagCavg (α := FilteredDiagAnswer q ℓ)) ?_
        funext α
        rw [filteredDiagCWavg_sum
          (μ := μ)
          (f := fun β (b : FilteredDiagAmbient q m r) =>
            U α β
              * (if filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
                    (filteredDiagPermuteQueryFrequency
                      (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                 then (1 : ℂ) else 0)
              * V α β)]
        refine Finset.sum_congr rfl ?_
        intro β _hβ
        calc
          filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
                U α β
                  * (if filteredDiagFullAnswerProjection
                        (q := q) (m := m) (r := r) (ℓ := ℓ)
                        (filteredDiagPermuteQueryFrequency
                          (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                     then (1 : ℂ) else 0)
                  * V α β)
              =
            U α β
              * filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
                  if filteredDiagFullAnswerProjection
                        (q := q) (m := m) (r := r) (ℓ := ℓ)
                        (filteredDiagPermuteQueryFrequency
                          (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                  then (1 : ℂ) else 0)
              * V α β := by
              exact filteredDiagCWavg_const_mul_mul μ (U α β) (V α β)
                (fun b : FilteredDiagAmbient q m r =>
                  if filteredDiagFullAnswerProjection
                        (q := q) (m := m) (r := r) (ℓ := ℓ)
                        (filteredDiagPermuteQueryFrequency
                          (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                  then (1 : ℂ) else 0)
          _ =
            U α β
              * (filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ β : ℂ)
              * V α β := by
              have hcw :
                  filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
                    if filteredDiagFullAnswerProjection
                          (q := q) (m := m) (r := r) (ℓ := ℓ)
                          (filteredDiagPermuteQueryFrequency
                            (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                    then (1 : ℂ) else 0)
                    =
                    (filteredDiagFullEdgeCoeff
                      (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ β : ℂ) := by
                unfold filteredDiagFullEdgeCoeff
                have hindicator :
                    (fun b : FilteredDiagAmbient q m r =>
                      if filteredDiagFullAnswerProjection
                            (q := q) (m := m) (r := r) (ℓ := ℓ)
                            (filteredDiagPermuteQueryFrequency
                              (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                      then (1 : ℂ) else 0)
                      =
                    (fun b : FilteredDiagAmbient q m r =>
                      Complex.ofReal
                        (if filteredDiagFullAnswerProjection
                              (q := q) (m := m) (r := r) (ℓ := ℓ)
                              (filteredDiagPermuteQueryFrequency
                                (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                         then (1 : ℝ) else 0)) := by
                  funext b
                  by_cases hb :
                      filteredDiagFullAnswerProjection
                            (q := q) (m := m) (r := r) (ℓ := ℓ)
                            (filteredDiagPermuteQueryFrequency
                              (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                  · simp [hb]
                  · simp [hb]
                rw [hindicator]
                exact (ofReal_wavg_eq_filteredDiagCWavg
                  (μ := μ)
                  (f := fun b : FilteredDiagAmbient q m r =>
                    if filteredDiagFullAnswerProjection
                          (q := q) (m := m) (r := r) (ℓ := ℓ)
                          (filteredDiagPermuteQueryFrequency
                            (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b = 0
                    then (1 : ℝ) else 0)).symm
              rw [hcw]

end

end UniqueGames.ConstantRegime
