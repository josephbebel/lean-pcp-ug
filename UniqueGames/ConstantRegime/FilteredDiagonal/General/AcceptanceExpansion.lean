import UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceObjects
import UniqueGames.ConstantRegime.FilteredDiagonal.General.Averages
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.AnswerOrthogonality

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceExpansion

First general Fourier-expansion formulas for filtered-diagonal acceptance.

This file rewrites the concrete equality-test acceptance functional into an explicit nested
average of answer characters. It does not yet identify the resulting expression with the
codebook-frequency mass profile, but it puts the verifier into the exact Fourier-analysis shape
needed for the remaining filtered-diagonal expansion theorem.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

theorem ofReal_avg_eq_filteredDiagCavg
    {α : Type*} [Fintype α]
    (f : α → ℝ) :
    Complex.ofReal (avg f)
      =
    filteredDiagCavg (fun x => Complex.ofReal (f x)) := by
  unfold avg Probability.avg filteredDiagCavg
  simp [Complex.ofReal_div]

theorem ofReal_wavg_eq_filteredDiagCWavg
    {α : Type*} [Fintype α]
    (μ : α → NNReal) (f : α → ℝ) :
    Complex.ofReal (wavg (μ := μ) f)
      =
    filteredDiagCWavg μ (fun x => Complex.ofReal (f x)) := by
  unfold wavg filteredDiagCWavg
  simp

theorem filteredDiagCavg_answerChar_mul_conj_eq_indicator
    {q ℓ : ℕ} [NeZero q]
    (a b : FilteredDiagAnswer q ℓ) :
    filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
      filteredDiagAnswerChar (q := q) α a
        * Complex.conj (filteredDiagAnswerChar (q := q) α b))
      =
    if a = b then (1 : ℂ) else 0 := by
  change filteredDiagAvgC (fun α : FilteredDiagAnswer q ℓ =>
      filteredDiagAnswerChar (q := q) α a
        * Complex.conj (filteredDiagAnswerChar (q := q) α b))
      =
    if a = b then (1 : ℂ) else 0
  exact avg_filteredDiagAnswerChar_mul_conj_eq_indicator (q := q) (ℓ := ℓ) a b

theorem filteredDiagEdgeAccepts_indicator_eq_filteredDiagCavg
    {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m))
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) (b : FilteredDiagAmbient q m r) :
    Complex.ofReal (if filteredDiagEdgeAccepts Fu Fv σ X a b then (1 : ℝ) else 0)
      =
    filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
      filteredDiagAnswerChar (q := q) α (Fu X)
        * Complex.conj
            (filteredDiagAnswerChar (q := q) α
              (Fv (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)))) := by
  rw [filteredDiagCavg_answerChar_mul_conj_eq_indicator
    (q := q) (ℓ := ℓ) (Fu X)
    (Fv (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))]
  by_cases h :
      Fu X =
        Fv (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)
  · simp [filteredDiagEdgeAccepts, h]
  · simp [filteredDiagEdgeAccepts, h]

theorem ofReal_filteredDiagEdgeAcceptance_eq_filteredDiagCavg
    {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) :
    Complex.ofReal (filteredDiagEdgeAcceptance (q := q) (m := m) (r := r) (ℓ := ℓ) μ Fu Fv σ)
      =
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
      filteredDiagCavg (fun a : FilteredDiagAnswer q ℓ =>
        filteredDiagCWavg μ (fun b : FilteredDiagAmbient q m r =>
          filteredDiagCavg (fun α : FilteredDiagAnswer q ℓ =>
            filteredDiagAnswerChar (q := q) α (Fu X)
              * Complex.conj
                  (filteredDiagAnswerChar (q := q) α
                    (Fv (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))))))) := by
  unfold filteredDiagEdgeAcceptance
  rw [ofReal_avg_eq_filteredDiagCavg]
  refine congrArg (filteredDiagCavg) ?_
  funext X
  rw [ofReal_avg_eq_filteredDiagCavg]
  refine congrArg (filteredDiagCavg) ?_
  funext a
  rw [ofReal_wavg_eq_filteredDiagCWavg]
  refine congrArg (filteredDiagCWavg μ) ?_
  funext b
  exact filteredDiagEdgeAccepts_indicator_eq_filteredDiagCavg
    (q := q) (m := m) (r := r) (ℓ := ℓ) Fu Fv σ X a b

end

end UniqueGames.ConstantRegime
