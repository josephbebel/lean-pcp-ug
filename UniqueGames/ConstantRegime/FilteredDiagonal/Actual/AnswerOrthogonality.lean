import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Profiles
import Boolean.FiniteGroup.ZModPiOrthogonality

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.AnswerOrthogonality

Orthogonality of the answer-space characters used by the filtered-diagonal verifier.

This is the first direct step toward the remaining Parseval / acceptance-expansion gap: averaging
over all answer frequencies collapses to an equality test on answers.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

lemma filteredDiagAvgC_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℂ) :
    filteredDiagAvgC (fun a : α => filteredDiagAvgC (fun b : β => f a b))
      =
    filteredDiagAvgC (fun b : β => filteredDiagAvgC (fun a : α => f a b)) := by
  unfold filteredDiagAvgC
  simp only [div_eq_mul_inv]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b hb
  refine Finset.sum_congr rfl ?_
  intro a ha
  ring

lemma stdLinearAddCharPi_apply_comm'
    {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (r x : ι → ZMod q) :
    stdLinearAddCharPi (q := q) (ι := ι) r x
      =
    stdLinearAddCharPi (q := q) (ι := ι) x r := by
  simp [stdLinearAddCharPi, mul_comm]

lemma filteredDiagAnswerChar_comm
    {q ℓ : ℕ} [NeZero q]
    (α a : FilteredDiagAnswer q ℓ) :
    filteredDiagAnswerChar (q := q) α a
      =
    filteredDiagAnswerChar (q := q) a α := by
  unfold filteredDiagAnswerChar
  exact stdLinearAddCharPi_apply_comm' (q := q) (ι := Fin ℓ) α a

lemma filteredDiagAnswerChar_sub_answer_eq_mul_conj
    {q ℓ : ℕ} [NeZero q]
    (α a b : FilteredDiagAnswer q ℓ) :
    filteredDiagAnswerChar (q := q) α (a - b)
      =
    filteredDiagAnswerChar (q := q) α a
      * Complex.conj (filteredDiagAnswerChar (q := q) α b) := by
  calc
    filteredDiagAnswerChar (q := q) α (a - b)
        =
      filteredDiagAnswerChar (q := q) (a - b) α :=
        filteredDiagAnswerChar_comm α (a - b)
    _ =
      filteredDiagAnswerChar (q := q) a α
        * Complex.conj (filteredDiagAnswerChar (q := q) b α) := by
        rw [filteredDiagAnswerChar_mul_conj_eq_subChar]
    _ =
      filteredDiagAnswerChar (q := q) α a
        * Complex.conj (filteredDiagAnswerChar (q := q) α b) := by
        rw [filteredDiagAnswerChar_comm a α, filteredDiagAnswerChar_comm b α]

theorem avg_filteredDiagAnswerChar_eq_indicator_zero
    {q ℓ : ℕ} [NeZero q]
    (a : FilteredDiagAnswer q ℓ) :
    filteredDiagAvgC (fun α : FilteredDiagAnswer q ℓ =>
      filteredDiagAnswerChar (q := q) α a)
      =
    if a = 0 then (1 : ℂ) else 0 := by
  unfold filteredDiagAvgC filteredDiagAnswerChar
  rw [show
      (∑ x : FilteredDiagAnswer q ℓ, (stdLinearAddCharPi (q := q) (ι := Fin ℓ) x) a)
        =
      ∑ x : FilteredDiagAnswer q ℓ, (stdLinearAddCharPi (q := q) (ι := Fin ℓ) a) x by
        refine Finset.sum_congr rfl ?_
        intro α hα
        exact stdLinearAddCharPi_apply_comm' (q := q) (ι := Fin ℓ) α a]
  rw [sum_stdLinearAddCharPi_eq_ite (q := q) (ι := Fin ℓ) a]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha]

theorem avg_filteredDiagAnswerChar_mul_conj_eq_indicator
    {q ℓ : ℕ} [NeZero q]
    (a b : FilteredDiagAnswer q ℓ) :
    filteredDiagAvgC (fun α : FilteredDiagAnswer q ℓ =>
      filteredDiagAnswerChar (q := q) α a
        * Complex.conj (filteredDiagAnswerChar (q := q) α b))
      =
    if a = b then (1 : ℂ) else 0 := by
  rw [show (fun α : FilteredDiagAnswer q ℓ =>
      filteredDiagAnswerChar (q := q) α a
        * Complex.conj (filteredDiagAnswerChar (q := q) α b))
      =
      fun α : FilteredDiagAnswer q ℓ =>
        filteredDiagAnswerChar (q := q) α (a - b) by
        funext α
        rw [filteredDiagAnswerChar_sub_answer_eq_mul_conj]]
  rw [avg_filteredDiagAnswerChar_eq_indicator_zero (q := q) (ℓ := ℓ) (a - b)]
  by_cases hab : a = b
  · simp [hab]
  · have hsub : a - b ≠ 0 := by
      intro hzero
      exact hab (sub_eq_zero.mp hzero)
    simp [hsub, hab]

theorem avg_indicator_eq_avg_answerChar_mul_conj
    {q ℓ : ℕ} [NeZero q]
    {X : Type*} [Fintype X]
    (f g : X → FilteredDiagAnswer q ℓ) :
    filteredDiagAvgC (fun x : X => if f x = g x then (1 : ℂ) else 0)
      =
    filteredDiagAvgC (fun α : FilteredDiagAnswer q ℓ =>
      filteredDiagAvgC (fun x : X =>
        filteredDiagAnswerChar (q := q) α (f x)
          * Complex.conj (filteredDiagAnswerChar (q := q) α (g x)))) := by
  calc
    filteredDiagAvgC (fun x : X => if f x = g x then (1 : ℂ) else 0)
        =
      filteredDiagAvgC (fun x : X =>
        filteredDiagAvgC (fun α : FilteredDiagAnswer q ℓ =>
          filteredDiagAnswerChar (q := q) α (f x)
            * Complex.conj (filteredDiagAnswerChar (q := q) α (g x)))) := by
        refine congrArg filteredDiagAvgC ?_
        funext x
        rw [avg_filteredDiagAnswerChar_mul_conj_eq_indicator (q := q) (ℓ := ℓ) (f x) (g x)]
    _ =
      filteredDiagAvgC (fun α : FilteredDiagAnswer q ℓ =>
        filteredDiagAvgC (fun x : X =>
          filteredDiagAnswerChar (q := q) α (f x)
            * Complex.conj (filteredDiagAnswerChar (q := q) α (g x)))) :=
        filteredDiagAvgC_comm
          (f := fun x α =>
            filteredDiagAnswerChar (q := q) α (f x)
              * Complex.conj (filteredDiagAnswerChar (q := q) α (g x)))

end

end UniqueGames.ConstantRegime
