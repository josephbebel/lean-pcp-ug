import Boolean.FiniteGroup.Cayley
import UniqueGames.LongCode.CosetRounding
import UniqueGames.ConstantRegime.FilteredDiagonal.General.HonestAcceptance
import UniqueGames.ConstantRegime.FilteredDiagonal.General.VerifierObject

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceObjects

Concrete verifier-side acceptance objects for the general filtered-diagonal gadget.

This file defines the actual edge-acceptance functional obtained by averaging over queries `X`,
answer shifts `a`, and a tail-increment distribution `μ`. It also proves the exact honest-label
formula in terms of the zero-evaluation probability of the chosen singleton line.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- The ambient answer-set size `Q = q^ℓ`. -/
abbrev filteredDiagAnswerSize (q ℓ : ℕ) : ℕ := q ^ ℓ

/-- The honest singleton-line zero-probability against a tail-increment distribution `μ`. -/
def filteredDiagSingletonZeroProb
    {q m r : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal) (i : Fin m) : ℝ :=
  wavg (μ := μ) (fun b : FilteredDiagAmbient q m r =>
    if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)

/-- The concrete 2-query equality acceptance functional on one unique edge. -/
def filteredDiagEdgeAcceptance
    {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) : ℝ :=
  avg (fun X : FilteredDiagQuerySpace q m r ℓ =>
    avg (fun a : FilteredDiagAnswer q ℓ =>
      wavg (μ := μ) (fun b : FilteredDiagAmbient q m r =>
        if filteredDiagEdgeAccepts Fu Fv σ X a b then (1 : ℝ) else 0)))

theorem filteredDiagEdgeAcceptance_honest_eq
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    filteredDiagEdgeAcceptance (q := q) (m := m) (r := r) (ℓ := ℓ) μ
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
        σ
      =
    wavg (μ := μ) (fun b : FilteredDiagAmbient q m r =>
      if b (filteredDiagDiagTuple (r := r) i) = 0 then
        (1 : ℝ)
      else
        1 / (filteredDiagAnswerSize q ℓ : ℝ)) := by
  unfold filteredDiagEdgeAcceptance
  have houter :
      (fun X : FilteredDiagQuerySpace q m r ℓ =>
        avg (fun a : FilteredDiagAnswer q ℓ =>
          wavg (μ := μ) (fun b : FilteredDiagAmbient q m r =>
            if filteredDiagEdgeAccepts
                (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
                (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
                σ X a b then (1 : ℝ) else 0)))
        =
      (fun _ : FilteredDiagQuerySpace q m r ℓ =>
        wavg (μ := μ) (fun b : FilteredDiagAmbient q m r =>
          if b (filteredDiagDiagTuple (r := r) i) = 0 then
            (1 : ℝ)
          else
            1 / (filteredDiagAnswerSize q ℓ : ℝ))) := by
    funext X
    unfold wavg
    rw [avg_sum]
    refine Finset.sum_congr rfl ?_
    intro b hb
    let A : FilteredDiagAnswer q ℓ → Prop :=
      fun a =>
        filteredDiagEdgeAccepts
          (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
          (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
          σ X a b
    have hscaled :
        avg (fun a : FilteredDiagAnswer q ℓ =>
          (μ b : ℝ) * if A a then (1 : ℝ) else 0)
          =
        (μ b : ℝ) * avg (fun a : FilteredDiagAnswer q ℓ => if A a then (1 : ℝ) else 0) := by
      simpa [avg] using
        (Probability.avg_mul_left (α := FilteredDiagAnswer q ℓ) (c := (μ b : ℝ))
          (f := fun a : FilteredDiagAnswer q ℓ => if A a then (1 : ℝ) else 0))
    have hprob :=
      avg_indicator_filteredDiagEdgeAccepts_honest_eq
        (q := q) (m := m) (r := r) (ℓ := ℓ) σ i X b
    rw [show
        (fun a : FilteredDiagAnswer q ℓ =>
          (μ b : ℝ) *
            (fun b : FilteredDiagAmbient q m r =>
              if filteredDiagEdgeAccepts
                  (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
                  (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
                  σ X a b then (1 : ℝ) else 0) b)
          =
        (fun a : FilteredDiagAnswer q ℓ =>
          (μ b : ℝ) * if A a then (1 : ℝ) else 0) by
      funext a
      simp [A]]
    rw [show
        (μ b : ℝ) *
          (fun b : FilteredDiagAmbient q m r =>
            if b (filteredDiagDiagTuple (r := r) i) = 0 then
              (1 : ℝ)
            else
              1 / (filteredDiagAnswerSize q ℓ : ℝ)) b
          =
        (μ b : ℝ) *
          (if b (filteredDiagDiagTuple (r := r) i) = 0 then
            (1 : ℝ)
          else
            1 / (q ^ ℓ : ℝ)) by
      simp [filteredDiagAnswerSize]]
    rw [hscaled]
    simpa [A, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun t : ℝ => (μ b : ℝ) * t) hprob
  rw [houter]
  simpa [avg] using
    (Probability.avg_const
      (α := FilteredDiagQuerySpace q m r ℓ)
      (c :=
        wavg (μ := μ) (fun b : FilteredDiagAmbient q m r =>
          if b (filteredDiagDiagTuple (r := r) i) = 0 then
            (1 : ℝ)
          else
            1 / (filteredDiagAnswerSize q ℓ : ℝ))))

theorem filteredDiagEdgeAcceptance_honest_basisVector_eq
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    filteredDiagEdgeAcceptance (q := q) (m := m) (r := r) (ℓ := ℓ)
        (fun b => if b = filteredDiagBasisVector (q := q) (m := m) (r := r) i then 1 else 0)
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
        σ
      =
    1 / (filteredDiagAnswerSize q ℓ : ℝ) := by
  rw [filteredDiagEdgeAcceptance_honest_eq
    (q := q) (m := m) (r := r) (ℓ := ℓ)
    (μ := fun b => if b = filteredDiagBasisVector (q := q) (m := m) (r := r) i then 1 else 0)
    σ i]
  unfold wavg
  rw [Finset.sum_eq_single (filteredDiagBasisVector (q := q) (m := m) (r := r) i)]
  · simp [filteredDiagBasisVector_apply_diag, filteredDiagAnswerSize]
  · intro b hb hne
    simp [hne]
  · simp

end

end UniqueGames.ConstantRegime
