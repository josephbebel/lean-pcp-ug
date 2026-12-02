import UniqueGames.ConstantRegime.CompressedQary.Canonical.Table
import UniqueGames.ConstantRegime.CompressedQary.Local.CrossDecoder

/-!
# Output-shifted local cross decoder

This file proves the local decoder theorem for the noise-averaged cross value after maximizing
over one global output shift.  Output shifts only reindex fibers, so low-degree decode scores and
score-decoder lists are unchanged.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem longCodeFiber_outputShift
    {q R : ℕ} [NeZero q]
    (c b : LongCodeValue q) (F : LongCodeFunc q R) :
    longCodeFiber (q := q) (R := R) (longCodeOutputShift c F) b =
      longCodeFiber F (b - c) := by
  funext x
  unfold longCodeFiber longCodeOutputShift
  by_cases h : F x + c = b
  · have h' : F x = b - c := by
      rw [sub_eq_add_neg]
      exact eq_add_neg_of_add_eq h
    simp [h']
  · have h' : F x ≠ b - c := by
      intro hx
      apply h
      rw [hx, sub_eq_add_neg]
      abel
    simp [h, h']

theorem localQuotientTransportTable_outputShift
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (c : LongCodeValue q) (t : LongCodeFunc q R) :
    localQuotientTransportTable (q := q) ιA θ (longCodeOutputShift c t) =
      longCodeOutputShift c (localQuotientTransportTable (q := q) ιA θ t) := by
  rfl

theorem localQuotientDecodeScore_outputShift
    {q R : ℕ} [NeZero q]
    (L : ℕ) (c : LongCodeValue q) (t : LongCodeFunc q R) (i : Fin R) :
    localQuotientDecodeScore (q := q) L (longCodeOutputShift c t) i =
      localQuotientDecodeScore (q := q) L t i := by
  classical
  unfold localQuotientDecodeScore
  apply congrArg Real.sqrt
  calc
    ∑ b : LongCodeValue q,
        longCodeLowDegreeInfluence (q := q) (R := R) L
          (longCodeFiber (longCodeOutputShift c t) b) i
      =
    ∑ b : LongCodeValue q,
        longCodeLowDegreeInfluence (q := q) (R := R) L
          (longCodeFiber t (b - c)) i := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [longCodeFiber_outputShift]
    _ =
    ∑ b : LongCodeValue q,
        longCodeLowDegreeInfluence (q := q) (R := R) L
          (longCodeFiber t b) i := by
        simpa using
          (Equiv.sum_comp (Equiv.subRight c)
            (fun b : LongCodeValue q =>
              longCodeLowDegreeInfluence (q := q) (R := R) L
                (longCodeFiber t b) i))

theorem localQuotientScoreDecode_outputShift
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (L : ℕ) (κ : ℝ)
    (c : LongCodeValue q) (t : LongCodeFunc q R) :
    localQuotientScoreDecode (q := q) ιA L κ (longCodeOutputShift c t) =
      localQuotientScoreDecode (q := q) ιA L κ t := by
  ext a
  simp [localQuotientScoreDecode, localQuotientDecodeScore_outputShift]

/-- Noise-averaged cross acceptance, maximized over one global output shift on the right table. -/
def shiftedLocalQuotientCrossAcceptance
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R) : ℝ :=
  (Finset.univ : Finset (LongCodeValue q)).sup' Finset.univ_nonempty
    (fun c : LongCodeValue q =>
      localQuotientCrossAcceptance (q := q) ιA θ ρ t0 (longCodeOutputShift c t1))

theorem shiftedLocalQuotientCrossAcceptance_nonneg
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    0 ≤ shiftedLocalQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1 := by
  classical
  have hcandidate :
      0 ≤ localQuotientCrossAcceptance (q := q) ιA θ ρ t0
        (longCodeOutputShift (0 : LongCodeValue q) t1) :=
    localQuotientCrossAcceptance_nonneg (q := q) ιA θ ρ t0
      (longCodeOutputShift (0 : LongCodeValue q) t1) hρ
  exact le_trans hcandidate
    (Finset.le_sup' (s := (Finset.univ : Finset (LongCodeValue q)))
      (f := fun c : LongCodeValue q =>
        localQuotientCrossAcceptance (q := q) ιA θ ρ t0 (longCodeOutputShift c t1))
      (Finset.mem_univ (0 : LongCodeValue q)))

theorem shiftedLocalQuotientCrossAcceptance_le_one
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    shiftedLocalQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1 ≤ 1 := by
  classical
  unfold shiftedLocalQuotientCrossAcceptance
  refine (Finset.sup'_le_iff
    (s := (Finset.univ : Finset (LongCodeValue q))) (H := Finset.univ_nonempty)
    (f := fun c : LongCodeValue q =>
      localQuotientCrossAcceptance (q := q) ιA θ ρ t0 (longCodeOutputShift c t1))
    (a := (1 : ℝ))).2 ?_
  intro c _hc
  exact localQuotientCrossAcceptance_le_one (q := q) ιA θ ρ t0
    (longCodeOutputShift c t1) hρ

/--
The shifted noise-averaged cross value is controlled by the same useful local cross decoder as
the unshifted value.
-/
theorem shiftedLocalQuotientCrossAcceptance_pairListDecoder
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (D : UsefulLocalCrossPairDecoder q R A ιA ρ)
    (t0 t1 : LongCodeFunc q R)
    (ht0 : LongCodeFolded t0)
    (ht1 : LongCodeFolded t1) :
    shiftedLocalQuotientCrossAcceptance (q := q) ιA θ ρ t0 t1
      ≤
    D.τ + (1 - D.τ) *
      (if ∃ a : A, a ∈ D.decode t0 ∧ θ a ∈ D.decode t1 then 1 else 0) := by
  classical
  unfold shiftedLocalQuotientCrossAcceptance
  refine (Finset.sup'_le_iff
    (s := (Finset.univ : Finset (LongCodeValue q))) (H := Finset.univ_nonempty)
    (f := fun c : LongCodeValue q =>
      localQuotientCrossAcceptance (q := q) ιA θ ρ t0 (longCodeOutputShift c t1))
    (a := D.τ + (1 - D.τ) *
      (if ∃ a : A, a ∈ D.decode t0 ∧ θ a ∈ D.decode t1 then 1 else 0))).2 ?_
  intro c _hc
  have hdecode_shift :
      D.decode (longCodeOutputShift c t1) = D.decode t1 := by
    rw [D.decode_def]
    exact localQuotientScoreDecode_outputShift (q := q) (R := R) ιA D.L D.κ c t1
  have hfold_shift :
      LongCodeFolded (q := q) (R := R) (longCodeOutputShift c t1) :=
    longCodeOutputShift_folded (q := q) (R := R) c t1 ht1
  have hsound :=
    D.sound θ t0 (longCodeOutputShift c t1) hρ0 hρ1 ht0 hfold_shift
  simpa [hdecode_shift] using hsound

end

end UniqueGames.ConstantRegime
