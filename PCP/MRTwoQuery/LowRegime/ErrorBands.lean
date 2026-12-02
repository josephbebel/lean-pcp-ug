import PCP.MRTwoQuery.LowRegime.Interface
import PCP.MRTwoQuery.Theorem10.EnvelopeWidening

/-!
# Splitting the Theorem-5 low regime into error bands

The low regime `ε ≤ 1/(log n)^β` of Theorem 5 of Moshkovitz–Raz ("Two Query PCP with
Sub-Constant Error") is not uniform: different ranges of the error need different
constructions. One of them (band P, `ε ≤ n ^ (-c)`) is handled directly, while the rest is open
(see `PCP/MRTwoQuery/ERRATA.md` E216). To state this split, this file defines
`Theorem5LowRegimeBandVerifierFamily ε Band`: the data of `Theorem5LowRegimeProjectionPCPFamily`,
but supplying a verifier only for the `n` in a caller-chosen band `Band`, instead of for all `n`
past the polylog floor.

`theorem5lr_projectionPCPFamily_of_bands` combines families on a band and on its complement into
a full `Theorem5LowRegimeProjectionPCPFamily`. The verifier is chosen by a single `dite` on
`Band n` for the whole verifier record rather than field by field, since per-field `dite`s leave
`Eq.mpr` casts between the fields. The size and alphabet bounds are combined with the lemmas of
`PCP.MRTwoQuery.Theorem10.EnvelopeWidening`.

Band P is constructed in `PCP.MRTwoQuery.LowRegime.BandPFamily`; the remaining band is
`theorem5_bandHM_main`.
-/

namespace PCP.MRTwoQuery
section

open DHK

noncomputable section

/--
**A Theorem-5 low-regime verifier family restricted to an error band.** The same data as
`Theorem5LowRegimeProjectionPCPFamily` except that `verifierOf` is only required to produce a
verifier when `Band n` holds, rather than when `ε n` clears the polylog floor.
-/
structure Theorem5LowRegimeBandVerifierFamily (ε : ℕ → ℝ) (Band : ℕ → Prop) where
  N : ℕ
  overhead : ℕ → ℝ
  overhead_nonneg : ∀ n : ℕ, 0 ≤ overhead n
  overhead_sublog :
    ∀ c' : ℝ, 0 < c' → ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n → overhead n ≤ c' * PCP.logInputSize n
  size_C : ℝ
  size_p : ℝ
  size_C_pos : 0 < size_C
  size_p_nonneg : 0 ≤ size_p
  leftAlphabet_C : ℝ
  leftAlphabet_p : ℝ
  leftAlphabet_C_pos : 0 < leftAlphabet_C
  leftAlphabet_p_nonneg : 0 ≤ leftAlphabet_p
  rightAlphabet_C : ℝ
  rightAlphabet_C_pos : 0 < rightAlphabet_C
  verifierOf : ∀ n : ℕ, N ≤ n → 2 ≤ n → Band n → Theorem5LowRegimeVerifier n (ε n)
  size_bound :
    ∀ (n : ℕ) (hN : N ≤ n) (h2 : 2 ≤ n) (hb : Band n),
      let V := verifierOf n hN h2 hb
      ((@Fintype.card V.A V.fintypeA + @Fintype.card V.B V.fintypeB : ℕ) : ℝ) ≤
        size_C * (n : ℝ) * Real.rpow 2 (overhead n) *
          Real.rpow (PCP.inverseErrorScale (ε n)) size_p
  leftAlphabet_bound :
    ∀ (n : ℕ) (hN : N ≤ n) (h2 : 2 ≤ n) (hb : Band n),
      let V := verifierOf n hN h2 hb
      PCP.logNatSize (@Fintype.card V.SigmaA V.fintypeSigmaA) ≤
        leftAlphabet_C * Real.rpow (PCP.inverseErrorScale (ε n)) leftAlphabet_p
  rightAlphabet_bound :
    ∀ (n : ℕ) (hN : N ≤ n) (h2 : 2 ≤ n) (hb : Band n),
      let V := verifierOf n hN h2 hb
      PCP.logNatSize (@Fintype.card V.SigmaB V.fintypeSigmaB) ≤
        rightAlphabet_C * errorLogScale (ε n)


/--
**A band family on an empty band.** If no `n` lies in `Band`, a band family exists: the verifier
and the three bounds are never required. This gives Theorem 5 in the low regime for error
schedules that avoid the middle band (`theorem5_main_offMiddleBand`).
-/
theorem theorem5lr_bandVerifierFamily_of_empty (ε : ℕ → ℝ) (Band : ℕ → Prop)
    (hempty : ∀ n : ℕ, ¬ Band n) :
    Nonempty (Theorem5LowRegimeBandVerifierFamily ε Band) :=
  ⟨{ N := 0
     overhead := fun _ => 0
     overhead_nonneg := fun _ => le_rfl
     overhead_sublog := fun c' hc' =>
       ⟨0, fun n _ => mul_nonneg hc'.le (by
         show (0 : ℝ) ≤ Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2
         have h2 : (2 : ℕ) ≤ Nat.max n 2 := le_max_right _ _
         have h1 : (1 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by
           exact_mod_cast (by omega : (1 : ℕ) ≤ Nat.max n 2)
         exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num)))⟩
     size_C := 1
     size_p := 0
     size_C_pos := one_pos
     size_p_nonneg := le_rfl
     leftAlphabet_C := 1
     leftAlphabet_p := 0
     leftAlphabet_C_pos := one_pos
     leftAlphabet_p_nonneg := le_rfl
     rightAlphabet_C := 1
     rightAlphabet_C_pos := one_pos
     verifierOf := fun n _ _ hb => absurd hb (hempty n)
     size_bound := fun n _ _ hb => absurd hb (hempty n)
     leftAlphabet_bound := fun n _ _ hb => absurd hb (hempty n)
     rightAlphabet_bound := fun n _ _ hb => absurd hb (hempty n) }⟩

/--
**Gluing a band and its complement.** Given verifier families on `Band` and on its complement,
choosing pointwise by `Band n` gives a full `Theorem5LowRegimeProjectionPCPFamily` with common
bounds: the overheads add (each side's own is dominated, and the sum is still `o(log n)` by
`theorem10fa_sublog_add`), and the constants and polynomial exponents are the maxima.

The complement side may additionally assume the polylog floor `ε n ≤ 1/(log n) ^ β`, since that is
a hypothesis of `Theorem5LowRegimeProjectionPCPFamily.verifierOf`; so the complement family need
not cover the high-error regime.
-/
theorem theorem5lr_projectionPCPFamily_of_bands
    (β : ℝ) (ε : ℕ → ℝ) (hε_pos : ∀ n : ℕ, 0 < ε n) (hε_lt_one : ∀ n : ℕ, ε n < 1)
    (Band : ℕ → Prop)
    (FP : Theorem5LowRegimeBandVerifierFamily ε Band)
    (FQ : Theorem5LowRegimeBandVerifierFamily ε
      (fun n => ¬ Band n ∧ ε n ≤ 1 / Real.log n ^ β)) :
    Nonempty (Theorem5LowRegimeProjectionPCPFamily β ε) := by
  classical
  -- The merged constants.
  set overhead : ℕ → ℝ := fun n => FP.overhead n + FQ.overhead n with hoverhead
  set size_C : ℝ := max FP.size_C FQ.size_C with hsize_C
  set size_p : ℝ := max FP.size_p FQ.size_p with hsize_p
  set leftAlphabet_C : ℝ := max FP.leftAlphabet_C FQ.leftAlphabet_C with hleftC
  set leftAlphabet_p : ℝ := max FP.leftAlphabet_p FQ.leftAlphabet_p with hleftP
  set rightAlphabet_C : ℝ := max FP.rightAlphabet_C FQ.rightAlphabet_C with hrightC
  have hoverheadP_le : ∀ n, FP.overhead n ≤ overhead n := fun n => by
    have := FQ.overhead_nonneg n; simp only [hoverhead]; linarith
  have hoverheadQ_le : ∀ n, FQ.overhead n ≤ overhead n := fun n => by
    have := FP.overhead_nonneg n; simp only [hoverhead]; linarith
  refine ⟨{
    N := max FP.N FQ.N
    overhead := overhead
    overhead_nonneg := fun n => by
      have h1 := FP.overhead_nonneg n
      have h2 := FQ.overhead_nonneg n
      simp only [hoverhead]; linarith
    overhead_sublog := theorem10fa_sublog_add FP.overhead_sublog FQ.overhead_sublog
    size_C := size_C
    size_p := size_p
    size_C_pos := lt_of_lt_of_le FP.size_C_pos (le_max_left _ _)
    size_p_nonneg := le_trans FP.size_p_nonneg (le_max_left _ _)
    leftAlphabet_C := leftAlphabet_C
    leftAlphabet_p := leftAlphabet_p
    leftAlphabet_C_pos := lt_of_lt_of_le FP.leftAlphabet_C_pos (le_max_left _ _)
    leftAlphabet_p_nonneg := le_trans FP.leftAlphabet_p_nonneg (le_max_left _ _)
    rightAlphabet_C := rightAlphabet_C
    rightAlphabet_C_pos := lt_of_lt_of_le FP.rightAlphabet_C_pos (le_max_left _ _)
    verifierOf := fun n hN h2 hfloor =>
      if hb : Band n then
        FP.verifierOf n (le_trans (le_max_left _ _) hN) h2 hb
      else
        FQ.verifierOf n (le_trans (le_max_right _ _) hN) h2 ⟨hb, hfloor⟩
    size_bound := ?_
    leftAlphabet_bound := ?_
    rightAlphabet_bound := ?_ }⟩
  all_goals
    intro n hN h2 hfloor
  · -- size
    have hx1 : (1 : ℝ) ≤ PCP.inverseErrorScale (ε n) :=
      theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n)
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hb : Band n
    · rw [dite_eq_left hb]
      exact theorem10fa_widen_size_poly_exp hnR (hoverheadP_le n) (le_max_left _ _)
        FP.size_C_pos.le hx1 (le_max_left _ _)
        (FP.size_bound n (le_trans (le_max_left _ _) hN) h2 hb)
    · rw [dite_eq_right hb]
      exact theorem10fa_widen_size_poly_exp hnR (hoverheadQ_le n) (le_max_right _ _)
        FQ.size_C_pos.le hx1 (le_max_right _ _)
        (FQ.size_bound n (le_trans (le_max_right _ _) hN) h2 ⟨hb, hfloor⟩)
  · -- left alphabet
    have hx1 : (1 : ℝ) ≤ PCP.inverseErrorScale (ε n) :=
      theorem10fa_inverseErrorScale_ge_one (hε_pos n) (hε_lt_one n)
    by_cases hb : Band n
    · rw [dite_eq_left hb]
      exact theorem10fa_widen_leftAlphabet hx1 (le_max_left _ _) (le_max_left _ _)
        (le_of_lt (lt_of_lt_of_le FP.leftAlphabet_C_pos (le_max_left _ _)))
        (FP.leftAlphabet_bound n (le_trans (le_max_left _ _) hN) h2 hb)
    · rw [dite_eq_right hb]
      exact theorem10fa_widen_leftAlphabet hx1 (le_max_right _ _) (le_max_right _ _)
        (le_of_lt (lt_of_lt_of_le FP.leftAlphabet_C_pos (le_max_left _ _)))
        (FQ.leftAlphabet_bound n (le_trans (le_max_right _ _) hN) h2 ⟨hb, hfloor⟩)
  · -- right alphabet
    have hz : (0 : ℝ) ≤ errorLogScale (ε n) := theorem10fa_errorLogScale_nonneg (hε_pos n)
    by_cases hb : Band n
    · rw [dite_eq_left hb]
      exact theorem10fa_widen_rightAlphabet hz (le_max_left _ _)
        (FP.rightAlphabet_bound n (le_trans (le_max_left _ _) hN) h2 hb)
    · rw [dite_eq_right hb]
      exact theorem10fa_widen_rightAlphabet hz (le_max_right _ _)
        (FQ.rightAlphabet_bound n (le_trans (le_max_right _ _) hN) h2 ⟨hb, hfloor⟩)

end

end
end PCP.MRTwoQuery
