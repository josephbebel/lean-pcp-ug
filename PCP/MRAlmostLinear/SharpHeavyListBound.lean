import Codes.ReedMuller.PlotkinListBound
import Codes.ReedMuller.HeavyListExistence

/-!
# Sharp (Johnson-form) heavy-list bound at a shifted threshold

Lemma 3.5 of Moshkovitz–Raz, *Sub-constant error probabilistically checkable proof of
almost-linear size*, uses Proposition 2.3 in the form "list size at agreement threshold `δ`
is at most `2 / δ`".  `Codes.ReedMuller.LowDegreeHeavyList.card_le_two_div_tau` states exactly
this rounded conclusion, which loses a constant factor: the underlying
second-moment/Plotkin count gives the sharper Johnson-form inequality

  `card * (τ ^ 2 - e) ≤ τ - e`,     `e := d / |K|`,

i.e. `card ≤ (τ - e) / (τ ^ 2 - e) ≤ (4 / 3) / τ` under `e ≤ τ ^ 2 / 4`.

The factor `3/2` of slack allows the heavy list to be built at the shifted threshold
`τ = δ - 1/|K|` while still having size at most `2 / δ` for the original `δ`
(`lowDegreeHeavyList_shifted_card_le_two_div`).  In
`theorem2_decoding_largeAnswerTester_soundness_of_lt_one_paperTight` this shift absorbs the
`1/|F|` cost of the Appendix B (Figure 8) derandomization of the oracle representation, so that
the soundness error is exactly the paper's `δ + 3ε + (d+1)/|F|`.

The proofs are elementary finite counting; the inputs are the
second-moment inequality `Codes.HadLintest.sum_eventProb_sq_le_single_add_pair_sum` and the
Reed–Muller distance bound `Codes.ReedMuller.distance_eventProb_le`.
-/

namespace PCP.MRAlmostLinear
section

open DHK

open scoped BigOperators
open Probability Codes Codes.ReedMuller

noncomputable section

/--
Sharp Plotkin/Johnson second-moment inequality for a finite heavy event list.

If every listed event has probability at least `τ`, every pair of distinct
listed events intersects with probability at most `e`, and the list is not
tiny (`1/2 ≤ card * τ`, which is the only place the trivial small-list regime
is excluded), then

  `card * (τ ^ 2 - e) ≤ τ - e`.

This is strictly sharper than the `card * (τ ^ 2 - e) ≤ 1` form obtained by
the cruder estimate `∑ᵢ Pr[Eᵢ] ≤ card`, and it is the sharpness that gives the
`4 / (3 τ)` (rather than `2 / τ`) list bound under `e ≤ τ ^ 2 / 4`.
-/
theorem heavy_event_list_card_mul_le_of_pairwise
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
    (s : Finset ι) (P : ι → Ω → Prop) {τ e : ℝ}
    (hhalf : (1 : ℝ) / 2 ≤ (s.card : ℝ) * τ)
    (hheavy : ∀ i : ι, i ∈ s → τ ≤ eventProb (P i))
    (hpair : ∀ i j : ι, i ∈ s → j ∈ s → i ≠ j →
      eventProb (fun ω : Ω => P i ω ∧ P j ω) ≤ e) :
    (s.card : ℝ) * (τ ^ (2 : ℕ) - e) ≤ τ - e := by
  classical
  set M : ℝ := (s.card : ℝ) with hM_def
  set S : ℝ := ∑ i ∈ s, eventProb (P i) with hS_def
  set Pair : ℝ :=
    ∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω) with hPair_def
  have hM_nonneg : 0 ≤ M := by
    simp [hM_def]
  have hM_pos : 0 < M := by
    rcases lt_or_ge 0 M with h | h
    · exact h
    · exfalso
      have hM0 : M = 0 := le_antisymm h hM_nonneg
      rw [hM0] at hhalf
      simp at hhalf
      linarith
  -- Mass lower bound: `M * τ ≤ ∑ᵢ Pr[Eᵢ]`.
  have hmass : M * τ ≤ S := by
    rw [hM_def, hS_def]
    calc
      (s.card : ℝ) * τ = ∑ _i ∈ s, τ := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, eventProb (P i) := Finset.sum_le_sum hheavy
  -- Second moment: `S ^ 2 ≤ S + Pair`.
  have hsecond : S ^ (2 : ℕ) ≤ S + Pair := by
    rw [hS_def, hPair_def]
    exact HadLintest.sum_eventProb_sq_le_single_add_pair_sum (s := s) (P := P)
  -- Pair upper bound: `Pair ≤ M * (M - 1) * e`.
  have hoff : ((s.offDiag.card : ℕ) : ℝ) = M * (M - 1) := by
    rw [hM_def, Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self s.card),
      Nat.cast_mul]
    ring
  have hpair_le : Pair ≤ M * (M - 1) * e := by
    rw [hPair_def, ← hoff]
    calc
      (∑ p ∈ s.offDiag, eventProb (fun ω : Ω => P p.1 ω ∧ P p.2 ω))
          ≤ ∑ _p ∈ s.offDiag, e := by
            refine Finset.sum_le_sum ?_
            intro p hp
            have hp' := Finset.mem_offDiag.1 hp
            exact hpair p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
      _ = ((s.offDiag.card : ℕ) : ℝ) * e := by simp [nsmul_eq_mul]
  -- Monotonicity of `x ↦ x ^ 2 - x` above `1 / 2` transfers the mass bound.
  have hdiff_nonneg : 0 ≤ S - M * τ := by linarith
  have hsum_ge_one : 0 ≤ S + M * τ - 1 := by linarith
  have hkey : (M * τ) ^ (2 : ℕ) - M * τ ≤ S ^ (2 : ℕ) - S := by
    nlinarith [mul_nonneg hdiff_nonneg hsum_ge_one]
  have hstep : M * (M * (τ ^ (2 : ℕ) - e)) ≤ M * (τ - e) := by
    nlinarith [hkey, hsecond, hpair_le]
  exact le_of_mul_le_mul_left hstep hM_pos

/--
Reed–Muller case of `heavy_event_list_card_mul_le_of_pairwise`:
distinct polynomials of degree at most `d` agree with probability at most `d / |K|`
(`Codes.ReedMuller.distance_eventProb_le`), so a heavy candidate set at threshold `τ`
satisfies the sharp Johnson inequality with `e = d / |K|`.
-/
theorem heavy_lowDegree_candidate_finset_card_mul_le
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (B : (Fin n → K) → K) (s : Finset (MvPolynomial (Fin n) K))
    {τ : ℝ}
    (hhalf : (1 : ℝ) / 2 ≤ (s.card : ℝ) * τ)
    (hdeg : ∀ P : MvPolynomial (Fin n) K, P ∈ s → P.totalDegree ≤ d)
    (hheavy : ∀ P : MvPolynomial (Fin n) K, P ∈ s →
      τ ≤ eventProb (fun x : Fin n → K => B x = MvPolynomial.eval x P)) :
    (s.card : ℝ) *
        (τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ)) ≤
      τ - (d : ℝ) / (Fintype.card K : ℝ) := by
  classical
  refine heavy_event_list_card_mul_le_of_pairwise
    (Ω := Fin n → K) (ι := MvPolynomial (Fin n) K)
    (s := s) (P := fun P x => B x = MvPolynomial.eval x P)
    hhalf ?_ ?_
  · intro P hP
    exact hheavy P hP
  · intro P Q hP hQ hne
    have hsubset :
        ∀ x : Fin n → K,
          B x = MvPolynomial.eval x P ∧ B x = MvPolynomial.eval x Q →
            MvPolynomial.eval x P = MvPolynomial.eval x Q := by
      intro x hx
      exact hx.1.symm.trans hx.2
    exact (eventProb_mono hsubset).trans
      (distance_eventProb_le (P := P) (Q := Q) hne (hdeg P hP) (hdeg Q hQ))

/-- Sharp Johnson inequality for a complete Reed-Muller heavy list. -/
theorem lowDegreeHeavyList_card_mul_le
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} {B : (Fin n → K) → K} {τ : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hhalf : (1 : ℝ) / 2 ≤ (H.candidates.card : ℝ) * τ) :
    (H.candidates.card : ℝ) *
        (τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ)) ≤
      τ - (d : ℝ) / (Fintype.card K : ℝ) :=
  heavy_lowDegree_candidate_finset_card_mul_le
    (K := K) (n := n) (d := d) (B := B) (s := H.candidates)
    hhalf H.degree_mem H.heavy_mem

/--
The arithmetic behind the threshold shift.

With `u = 1/|K|`, `e = d/|K|`, `τ = δ - u`, the Plotkin hypothesis
`e ≤ δ ^ 2 / 4` (i.e. `δ ≥ 2 √(d/|K|)`), `u ≤ e` (from `1 ≤ d`) and
`0 < δ < 1` give `δ * (τ - e) ≤ 2 * (τ ^ 2 - e)`; that is, the sharp Johnson bound at the
shifted threshold is at most `2 / δ`.

Proof: expanding, the claim is
`0 ≤ δ ^ 2 - 3 δ u + 2 u ^ 2 - e (2 - δ)`; bounding `u ≤ δ ^ 2 / 4` and
`e ≤ δ ^ 2 / 4` gives the lower bound `(δ ^ 2 / 2) (1 - δ) + 2 u ^ 2 > 0`.
-/
theorem shiftedThreshold_budget_arith
    {δ u e : ℝ} (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hu_le_e : u ≤ e) (he_le : e ≤ δ ^ (2 : ℕ) / 4) :
    δ * ((δ - u) - e) ≤ 2 * ((δ - u) ^ (2 : ℕ) - e) := by
  have hu_le : u ≤ δ ^ (2 : ℕ) / 4 := le_trans hu_le_e he_le
  nlinarith [mul_nonneg hδ_pos.le (sub_nonneg.mpr hu_le),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - δ) (sub_nonneg.mpr he_le),
    mul_nonneg (mul_nonneg hδ_pos.le hδ_pos.le)
      (by linarith : (0 : ℝ) ≤ 1 - δ),
    sq_nonneg u]

/-- Positivity of the shifted threshold `τ = δ - 1/|K|`. -/
theorem shiftedThreshold_pos
    {δ u : ℝ} (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hu_le : u ≤ δ ^ (2 : ℕ) / 4) :
    0 < δ - u := by
  nlinarith [mul_pos hδ_pos (by linarith : (0 : ℝ) < 1 - δ), hu_le, hδ_pos]

/-- The shifted threshold still dominates the Reed-Muller distance term. -/
theorem shiftedThreshold_sq_sub_pos
    {δ u e : ℝ} (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (he_pos : 0 < e) (hu_le_e : u ≤ e)
    (he_le : e ≤ δ ^ (2 : ℕ) / 4) :
    0 < (δ - u) ^ (2 : ℕ) - e := by
  have hu_le : u ≤ δ ^ (2 : ℕ) / 4 := le_trans hu_le_e he_le
  have hτ_ge : (3 : ℝ) / 4 * δ ≤ δ - u := by
    nlinarith [mul_pos hδ_pos (by linarith : (0 : ℝ) < 1 - δ), hu_le, hδ_pos]
  have hτ_nonneg : (0 : ℝ) ≤ (3 : ℝ) / 4 * δ := by linarith
  have hsq : ((3 : ℝ) / 4 * δ) ^ (2 : ℕ) ≤ (δ - u) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hτ_nonneg hτ_ge 2
  nlinarith [hsq, he_le, he_pos]

/--
**Threshold-shift list-size bound.**

A complete Reed–Muller heavy list built at the shifted threshold
`τ = δ - 1/|K|` has at most `2 / δ` elements, provided `1 ≤ d`, `0 < δ < 1` and the Plotkin
hypothesis `d / |K| ≤ δ ^ 2 / 4` (i.e. `δ ≥ 2 √(d/|K|)`).

So the threshold can be lowered by `1/|K|` without increasing the list-size bound `2 / δ`.
-/
theorem lowDegreeHeavyList_shifted_card_le_two_div
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} {B : (Fin n → K) → K} {δ τ : ℝ}
    (hd : 1 ≤ d) (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1)
    (hplotkin : (d : ℝ) / (Fintype.card K : ℝ) ≤ δ ^ (2 : ℕ) / 4)
    (hτ_def : τ = δ - 1 / (Fintype.card K : ℝ))
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ) :
    (H.candidates.card : ℝ) ≤ 2 / δ := by
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hu_pos : (0 : ℝ) < 1 / (Fintype.card K : ℝ) := by positivity
  have hu_le_e :
      (1 : ℝ) / (Fintype.card K : ℝ) ≤ (d : ℝ) / (Fintype.card K : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    gcongr
  have he_pos : (0 : ℝ) < (d : ℝ) / (Fintype.card K : ℝ) :=
    lt_of_lt_of_le hu_pos hu_le_e
  have hu_le : (1 : ℝ) / (Fintype.card K : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
    le_trans hu_le_e hplotkin
  have hτ_pos : 0 < τ := by
    rw [hτ_def]; exact shiftedThreshold_pos hδ_pos hδ_lt_one hu_le
  have hτe_pos : 0 < τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ) := by
    rw [hτ_def]
    exact shiftedThreshold_sq_sub_pos hδ_pos hδ_lt_one he_pos hu_le_e hplotkin
  have harith :
      δ * (τ - (d : ℝ) / (Fintype.card K : ℝ)) ≤
        2 * (τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ)) := by
    rw [hτ_def]
    exact shiftedThreshold_budget_arith hδ_pos hδ_lt_one hu_le_e hplotkin
  have h4 : δ ≤ 4 * τ := by
    rw [hτ_def]
    nlinarith [mul_pos hδ_pos (by linarith : (0 : ℝ) < 1 - δ), hu_le, hδ_pos]
  have hcard_nonneg : (0 : ℝ) ≤ (H.candidates.card : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hδ_pos]
  rcases le_or_gt ((1 : ℝ) / 2) ((H.candidates.card : ℝ) * τ) with hbig | hsmall
  · -- Large list: the sharp Johnson inequality applies.
    have hsharp :
        (H.candidates.card : ℝ) *
            (τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ)) ≤
          τ - (d : ℝ) / (Fintype.card K : ℝ) :=
      lowDegreeHeavyList_card_mul_le (K := K) (n := n) (d := d) (B := B) H hbig
    have hmul :
        δ * ((H.candidates.card : ℝ) *
            (τ ^ (2 : ℕ) - (d : ℝ) / (Fintype.card K : ℝ))) ≤
          δ * (τ - (d : ℝ) / (Fintype.card K : ℝ)) :=
      mul_le_mul_of_nonneg_left hsharp hδ_pos.le
    nlinarith [hmul, harith, hτe_pos]
  · -- Small list: `card * τ < 1/2` already beats the budget, since `δ ≤ 4 τ`.
    nlinarith [mul_le_mul_of_nonneg_left h4 hcard_nonneg, hsmall, hcard_nonneg]

end

end
end PCP.MRAlmostLinear
