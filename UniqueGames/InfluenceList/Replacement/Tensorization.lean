import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Tensorization of the one-coordinate replacement errors

The one-coordinate `J`-replacement lemma gives a step error of the form
`C * sqrt (min αᵢ βᵢ) * (αᵢ + βᵢ)` at each coordinate. This file proves the finite summation
and telescoping estimates that turn the absence of a common influential coordinate
(`min αᵢ βᵢ ≤ τ` for every `i`) into a global replacement error of order `sqrt τ`, together with
variants where the variances exceed low-degree influences by a smoothing tail.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The coordinate error `sqrt (min αₖ βₖ) * (αₖ + βₖ)` of the one-coordinate replacement lemma. -/
def commonInfluenceStepError (α β : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (min (α k) (β k)) * (α k + β k)

/--
Telescoping estimate for a sequence with coordinatewise additive errors: if
`E (k + 1) ≤ E k + err k` for all `k < m`, then `E m ≤ E 0 + ∑_{k < m} err k`.

This is the martingale step that sums the one-coordinate replacement bounds over all
coordinates.
-/
theorem telescoping_le_initial_add_sum_range
    (E err : ℕ → ℝ) :
    ∀ m : ℕ,
      (∀ k, k < m → E (k + 1) ≤ E k + err k) →
        E m ≤ E 0 + (Finset.range m).sum (fun k => err k) := by
  intro m
  induction m with
  | zero =>
      intro _hstep
      simp
  | succ m ih =>
      intro hstep
      have hprev :
          E m ≤ E 0 + (Finset.range m).sum (fun k => err k) :=
        ih fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self m))
      have hlast : E (m + 1) ≤ E m + err m :=
        hstep m (Nat.lt_succ_self m)
      calc
        E (m + 1) ≤ E m + err m := hlast
        _ ≤ (E 0 + (Finset.range m).sum (fun k => err k)) + err m := by
              linarith
        _ = E 0 + (Finset.range (m + 1)).sum (fun k => err k) := by
              rw [Finset.sum_range_succ]
              ring

/--
No-common influence turns the coordinate replacement errors into a
`sqrt τ`-small total.

The hypotheses are intentionally stated for arbitrary finite prefixes of
nonnegative variance sequences, so this lemma can be reused both for martingale
increments and for low-degree Fourier influence blocks.
-/
theorem sum_commonInfluenceStepError_le_two_mul_budget_mul_sqrt
    (m : ℕ) (α β : ℕ → ℝ) {τ B : ℝ}
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hmin : ∀ k, k < m → min (α k) (β k) ≤ τ)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ B)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ B) :
    ((Finset.range m).sum (fun k => commonInfluenceStepError α β k))
      ≤ 2 * B * Real.sqrt τ := by
  have hpoint :
      ∀ k ∈ Finset.range m,
        commonInfluenceStepError α β k ≤ Real.sqrt τ * (α k + β k) := by
    intro k hk
    have hklt : k < m := by simpa using hk
    have hsqrt :
        Real.sqrt (min (α k) (β k)) ≤ Real.sqrt τ :=
      Real.sqrt_le_sqrt (hmin k hklt)
    have hadd_nonneg : 0 ≤ α k + β k :=
      add_nonneg (hα_nonneg k hklt) (hβ_nonneg k hklt)
    exact mul_le_mul_of_nonneg_right hsqrt hadd_nonneg
  have hsum_point :
      ((Finset.range m).sum (fun k => commonInfluenceStepError α β k))
        ≤
      (Finset.range m).sum (fun k => Real.sqrt τ * (α k + β k)) :=
    Finset.sum_le_sum hpoint
  have hsum_add :
      ((Finset.range m).sum (fun k => α k + β k)) ≤ 2 * B := by
    rw [Finset.sum_add_distrib]
    linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  calc
    ((Finset.range m).sum (fun k => commonInfluenceStepError α β k))
        ≤ (Finset.range m).sum (fun k => Real.sqrt τ * (α k + β k)) := hsum_point
    _ = Real.sqrt τ * ((Finset.range m).sum (fun k => α k + β k)) := by
          rw [Finset.mul_sum]
    _ ≤ Real.sqrt τ * (2 * B) :=
          mul_le_mul_of_nonneg_left hsum_add hsqrt_nonneg
    _ = 2 * B * Real.sqrt τ := by ring

/--
Tensorized replacement bound obtained by combining the martingale telescoping
with the no-common-influence summation estimate.
-/
theorem tensorizedReplacement_le_initial_add_commonInfluenceBudget
    (E : ℕ → ℝ) (m : ℕ) (α β : ℕ → ℝ) {C τ B : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hmin : ∀ k, k < m → min (α k) (β k) ≤ τ)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ B)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ B)
    (hstep :
      ∀ k, k < m →
        E (k + 1) ≤
          E k + C * commonInfluenceStepError α β k) :
    E m ≤ E 0 + C * (2 * B * Real.sqrt τ) := by
  have htel :
      E m ≤
        E 0 + (Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k) :=
    telescoping_le_initial_add_sum_range E
      (fun k => C * commonInfluenceStepError α β k) m hstep
  have hsum :=
    sum_commonInfluenceStepError_le_two_mul_budget_mul_sqrt
      m α β hα_nonneg hβ_nonneg hmin hαsum hβsum
  have hsumC :
      ((Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k))
        ≤ C * (2 * B * Real.sqrt τ) := by
    calc
      ((Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k))
          = C * (Finset.range m).sum
              (fun k => commonInfluenceStepError α β k) := by
            rw [Finset.mul_sum]
      _ ≤ C * (2 * B * Real.sqrt τ) :=
            mul_le_mul_of_nonneg_left hsum hC_nonneg
  linarith

/--
Explicit parameter choice for the tensorization error.

If `2 C B` is positive and `τ ≤ (ε / (2 C B))^2`, then the tensorization
error `C * (2 B sqrt τ)` is at most `ε`.
-/
theorem commonInfluenceBudget_le_epsilon_of_tau_le
    {C B τ ε : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (hscale_pos : 0 < 2 * C * B)
    (hτ : τ ≤ (ε / (2 * C * B)) ^ (2 : ℕ)) :
    C * (2 * B * Real.sqrt τ) ≤ ε := by
  have hsqrt :
      Real.sqrt τ ≤ ε / (2 * C * B) := by
    rw [Real.sqrt_le_iff]
    exact ⟨div_nonneg hε_nonneg hscale_pos.le, hτ⟩
  have hmul :
      (2 * C * B) * Real.sqrt τ ≤
        (2 * C * B) * (ε / (2 * C * B)) :=
    mul_le_mul_of_nonneg_left hsqrt hscale_pos.le
  have hscale_ne : 2 * C * B ≠ 0 := ne_of_gt hscale_pos
  have hCB_ne : C * B ≠ 0 := by
    intro hCB
    have : 2 * C * B = 0 := by nlinarith
    exact hscale_ne this
  have hC_ne : C ≠ 0 := by
    intro hC
    exact hCB_ne (by simp [hC])
  have hB_ne : B ≠ 0 := by
    intro hB
    exact hCB_ne (by simp [hB])
  calc
    C * (2 * B * Real.sqrt τ)
        = (2 * C * B) * Real.sqrt τ := by ring
    _ ≤ (2 * C * B) * (ε / (2 * C * B)) := hmul
    _ = ε := by
          field_simp [hscale_ne, hCB_ne, hC_ne, hB_ne]

/--
Epsilon-form tensorized replacement bound for the no-common-influence
summation estimate.
-/
theorem tensorizedReplacement_le_initial_add_epsilon
    (E : ℕ → ℝ) (m : ℕ) (α β : ℕ → ℝ) {C τ B ε : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (hscale_pos : 0 < 2 * C * B)
    (hτ_small : τ ≤ (ε / (2 * C * B)) ^ (2 : ℕ))
    (hC_nonneg : 0 ≤ C)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hmin : ∀ k, k < m → min (α k) (β k) ≤ τ)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ B)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ B)
    (hstep :
      ∀ k, k < m →
        E (k + 1) ≤
          E k + C * commonInfluenceStepError α β k) :
    E m ≤ E 0 + ε := by
  have hbudget :
      E m ≤ E 0 + C * (2 * B * Real.sqrt τ) :=
    tensorizedReplacement_le_initial_add_commonInfluenceBudget
      E m α β hC_nonneg hα_nonneg hβ_nonneg hmin hαsum hβsum hstep
  have herr :
      C * (2 * B * Real.sqrt τ) ≤ ε :=
    commonInfluenceBudget_le_epsilon_of_tau_le
      hε_nonneg hscale_pos hτ_small
  linarith

/--
If each endpoint coordinate variance is bounded by a low-degree influence plus
a common smoothing tail, then no-common low-degree influence gives the
tail-inflated no-common bound needed by tensorization.
-/
theorem min_le_of_endpoint_tail_bounds
    {α β lowα lowβ τ tail : ℝ}
    (hα : α ≤ lowα + tail)
    (hβ : β ≤ lowβ + tail)
    (hmin : min lowα lowβ ≤ τ) :
    min α β ≤ τ + tail := by
  have hle : min α β ≤ min (lowα + tail) (lowβ + tail) :=
    min_le_min hα hβ
  have hshift : min (lowα + tail) (lowβ + tail) = min lowα lowβ + tail := by
    simpa using (min_add_add_right lowα lowβ tail)
  linarith

/--
Coordinatewise tail domination gives the corresponding finite-prefix budget
bound, with an additive `m * tail` loss.
-/
theorem sum_le_low_sum_add_card_mul_tail
    (m : ℕ) (α lowα : ℕ → ℝ) {tail : ℝ}
    (hα_tail : ∀ k, k < m → α k ≤ lowα k + tail) :
    (Finset.range m).sum (fun k => α k)
      ≤ (Finset.range m).sum (fun k => lowα k) + (m : ℝ) * tail := by
  have hsum :
      (Finset.range m).sum (fun k => α k)
        ≤ (Finset.range m).sum (fun k => lowα k + tail) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact hα_tail k (by simpa using hk)
  calc
    (Finset.range m).sum (fun k => α k)
        ≤ (Finset.range m).sum (fun k => lowα k + tail) := hsum
    _ = (Finset.range m).sum (fun k => lowα k) +
        (Finset.range m).sum (fun _k => tail) := by
          rw [Finset.sum_add_distrib]
    _ = (Finset.range m).sum (fun k => lowα k) + (m : ℝ) * tail := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]

/--
If the low-degree profile has total budget `B`, then the full variance profile
has budget `B + m * tail` under coordinatewise tail domination.
-/
theorem sum_le_low_budget_add_card_mul_tail
    (m : ℕ) (α lowα : ℕ → ℝ) {tail B : ℝ}
    (hα_tail : ∀ k, k < m → α k ≤ lowα k + tail)
    (hlow_sum : (Finset.range m).sum (fun k => lowα k) ≤ B) :
    (Finset.range m).sum (fun k => α k) ≤ B + (m : ℝ) * tail := by
  have htail :=
    sum_le_low_sum_add_card_mul_tail m α lowα hα_tail
  linarith

/--
Tail-aware version of the common-influence summation estimate.

This is the arithmetic core of the tail-aware smoothing/truncation passage: if
full martingale variances are bounded by low-degree influence
profiles plus a smoothing tail, and the low-degree profiles have no common
large coordinate, then the tensorization error is controlled by
`sqrt (τ + tail)`.
-/
theorem sum_commonInfluenceStepError_le_two_mul_budget_mul_sqrt_of_tail
    (m : ℕ) (α β lowα lowβ : ℕ → ℝ) {τ tail B : ℝ}
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hα_tail : ∀ k, k < m → α k ≤ lowα k + tail)
    (hβ_tail : ∀ k, k < m → β k ≤ lowβ k + tail)
    (hmin_low : ∀ k, k < m → min (lowα k) (lowβ k) ≤ τ)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ B)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ B) :
    ((Finset.range m).sum (fun k => commonInfluenceStepError α β k))
      ≤ 2 * B * Real.sqrt (τ + tail) := by
  exact sum_commonInfluenceStepError_le_two_mul_budget_mul_sqrt
    m α β hα_nonneg hβ_nonneg
    (fun k hk =>
      min_le_of_endpoint_tail_bounds
        (hα_tail k hk) (hβ_tail k hk) (hmin_low k hk))
    hαsum hβsum

/--
Tail-aware tensorized replacement bound, matching the final smoothing form of
the two-function no-common-influence proof.
-/
theorem tensorizedReplacement_le_initial_add_commonInfluenceBudget_of_tail
    (E : ℕ → ℝ) (m : ℕ) (α β lowα lowβ : ℕ → ℝ) {C τ tail B : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hα_tail : ∀ k, k < m → α k ≤ lowα k + tail)
    (hβ_tail : ∀ k, k < m → β k ≤ lowβ k + tail)
    (hmin_low : ∀ k, k < m → min (lowα k) (lowβ k) ≤ τ)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ B)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ B)
    (hstep :
      ∀ k, k < m →
        E (k + 1) ≤
          E k + C * commonInfluenceStepError α β k) :
    E m ≤ E 0 + C * (2 * B * Real.sqrt (τ + tail)) := by
  have htel :
      E m ≤
        E 0 + (Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k) :=
    telescoping_le_initial_add_sum_range E
      (fun k => C * commonInfluenceStepError α β k) m hstep
  have hsum :=
    sum_commonInfluenceStepError_le_two_mul_budget_mul_sqrt_of_tail
      m α β lowα lowβ hα_nonneg hβ_nonneg hα_tail hβ_tail
      hmin_low hαsum hβsum
  have hsumC :
      ((Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k))
        ≤ C * (2 * B * Real.sqrt (τ + tail)) := by
    calc
      ((Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k))
          = C * (Finset.range m).sum
              (fun k => commonInfluenceStepError α β k) := by
            rw [Finset.mul_sum]
      _ ≤ C * (2 * B * Real.sqrt (τ + tail)) :=
            mul_le_mul_of_nonneg_left hsum hC_nonneg
  linarith

/--
Tail-aware tensorization where the total variance budget is derived from
low-degree influence budgets plus the smoothing tail.
-/
theorem tensorizedReplacement_le_initial_add_commonInfluenceBudget_of_lowBudgetTail
    (E : ℕ → ℝ) (m : ℕ) (α β lowα lowβ : ℕ → ℝ) {C τ tail B : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hα_tail : ∀ k, k < m → α k ≤ lowα k + tail)
    (hβ_tail : ∀ k, k < m → β k ≤ lowβ k + tail)
    (hmin_low : ∀ k, k < m → min (lowα k) (lowβ k) ≤ τ)
    (hlowαsum : (Finset.range m).sum (fun k => lowα k) ≤ B)
    (hlowβsum : (Finset.range m).sum (fun k => lowβ k) ≤ B)
    (hstep :
      ∀ k, k < m →
        E (k + 1) ≤
          E k + C * commonInfluenceStepError α β k) :
    E m ≤ E 0 + C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)) := by
  have hαsum :
      (Finset.range m).sum (fun k => α k) ≤ B + (m : ℝ) * tail :=
    sum_le_low_budget_add_card_mul_tail m α lowα hα_tail hlowαsum
  have hβsum :
      (Finset.range m).sum (fun k => β k) ≤ B + (m : ℝ) * tail :=
    sum_le_low_budget_add_card_mul_tail m β lowβ hβ_tail hlowβsum
  exact tensorizedReplacement_le_initial_add_commonInfluenceBudget_of_tail
    E m α β lowα lowβ hC_nonneg hα_nonneg hβ_nonneg hα_tail hβ_tail
    hmin_low hαsum hβsum hstep

/--
Epsilon-form of the tail-aware tensorized replacement bound: choosing `τ` and the smoothing
tail small enough makes the final error, controlled by `sqrt (τ + tail)`, at most `ε`.
-/
theorem tensorizedReplacement_le_initial_add_epsilon_of_tail
    (E : ℕ → ℝ) (m : ℕ) (α β lowα lowβ : ℕ → ℝ) {C τ tail B ε : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (hscale_pos : 0 < 2 * C * B)
    (hsmall : τ + tail ≤ (ε / (2 * C * B)) ^ (2 : ℕ))
    (hC_nonneg : 0 ≤ C)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hα_tail : ∀ k, k < m → α k ≤ lowα k + tail)
    (hβ_tail : ∀ k, k < m → β k ≤ lowβ k + tail)
    (hmin_low : ∀ k, k < m → min (lowα k) (lowβ k) ≤ τ)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ B)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ B)
    (hstep :
      ∀ k, k < m →
        E (k + 1) ≤
          E k + C * commonInfluenceStepError α β k) :
    E m ≤ E 0 + ε := by
  have hbudget :
      E m ≤ E 0 + C * (2 * B * Real.sqrt (τ + tail)) :=
    tensorizedReplacement_le_initial_add_commonInfluenceBudget_of_tail
      E m α β lowα lowβ hC_nonneg hα_nonneg hβ_nonneg hα_tail hβ_tail
      hmin_low hαsum hβsum hstep
  have herr :
      C * (2 * B * Real.sqrt (τ + tail)) ≤ ε :=
    commonInfluenceBudget_le_epsilon_of_tau_le
      (C := C) (B := B) (τ := τ + tail) (ε := ε)
      hε_nonneg hscale_pos hsmall
  linarith

/--
Epsilon-form of the low-degree-budget plus smoothing-tail tensorization
estimate.
-/
theorem tensorizedReplacement_le_initial_add_epsilon_of_lowBudgetTail
    (E : ℕ → ℝ) (m : ℕ) (α β lowα lowβ : ℕ → ℝ) {C τ tail B ε : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (hscale_pos : 0 < 2 * C * (B + (m : ℝ) * tail))
    (hsmall : τ + tail ≤ (ε / (2 * C * (B + (m : ℝ) * tail))) ^ (2 : ℕ))
    (hC_nonneg : 0 ≤ C)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hα_tail : ∀ k, k < m → α k ≤ lowα k + tail)
    (hβ_tail : ∀ k, k < m → β k ≤ lowβ k + tail)
    (hmin_low : ∀ k, k < m → min (lowα k) (lowβ k) ≤ τ)
    (hlowαsum : (Finset.range m).sum (fun k => lowα k) ≤ B)
    (hlowβsum : (Finset.range m).sum (fun k => lowβ k) ≤ B)
    (hstep :
      ∀ k, k < m →
        E (k + 1) ≤
          E k + C * commonInfluenceStepError α β k) :
    E m ≤ E 0 + ε := by
  have hbudget :
      E m ≤
        E 0 + C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)) :=
    tensorizedReplacement_le_initial_add_commonInfluenceBudget_of_lowBudgetTail
      E m α β lowα lowβ hC_nonneg hα_nonneg hβ_nonneg hα_tail hβ_tail
      hmin_low hlowαsum hlowβsum hstep
  have herr :
      C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)) ≤ ε :=
    commonInfluenceBudget_le_epsilon_of_tau_le
      (C := C) (B := B + (m : ℝ) * tail) (τ := τ + tail) (ε := ε)
      hε_nonneg hscale_pos hsmall
  linarith

end

end
end UniqueGames
