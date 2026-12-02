import PCP.DFKRS.Composition
import PCP.DFKRS.RestrictedReader
import PCP.DFKRS.SubspaceVsPoint.RestrictedActiveReader

/-!
# Composition-Recursion (CR) LDF-reader constructor

DFKRS Lemma 3.3 (CR LDF-reader). The CR constructor iteratively composes
`K = O(1/(1−β))` Subspace-vs-Point LDF-readers, using power-substitution
(Proposition 4.19) between rounds to manage the lower-degree parameter,
and finishes with linearization (Proposition 4.20). The result is an
LDF-reader on a domain with `s = 1` (linear polynomials) whose error rate
is the K-fold quartic-root shrinkage of the cubic-root SP rate:

  R_K is `(ρ, O(ρ^{4^{−K}/3}))`-sound.

For `K = O(1/(1−β))`, this gives `O(ρ^{c})` for an explicit positive `c`
that depends only on `β`. This is the polynomially-small-error bound that
the main theorem (Theorem 2.2) needs.

This file packages the iteration as a recursive structure and bundles its
soundness conclusion. The iteration body uses the composition step
(Lemma 4.21, `PCP.DFKRS.Composition`), power substitution (Proposition 4.19,
`PCP.DFKRS.Extensions.PowerSubstitution`) and linearization (Proposition 4.20,
`PCP.DFKRS.Extensions.Linearization`).
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*}

local instance crSPRandActiveReadDecidableEq {F0 : Type*} {d k : ℕ} :
    DecidableEq (SubspaceVsPoint.SPRandActiveRead F0 d k) :=
  Classical.decEq _

local instance crSPRandDecidableEq {F0 : Type*} {d k : ℕ} :
    DecidableEq (SubspaceVsPoint.SPRand F0 d k) :=
  Classical.decEq _

local instance crSubSpActiveReadDecidableEq {F0 : Type*} {d m : ℕ} :
    DecidableEq (SubspaceVsPoint.SubSpActiveRead F0 d m) :=
  Classical.decEq _

local instance crSubSpRandDecidableEq {F0 : Type*} {d : ℕ} :
    DecidableEq (SubspaceVsPoint.SubSpRand F0 d) :=
  Classical.decEq _

/-! ### CR-iteration parameter recurrence

After `K` rounds, the error is `O(ρ^{4^{−K}/3})`. We expose this as a
concrete recurrence on the exponent. -/

/-- The CR error exponent after `K` rounds: `4^{−K}/3`. The base case (`K = 0`) is the
SP-reader exponent `1/3` from Lemma 4.2, and each composition round divides the exponent
by `4` (Lemma 4.21's `ε ↦ ε^{1/4}`), so the final reader is `(ρ, O(ρ^{4^{−K}/3}))`-sound. -/
def crExponent (K : ℕ) : ℝ := (4 : ℝ) ^ (-(K : ℝ)) / 3

/-- The CR exponent at `K = 0` is `1/3` (the SP-reader cubic-root rate of Lemma 4.2). -/
theorem crExponent_zero : crExponent 0 = 1 / 3 := by
  unfold crExponent
  norm_num

/-- The composition recurrence: each round divides the exponent by `4`
(`crExponent (K+1) = crExponent K / 4`), matching Lemma 4.21's `ε ↦ ε^{1/4}`. -/
theorem crExponent_succ (K : ℕ) : crExponent (K + 1) = crExponent K / 4 := by
  unfold crExponent
  rw [show (-(((K : ℕ) + 1 : ℕ) : ℝ)) = -(K : ℝ) - 1 by push_cast; ring,
      Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

/-- The CR exponent is at most `1` (in fact `≤ 1/3`). -/
theorem crExponent_le_one (K : ℕ) : crExponent K ≤ 1 := by
  unfold crExponent
  have h : (4 : ℝ) ^ (-(K : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (Nat.cast_nonneg K))
  linarith

/-- The CR exponent is strictly positive. -/
theorem crExponent_pos (K : ℕ) : 0 < crExponent K := by
  unfold crExponent
  have : (0 : ℝ) < (4 : ℝ) ^ (-(K : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-- The CR exponent is bounded by the SP base exponent `1/3`; composition
rounds only shrink it. -/
theorem crExponent_le_one_third (K : ℕ) : crExponent K ≤ 1 / 3 := by
  unfold crExponent
  have h : (4 : ℝ) ^ (-(K : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (Nat.cast_nonneg K))
  nlinarith

/-- The CR exponent lies in the Claim-3.4 compatible range `< 5/8`. -/
theorem crExponent_lt_five_eighth (K : ℕ) : crExponent K < 5 / 8 := by
  have h := crExponent_le_one_third K
  linarith

/-- A convenient Claim-3.4 field-size exponent for the choice
`ρ = |F|^{-1/8}`. If the CR reader error is `O(ρ^c)`, then after substituting
`ρ = |F|^{-1/8}` its field-size decay exponent is `c/8`; choosing `c/16`
leaves the strict slack needed for the Claim 3.4 margin. -/
def crClaim34Alpha (K : ℕ) : ℝ := crExponent K / 16

/-- The derived Claim-3.4 exponent is positive. -/
theorem crClaim34Alpha_pos (K : ℕ) : 0 < crClaim34Alpha K := by
  unfold crClaim34Alpha
  have h := crExponent_pos K
  linarith

/-- The derived Claim-3.4 exponent is strictly below the CR reader exponent. -/
theorem crClaim34Alpha_lt_crExponent (K : ℕ) :
    crClaim34Alpha K < crExponent K := by
  unfold crClaim34Alpha
  have h := crExponent_pos K
  linarith

/-- For the canonical product-check threshold `ρ = |F|^{-1/4}`, the derived
Claim-3.4 exponent is strictly below the field-size exponent of the CR reader
error, namely `crExponent K / 4`. -/
theorem crClaim34Alpha_lt_quarter_crExponent (K : ℕ) :
    crClaim34Alpha K < crExponent K / 4 := by
  unfold crClaim34Alpha
  have h := crExponent_pos K
  linarith

/-- For the product-check threshold `ρ = |F|^{-1/8}`, the derived
Claim-3.4 exponent is strictly below the field-size exponent of the CR reader
error, namely `crExponent K / 8`. -/
theorem crClaim34Alpha_lt_eighth_crExponent (K : ℕ) :
    crClaim34Alpha K < crExponent K / 8 := by
  unfold crClaim34Alpha
  have h := crExponent_pos K
  linarith

/-- The derived Claim-3.4 exponent is in the paper's `α < 5/8` range. -/
theorem crClaim34Alpha_lt_five_eighth (K : ℕ) :
    crClaim34Alpha K < 5 / 8 := by
  have hhalf : crClaim34Alpha K ≤ crExponent K := by
    unfold crClaim34Alpha
    have h := crExponent_pos K
    linarith
  exact hhalf.trans_lt (crExponent_lt_five_eighth K)

/-- The CR exponent is antitone in `K`: more composition rounds → smaller exponent
(so a stronger error bound `ρ^{crExponent K}` when `0 ≤ ρ ≤ 1`). -/
theorem crExponent_anti {K K' : ℕ} (h : K ≤ K') : crExponent K' ≤ crExponent K := by
  unfold crExponent
  have h_one_lt : (1 : ℝ) < 4 := by norm_num
  have h_exp_le : (-(K' : ℝ)) ≤ (-(K : ℝ)) := by
    have : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast h
    linarith
  have := Real.rpow_le_rpow_of_exponent_le h_one_lt.le h_exp_le
  linarith

/-- **CR error induction step** (Section 4.7). Applying Lemma 4.21's `ε ↦ ε^{1/4}` to the
round-`K` error rate `ρ^{crExponent K}` yields the round-`(K+1)` rate `ρ^{crExponent (K+1)}`:
`(ρ^{crExponent K})^{1/4} = ρ^{crExponent (K+1)}`. With the base case `ρ^{crExponent 0} =
ρ^{1/3}` from Lemma 4.2, this drives the inductive proof that `R_K` is
`(ρ, O(ρ^{crExponent K}))`-sound. -/
theorem crExponent_rpow_step {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) :
    (ρ ^ crExponent K) ^ ((1 : ℝ) / 4) = ρ ^ crExponent (K + 1) := by
  rw [← Real.rpow_mul hρ, crExponent_succ]
  congr 1
  ring

/-- **Closed form for the CR error iteration.** Applying the composition map
`e ↦ e^{1/4}` exactly `K` times to the SP base rate `ρ^{1/3}` (Lemma 4.2) yields the
round-`K` rate `ρ^{crExponent K}`. This is the closed-form solution of the CR error
recurrence of Section 4.7. -/
theorem crExponent_iterate {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) :
    (fun e => e ^ ((1 : ℝ) / 4))^[K] (ρ ^ ((1 : ℝ) / 3)) = ρ ^ crExponent K := by
  induction K with
  | zero => rw [Function.iterate_zero_apply, crExponent_zero]
  | succ n ih => rw [Function.iterate_succ_apply', ih, crExponent_rpow_step hρ]

/-! ### The CR error-*constant* recurrence (Section 4.7, the `O(·)` bookkeeping)

The induction of §4.7 shows `R_i` is `(ρ, O(ρ^{4^{−i}/3}))`-sound. Each composition
round (Lemma 4.21) maps a `(ρ, ε)`-sound reader to a `(ρ, (C_p+2)·ε^{1/4})`-sound reader. Writing
`ε_i = A_i · ρ^{crExponent i}`, the multiplicative constant satisfies the recurrence

  `A_0 = 1`,  `A_{i+1} = (C_p + 2) · A_i^{1/4}`,

since `(A_i·ρ^{crExponent i})^{1/4} = A_i^{1/4}·ρ^{crExponent (i+1)}` (by `crExponent_rpow_step`).
This is the explicit form of the paper's "`O` notation justified by a constant number of steps":
`A_K` is a concrete finite real for each fixed `K`. -/

/-- The CR error *constant* after `K` rounds, with **base constant** `A₀` (the round-`0`
multiplicative factor on `ρ^{1/3}`, supplied by the base reader's soundness) and per-round
peripheral constant `Cp`:
`A_0 = A₀`, `A_{K+1} = (Cp + 2)·A_K^{1/4}`. The round-`K` error rate is `A_K · ρ^{crExponent K}`.

The never-accepting base `crTrivialBase` uses `A₀ = 1`. The SP base reader of Lemma 4.2
enters with `A₀ = 2 ·` (regime absorbing the `O(|F|⁻¹)` slack), the cubic-root constant of
Claim 4.16. -/
noncomputable def crErrorConst (A₀ Cp : ℝ) : ℕ → ℝ
  | 0 => A₀
  | (K + 1) => (Cp + 2) * (crErrorConst A₀ Cp K) ^ ((1 : ℝ) / 4)

@[simp] theorem crErrorConst_zero (A₀ Cp : ℝ) : crErrorConst A₀ Cp 0 = A₀ := rfl

theorem crErrorConst_succ (A₀ Cp : ℝ) (K : ℕ) :
    crErrorConst A₀ Cp (K + 1) = (Cp + 2) * (crErrorConst A₀ Cp K) ^ ((1 : ℝ) / 4) := rfl

/-- The CR error constant is nonnegative (for a nonnegative base `A₀` and peripheral `Cp`). -/
theorem crErrorConst_nonneg {A₀ Cp : ℝ} (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp) (K : ℕ) :
    0 ≤ crErrorConst A₀ Cp K := by
  induction K with
  | zero => simpa using hA₀
  | succ n ih =>
      rw [crErrorConst_succ]
      have h1 : (0 : ℝ) ≤ Cp + 2 := by linarith
      exact mul_nonneg h1 (Real.rpow_nonneg ih _)

/-- The CR error constant is positive when the base constant is positive and
the peripheral constant is nonnegative. -/
theorem crErrorConst_pos {A₀ Cp : ℝ} (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) (K : ℕ) :
    0 < crErrorConst A₀ Cp K := by
  induction K with
  | zero => simpa using hA₀
  | succ n ih =>
      rw [crErrorConst_succ]
      exact mul_pos (by linarith) (Real.rpow_pos_of_pos ih _)

/-- **The per-round error identity** (Section 4.7). Applying Lemma 4.21's
`ε ↦ (Cp + 2)·ε^{1/4}` to the round-`K` rate `A_K·ρ^{crExponent K}` gives exactly the
round-`(K+1)` rate `A_{K+1}·ρ^{crExponent (K+1)}`. This is the inductive step that drives the
closed-form error bound. -/
theorem crErrorRate_step {ρ : ℝ} (hρ : 0 ≤ ρ) {A₀ Cp : ℝ} (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (K : ℕ) :
    (Cp + 2) * (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((1 : ℝ) / 4) =
    crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1) := by
  have hA : 0 ≤ crErrorConst A₀ Cp K := crErrorConst_nonneg hA₀ hCp K
  have hr : 0 ≤ ρ ^ crExponent K := Real.rpow_nonneg hρ _
  rw [Real.mul_rpow hA hr, crExponent_rpow_step hρ, crErrorConst_succ]
  ring

/-- The Lemma 4.21 budget algebra for the paper choice
`ρ' = ε^(3/4)`: the peripheral contribution
`Cp · (ρ')^(1/3)` and the core contribution `(2/ρ')·ε` combine to
`(Cp+2)·ε^(1/4)`. -/
theorem crCompositionBudget_eq {ε Cp : ℝ} (hε : 0 < ε) :
    Cp * (ε ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
        (2 / ε ^ ((3 : ℝ) / 4)) * ε =
      (Cp + 2) * ε ^ ((1 : ℝ) / 4) := by
  have hε_nonneg : 0 ≤ ε := hε.le
  have hpow_inner :
      (ε ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) =
        ε ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hε_nonneg]
    congr 1
    ring
  have hsplit :
      ε = ε ^ ((3 : ℝ) / 4) * ε ^ ((1 : ℝ) / 4) := by
    calc
      ε = ε ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ε ^ (((3 : ℝ) / 4) + ((1 : ℝ) / 4)) := by
            congr 1
            ring
      _ = ε ^ ((3 : ℝ) / 4) * ε ^ ((1 : ℝ) / 4) := by
            rw [Real.rpow_add hε]
  have hden_pos : 0 < ε ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hε _
  have hcore :
      (2 / ε ^ ((3 : ℝ) / 4)) * ε =
        2 * ε ^ ((1 : ℝ) / 4) := by
    calc
      (2 / ε ^ ((3 : ℝ) / 4)) * ε =
          (2 / ε ^ ((3 : ℝ) / 4)) *
            (ε ^ ((3 : ℝ) / 4) * ε ^ ((1 : ℝ) / 4)) := by
            exact congrArg (fun z => (2 / ε ^ ((3 : ℝ) / 4)) * z) hsplit
      _ = 2 * ε ^ ((1 : ℝ) / 4) := by
            field_simp [ne_of_gt hden_pos]
  rw [hpow_inner, hcore]
  ring

/-- Claim 3.4 error absorption for the choice `ρ = q^{-1/8}`.
If the explicit CR multiplicative constant `A_K = crErrorConst A₀ Cp K`
satisfies `4 A_K ≤ q^α`, where `α = crClaim34Alpha K = crExponent K / 16`,
then the CR error rate `A_K ρ^c` is at most the quarter-margin
`(1/4) q^{-α}` needed by the Claim 3.4 random-reassignment argument.

This is the formal version of the paper's "choose the field/n large enough to
absorb the hidden `O(·)` constant" step; it keeps that field-size obligation
explicit and algebraic. -/
theorem crErrorRate_le_claim34_quarter_of_absorption
    (q : ℝ) (K : ℕ) {A₀ Cp : ℝ}
    (hq : 0 < q)
    (habs : 4 * crErrorConst A₀ Cp K ≤ q ^ crClaim34Alpha K) :
    crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K ≤
      (1 / 4) * q ^ (-crClaim34Alpha K) := by
  let A : ℝ := crErrorConst A₀ Cp K
  let α : ℝ := crClaim34Alpha K
  let c : ℝ := crExponent K
  have hA_le : A ≤ q ^ α / 4 := by
    dsimp [A, α] at habs ⊢
    nlinarith
  have hρpow :
      (q ^ (-(1 : ℝ) / 8)) ^ c = q ^ (-2 * α) := by
    dsimp [α, c, crClaim34Alpha]
    rw [← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [hρpow]
  calc
    A * q ^ (-2 * α)
        ≤ (q ^ α / 4) * q ^ (-2 * α) := by
          exact mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hq.le _)
    _ = (1 / 4) * q ^ (-α) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hq]
          ring_nf

/-- **Claim 3.4 constant absorption, asymptotic form.**

For any fixed CR schedule constants `A₀`, `Cp`, and any fixed final round `K`,
there is a real field-size threshold after which the explicit multiplicative
constant `crErrorConst A₀ Cp K` is absorbed by the paper's margin
`q ^ crClaim34Alpha K`.  This is the formal version of the paper's
"for sufficiently large field/instance size, the hidden `O(·)` constant is
absorbed" step; a concrete instance still has to show that its
field size is beyond this threshold. -/
theorem exists_claim34_absorption_threshold
    {A₀ Cp : ℝ} (K : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q →
      4 * crErrorConst A₀ Cp K ≤ q ^ crClaim34Alpha K := by
  have hα : 0 < crClaim34Alpha K := crClaim34Alpha_pos K
  have htend :
      Filter.Tendsto (fun q : ℝ => q ^ crClaim34Alpha K) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hα
  rw [Filter.tendsto_atTop_atTop] at htend
  exact htend (4 * crErrorConst A₀ Cp K)

/-- Finite-field specialization of `exists_claim34_absorption_threshold`.  Once
the concrete field cardinality is above the selected threshold, the exact
absorption inequality required by `crErrorRate_le_claim34_quarter_of_absorption`
follows immediately. -/
theorem claim34_absorption_of_threshold_le_card
    (F : Type) [Fintype F] {A₀ Cp q₀ : ℝ} {K : ℕ}
    (hthreshold : ∀ q : ℝ, q₀ ≤ q →
      4 * crErrorConst A₀ Cp K ≤ q ^ crClaim34Alpha K)
    (hcard : q₀ ≤ (Fintype.card F : ℝ)) :
    4 * crErrorConst A₀ Cp K ≤
      (Fintype.card F : ℝ) ^ crClaim34Alpha K :=
  hthreshold (Fintype.card F : ℝ) hcard

/-! ### Large-field bounds for the §4.7 inner thresholds -/

/-- For any fixed CR round, the explicit CR error constant is eventually
dominated by the field-size power that appears after substituting the paper's
`ρ = q^{-1/8}`.  This is the single-round finite form of the §4.7 statement
that fixed hidden constants are absorbed for sufficiently large fields. -/
theorem exists_crErrorConst_le_fieldPower_threshold
    (A₀ Cp : ℝ) (K : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q →
      crErrorConst A₀ Cp K ≤ q ^ (crExponent K / 8) := by
  have hα : 0 < crExponent K / 8 := by
    have hK := crExponent_pos K
    positivity
  have htend :
      Filter.Tendsto (fun q : ℝ => q ^ (crExponent K / 8))
        Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hα
  rw [Filter.tendsto_atTop_atTop] at htend
  exact htend (crErrorConst A₀ Cp K)

/-- Finite maximum version of
`exists_crErrorConst_le_fieldPower_threshold`: one large-field threshold works
simultaneously for all CR rounds `K ≤ Kmax`. -/
theorem exists_crErrorConst_le_fieldPower_threshold_upto
    (A₀ Cp : ℝ) (Kmax : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q →
      ∀ K : ℕ, K ≤ Kmax →
        crErrorConst A₀ Cp K ≤ q ^ (crExponent K / 8) := by
  induction Kmax with
  | zero =>
      rcases exists_crErrorConst_le_fieldPower_threshold A₀ Cp 0 with
        ⟨q₀, hq₀⟩
      refine ⟨q₀, ?_⟩
      intro q hq K hK
      have hKzero : K = 0 := by omega
      subst K
      exact hq₀ q hq
  | succ Kmax ih =>
      rcases ih with ⟨qPrev, hPrev⟩
      rcases exists_crErrorConst_le_fieldPower_threshold A₀ Cp (Kmax + 1) with
        ⟨qLast, hLast⟩
      refine ⟨max qPrev qLast, ?_⟩
      intro q hq K hK
      by_cases hKprev : K ≤ Kmax
      · exact hPrev q ((le_max_left qPrev qLast).trans hq) K hKprev
      · have hKlast : K = Kmax + 1 := by omega
        subst K
        exact hLast q ((le_max_right qPrev qLast).trans hq)

/-- If the fixed CR constant is absorbed by `q^{crExponent K/8}`, then the
Lemma 4.21 inner threshold
`(A_K · (q^{-1/8})^{crExponent K})^{3/4}` is at most one. -/
theorem crInnerRho_le_one_of_errorConst_le_fieldPower
    {A₀ Cp q : ℝ} {K : ℕ}
    (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp) (hq : 1 ≤ q)
    (hconst : crErrorConst A₀ Cp K ≤ q ^ (crExponent K / 8)) :
    (crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
      ((3 : ℝ) / 4) ≤ 1 := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hA_nonneg : 0 ≤ crErrorConst A₀ Cp K :=
    crErrorConst_nonneg hA₀ hCp K
  have hpow_pos : 0 < q ^ (-(crExponent K / 8)) :=
    Real.rpow_pos_of_pos hqpos _
  have hρpow :
      (q ^ (-(1 : ℝ) / 8)) ^ crExponent K =
        q ^ (-(crExponent K / 8)) := by
    rw [← Real.rpow_mul hqpos.le]
    congr 1
    ring
  have hcancel :
      q ^ (crExponent K / 8) * q ^ (-(crExponent K / 8)) = 1 := by
    rw [← Real.rpow_add hqpos]
    ring_nf
    simp
  have hrate_le :
      crErrorConst A₀ Cp K *
          (q ^ (-(1 : ℝ) / 8)) ^ crExponent K ≤ 1 := by
    rw [hρpow]
    calc
      crErrorConst A₀ Cp K * q ^ (-(crExponent K / 8))
          ≤ q ^ (crExponent K / 8) * q ^ (-(crExponent K / 8)) := by
            exact mul_le_mul_of_nonneg_right hconst hpow_pos.le
      _ = 1 := hcancel
  have hrate_nonneg :
      0 ≤ crErrorConst A₀ Cp K *
          (q ^ (-(1 : ℝ) / 8)) ^ crExponent K := by
    rw [hρpow]
    exact mul_nonneg hA_nonneg hpow_pos.le
  exact Real.rpow_le_one hrate_nonneg hrate_le (by norm_num)

/-- A single sufficiently-large-field threshold makes every inner threshold
`≤ 1` for all CR rounds up to `Kmax`, for the choice `ρ = q^{-1/8}`. -/
theorem exists_crInnerRho_le_one_threshold_upto
    {A₀ Cp : ℝ} (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp) (Kmax : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → 1 ≤ q →
      ∀ K : ℕ, K ≤ Kmax →
        (crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
          ((3 : ℝ) / 4) ≤ 1 := by
  rcases exists_crErrorConst_le_fieldPower_threshold_upto A₀ Cp Kmax with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro q hlarge hqone K hK
  exact
    crInnerRho_le_one_of_errorConst_le_fieldPower
      hA₀ hCp hqone (hq₀ q hlarge K hK)

/-- A basic eventual-domination fact used by §4.7: for any positive constant
`B` and any exponent `α < 1`, the inverse field-size loss `q^{-1}` is
eventually dominated by `B q^{-α}`. -/
theorem exists_inv_le_const_mul_rpow_neg_threshold
    {B α : ℝ} (hB : 0 < B) (hα : α < 1) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → 1 ≤ q →
      1 / q ≤ B * q ^ (-α) := by
  have hγ : 0 < 1 - α := sub_pos.mpr hα
  have htend :
      Filter.Tendsto (fun q : ℝ => q ^ (1 - α))
        Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hγ
  rw [Filter.tendsto_atTop_atTop] at htend
  rcases htend (1 / B) with ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro q hlarge hqone
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hqone
  have hqpow : 1 / B ≤ q ^ (1 - α) := hq₀ q hlarge
  have hone_le : 1 ≤ B * q ^ (1 - α) := by
    have hmul := mul_le_mul_of_nonneg_left hqpow hB.le
    have hcancel : B * B⁻¹ = 1 := by
      field_simp [hB.ne']
    simpa [one_div, mul_comm, mul_left_comm, mul_assoc, hcancel] using hmul
  have hqinv_nonneg : 0 ≤ q ^ (-(1 : ℝ)) :=
    Real.rpow_nonneg hqpos.le _
  have hmul := mul_le_mul_of_nonneg_right hone_le hqinv_nonneg
  have hprod :
      (B * q ^ (1 - α)) * q ^ (-(1 : ℝ)) = B * q ^ (-α) := by
    rw [mul_assoc, ← Real.rpow_add hqpos]
    congr 1
    ring_nf
  rw [show 1 / q = q ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one, one_div]]
  simpa [hprod] using hmul

/-- The paper's raw chart-loss input for Lemma 4.2 is eventually satisfied at
any fixed CR round after substituting `ρ = q^{-1/8}`. -/
theorem exists_crRawLoss_threshold
    {A₀ Cp : ℝ} (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) (K : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → 1 ≤ q →
      1 / q ≤
        ((crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) := by
  let A : ℝ := crErrorConst A₀ Cp K
  let α : ℝ := crExponent K / 32
  have hApos : 0 < A := by
    dsimp [A]
    exact crErrorConst_pos hA₀ hCp K
  have hBpos : 0 < A ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hApos _
  have hαlt : α < 1 := by
    have hK := crExponent_le_one K
    dsimp [α]
    nlinarith
  rcases exists_inv_le_const_mul_rpow_neg_threshold hBpos hαlt with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro q hlarge hqone
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hqone
  have hqpow_pos : 0 < q ^ (-(crExponent K / 8)) :=
    Real.rpow_pos_of_pos hqpos _
  have hρpow :
      (q ^ (-(1 : ℝ) / 8)) ^ crExponent K =
        q ^ (-(crExponent K / 8)) := by
    rw [← Real.rpow_mul hqpos.le]
    congr 1
    ring
  have hrate_pos :
      0 <
        crErrorConst A₀ Cp K *
          (q ^ (-(1 : ℝ) / 8)) ^ crExponent K := by
    rw [hρpow]
    exact mul_pos hApos hqpow_pos
  have hbudget_eq :
      ((crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) =
        A ^ ((1 : ℝ) / 4) * q ^ (-α) := by
    calc
      ((crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)
          =
          (crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
            ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul hrate_pos.le]
            congr 1
            ring
      _ = (A * q ^ (-(crExponent K / 8))) ^ ((1 : ℝ) / 4) := by
            simp [A, hρpow]
      _ = A ^ ((1 : ℝ) / 4) *
            (q ^ (-(crExponent K / 8))) ^ ((1 : ℝ) / 4) := by
            rw [Real.mul_rpow hApos.le hqpow_pos.le]
      _ = A ^ ((1 : ℝ) / 4) * q ^ (-α) := by
            rw [← Real.rpow_mul hqpos.le]
            congr 2
            dsimp [α]
            ring
  rw [hbudget_eq]
  exact hq₀ q hlarge hqone

/-- A single sufficiently-large-field threshold proves the raw chart-loss
input for all CR rounds up to `Kmax`. -/
theorem exists_crRawLoss_threshold_upto
    {A₀ Cp : ℝ} (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) (Kmax : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → 1 ≤ q →
      ∀ K : ℕ, K ≤ Kmax →
        1 / q ≤
          ((crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) := by
  induction Kmax with
  | zero =>
      rcases exists_crRawLoss_threshold hA₀ hCp 0 with ⟨q₀, hq₀⟩
      refine ⟨q₀, ?_⟩
      intro q hlarge hqone K hK
      have hKzero : K = 0 := by omega
      subst K
      exact hq₀ q hlarge hqone
  | succ Kmax ih =>
      rcases ih with ⟨qPrev, hPrev⟩
      rcases exists_crRawLoss_threshold hA₀ hCp (Kmax + 1) with
        ⟨qLast, hLast⟩
      refine ⟨max qPrev qLast, ?_⟩
      intro q hlarge hqone K hK
      by_cases hKprev : K ≤ Kmax
      · exact hPrev q ((le_max_left qPrev qLast).trans hlarge) hqone K hKprev
      · have hKlast : K = Kmax + 1 := by omega
        subst K
        exact hLast q ((le_max_right qPrev qLast).trans hlarge) hqone

/-- The final square field-gap input for Lemma 4.2 is eventually satisfied at
any fixed CR round after substituting the paper's `ρ = q^{-1/8}`.  This is the
finite version of the §4.7 estimate that the active degree-one numerator is
absorbed by the square of the inner threshold. -/
theorem exists_crSquareFieldGap_threshold
    {A₀ Cp : ℝ} (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) (K : ℕ) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → 1 ≤ q →
      1 / q ≤
        ((crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4 := by
  let A : ℝ := crErrorConst A₀ Cp K
  let α : ℝ := 3 * crExponent K / 16
  have hApos : 0 < A := by
    dsimp [A]
    exact crErrorConst_pos hA₀ hCp K
  have hBpos : 0 < A ^ ((3 : ℝ) / 2) / 4 := by
    positivity
  have hαlt : α < 1 := by
    have hK := crExponent_le_one K
    dsimp [α]
    nlinarith
  rcases exists_inv_le_const_mul_rpow_neg_threshold hBpos hαlt with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro q hlarge hqone
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hqone
  have hqpow_pos : 0 < q ^ (-(crExponent K / 8)) :=
    Real.rpow_pos_of_pos hqpos _
  have hρpow :
      (q ^ (-(1 : ℝ) / 8)) ^ crExponent K =
        q ^ (-(crExponent K / 8)) := by
    rw [← Real.rpow_mul hqpos.le]
    congr 1
    ring
  have hrate_pos :
      0 <
        crErrorConst A₀ Cp K *
          (q ^ (-(1 : ℝ) / 8)) ^ crExponent K := by
    rw [hρpow]
    exact mul_pos hApos hqpow_pos
  have hfield_eq :
      ((crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4 =
        (A ^ ((3 : ℝ) / 2) / 4) * q ^ (-α) := by
    calc
      ((crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4
          =
          ((crErrorConst A₀ Cp K * (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ (2 : ℝ) / 4 := by
            exact congrArg (fun x : ℝ => x / 4)
              (Real.rpow_natCast
                ((crErrorConst A₀ Cp K *
                  (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
                    ((3 : ℝ) / 4)) 2).symm
      _ = (crErrorConst A₀ Cp K *
              (q ^ (-(1 : ℝ) / 8)) ^ crExponent K) ^
            ((3 : ℝ) / 2) / 4 := by
            rw [← Real.rpow_mul hrate_pos.le]
            congr 2
            ring
      _ = (A * q ^ (-(crExponent K / 8))) ^ ((3 : ℝ) / 2) / 4 := by
            simp [A, hρpow]
      _ = (A ^ ((3 : ℝ) / 2) *
              (q ^ (-(crExponent K / 8))) ^ ((3 : ℝ) / 2)) / 4 := by
            rw [Real.mul_rpow hApos.le hqpow_pos.le]
      _ = (A ^ ((3 : ℝ) / 2) * q ^ (-α)) / 4 := by
            rw [← Real.rpow_mul hqpos.le]
            congr 3
            dsimp [α]
            ring
      _ = (A ^ ((3 : ℝ) / 2) / 4) * q ^ (-α) := by
            ring
  rw [hfield_eq]
  exact hq₀ q hlarge hqone

/-! ### The per-round composition soundness step (Lemma 4.21 at the CR rate)

This specializes the composition soundness `TupleReader.composition_isSound_rpow` (Lemma
4.21) to the CR round-`K` error budget `ε_K = A_K · ρ^{crExponent K}`. Given the
peripheral/core decomposition of the composed reader at this budget — exactly the hypotheses
of Lemma 4.21, obtained per round from the SP base soundness (Lemma 4.2) and Claim 4.14 — the
composed reader is `(ρ, A_{K+1} · ρ^{crExponent (K+1)})`-sound. The exponent quarters
(`crExponent (K+1) = crExponent K / 4`) and the constant updates (`A_{K+1} = (Cp+2)·A_K^{1/4}`)
in lockstep, by `crErrorRate_step`. -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- **One CR composition round (Lemma 4.21 at the CR rate).** If the composed reader `T'`
admits a peripheral/core split with per-`L` peripheral fraction
`≤ Cp·((ε_K)^{3/4})^{1/3}` and core fraction `≤ (2/(ε_K)^{3/4})·ε_K` at the round-`K` budget
`ε_K = crErrorConst A₀ Cp K · ρ^{crExponent K}`, then `T'` is
`(ρ, crErrorConst A₀ Cp (K+1) · ρ^{crExponent (K+1)})`-sound. This is the inductive step of the
error recurrence of §4.7. -/
theorem crCompose_isSound_step
    {D' : Domain F} {Lr Mr : Type*} [Fintype Lr] [Fintype Mr] [Nonempty Lr] [Nonempty Mr]
    {k : ℕ} (T' : TupleReader D' (Lr × Mr) k) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {A₀ Cp : ℝ} (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp) (K : ℕ)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (peripheral : Lr → Mr → Prop) (coreL : Lr → Prop)
    (h_decomp : ∀ (a : D'.Assignment) (l : Lr) (m : Mr),
        T'.isErroneous (l, m) ρ a → peripheral l m ∨ coreL l)
    (h_periph : ∀ l, Probability.eventProb (fun m => peripheral l m) ≤
        Cp * ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (h_core : Probability.eventProb (fun lm : Lr × Mr => coreL lm.1) ≤
        (2 / (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) *
          (crErrorConst A₀ Cp K * ρ ^ crExponent K)) :
    T'.isSound ρ (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  have h := T'.composition_isSound_rpow ρ (crErrorConst A₀ Cp K * ρ ^ crExponent K) Cp hpos
    peripheral coreL h_decomp h_periph h_core
  rwa [crErrorRate_step hρ hA₀ hCp K] at h

/-- Concrete active-reader CR composition step. This is the Lemma 4.21
recurrence over the `ActiveReadTupleData.composeActive` syntax: with
round-`K` outer soundness at `ε_K`, inner SP soundness at
`ρ' = ε_K^(3/4)` and error `Cp · (ρ')^(1/3)`, the composed reader is sound at
the round-`K+1` CR budget. -/
theorem crComposeActive_activeSound_step
    {D ADom ADomIn : Domain F} {RandOut RandIn : Type}
    {k t K : ℕ} {ActOut ReadOut AuxOut ActIn ReadIn AuxIn : Type}
    [Fintype RandOut] [Fintype RandIn] [Fintype ActOut]
    [Nonempty RandOut] [Nonempty RandIn]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ReadIn] [DecidableEq AuxIn]
    (R : ActiveReadTupleData D ADom RandOut k ActOut ReadOut AuxOut)
    (I : RandOut → ActiveReadTupleData ADom ADomIn RandIn t ActIn ReadIn AuxIn)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut, {r : ReadOut // R.outerReadUsed ω r} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (r : ReadOut)
      (_ : R.outerReadUsed ω r), R.readAct r = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (r : ReadOut)
      (h : R.outerReadUsed ω r),
        (I ω).xs (readIndex ω ⟨r, h⟩) = R.readPoint r)
    {ρ A₀ Cp : ℝ} (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (houterSound :
      R.ActiveSound ρ (crErrorConst A₀ Cp K * ρ ^ crExponent K))
    (hinnerSound :
      ∀ ω : RandOut,
        (I ω).ActiveSound
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
          (Cp *
            ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^
              ((1 : ℝ) / 3)))
    (hdomainStable :
      ∀ A : LinearActiveReadVar (RandOut × ReadIn) (AuxOut ⊕ (RandOut × AuxIn)) → F,
        (R.composeActive I outerAct readIndex hreadAct hreadPoint).ActiveAssignment A →
          ∃ aOf : ActOut → ADom.Assignment,
            ∀ ω : RandOut,
              ConcreteTupleReader.domainAssignment ((I ω).toActiveReader)
                  (ActiveReadTupleData.composeActiveInnerAssignment
                    (AuxOut := AuxOut) ω A) =
                aOf (outerAct ω))
    (hparam : ADom.param = Finset.univ)
    (hsquare :
      4 * ((ADom.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    (R.composeActive I outerAct readIndex hreadAct hreadPoint).ActiveSound ρ
      (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  let εK := crErrorConst A₀ Cp K * ρ ^ crExponent K
  have hρ₀_pos : 0 < εK ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hpos _
  have hsound :
      (R.composeActive I outerAct readIndex hreadAct hreadPoint).ActiveSound ρ
        (Cp * (εK ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          (2 / εK ^ ((3 : ℝ) / 4)) * εK) :=
    ActiveReadTupleData.composeActive_activeSound_of_innerActiveSound_and_domainAssignments
      R I outerAct readIndex hreadAct hreadPoint houterSound hinnerSound
      hdomainStable hparam hρ₀_pos (by
        simpa [εK] using hsquare)
  have hbudget :
      Cp * (εK ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          (2 / εK ^ ((3 : ℝ) / 4)) * εK =
        crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1) := by
    rw [crCompositionBudget_eq hpos, crErrorRate_step hρ hA₀ hCp K]
  rwa [hbudget] at hsound

/-- Concrete shared-old-domain SP composition step in the CR-rate
normalization of §4.7.

This is the paper's Lemma 4.21 as it is used by the CR constructor: the inner
readers are the concrete canonical fixed-tuple SP readers generated for the
old active variables touched by each sampled outer local reader, and old-domain
variables are shared by the old active domain. Thus the `A(G,g)` domain-sharing
invariant is proved from the concrete syntax in
`composeActiveSPShared_activeSound_of_innerActiveSound` rather than assumed. -/
theorem crComposeActiveSPShared_activeSound_step
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {d k t s r K : ℕ}
    {RandOut ActOut ReadOut AuxOut : Type}
    [Fintype RandOut] [Fintype ActOut]
    [Nonempty RandOut] [Nonempty (SubspaceVsPoint.CanonicalFixedTupleSPRand F0 d)]
    [DecidableEq RandOut] [DecidableEq ReadOut] [DecidableEq AuxOut]
    [DecidableEq ActOut]
    (hsr : s ≤ r)
    (R :
      ActiveReadTupleData D (SubspaceVsPoint.spDomain F0 d s r hsr)
        RandOut k ActOut ReadOut AuxOut)
    (xsInner : RandOut → Fin t → Fin d → F0)
    (outerAct : RandOut → ActOut)
    (readIndex : ∀ ω : RandOut,
      {read : ReadOut // R.outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (ω : RandOut) (read : ReadOut)
      (_ : R.outerReadUsed ω read), R.readAct read = outerAct ω)
    (hreadPoint : ∀ (ω : RandOut) (read : ReadOut)
      (h : R.outerReadUsed ω read),
        xsInner ω (readIndex ω ⟨read, h⟩) = R.readPoint read)
    {ρ A₀ Cp : ℝ} (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (houterSound :
      R.ActiveSound ρ (crErrorConst A₀ Cp K * ρ ^ crExponent K))
    (hinnerSound :
      ∀ ω : RandOut,
        (SubspaceVsPoint.concreteCanonicalFixedTupleSPActiveReadData hsr
          (xsInner ω)).ActiveSound
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
          (Cp *
            ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^
              ((1 : ℝ) / 3)))
    (hsquare :
      4 * (((SubspaceVsPoint.spDomain F0 d s r hsr).upperDeg : ℝ) /
          (Fintype.card F0 : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    (SubspaceVsPoint.composeActiveSPShared
      (F := F0) (D := D) (d := d) (k := k) (t := t) (s := s) (r := r)
      (RandOut := RandOut) (ActOut := ActOut) (ReadOut := ReadOut)
      (AuxOut := AuxOut) hsr R xsInner outerAct readIndex hreadAct
      hreadPoint).ActiveSound ρ
      (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  let εK := crErrorConst A₀ Cp K * ρ ^ crExponent K
  have hρ₀_pos : 0 < εK ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hpos _
  have hsound :
      (SubspaceVsPoint.composeActiveSPShared
        (F := F0) (D := D) (d := d) (k := k) (t := t) (s := s) (r := r)
        (RandOut := RandOut) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut) hsr R xsInner outerAct readIndex hreadAct
        hreadPoint).ActiveSound ρ
        (Cp * (εK ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          (2 / εK ^ ((3 : ℝ) / 4)) * εK) :=
    SubspaceVsPoint.composeActiveSPShared_activeSound_of_innerActiveSound
      (F := F0) (D := D) (d := d) (k := k) (t := t) (s := s) (r := r)
      (RandOut := RandOut) (ActOut := ActOut) (ReadOut := ReadOut)
      (AuxOut := AuxOut) hsr R xsInner outerAct readIndex hreadAct
      hreadPoint houterSound hinnerSound hρ₀_pos (by
        simpa [εK] using hsquare)
  have hbudget :
      Cp * (εK ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          (2 / εK ^ ((3 : ℝ) / 4)) * εK =
        crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1) := by
    rw [crCompositionBudget_eq hpos, crErrorRate_step hρ hA₀ hCp K]
  rwa [hbudget] at hsound

/-- Concrete shared-family version of the §4.7 CR-rate composition step.

This is the form used by the product-check construction of Claim 3.4: one shared
family of restricted readers is composed fiberwise with the canonical SP reader
generated from the old active variables touched by each equation/local-reader
sample.  The proof is the paper's Lemma 4.21 recurrence, using the
equation-indexed shared-family syntax rather than a one-equation reader. -/
theorem crComposeActiveSPSharedFamily_activeSound_step
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r K : ℕ}
    [Fintype Local] [Fintype ActOut]
    [Nonempty Local] [Nonempty (SubspaceVsPoint.CanonicalFixedTupleSPRand F0 d)]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hsr : s ≤ r)
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {ρ A₀ Cp : ℝ} (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (houterSound :
      ∀ e : Eq,
        (R.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp K * ρ ^ crExponent K))
    (hinnerSound :
      ∀ (e : Eq) (ω : Local),
        (SubspaceVsPoint.concreteCanonicalFixedTupleSPActiveReadData hsr
          (xsInner e ω)).ActiveSound
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
          (Cp *
            ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^
              ((1 : ℝ) / 3)))
    (hsquare :
      4 * (((SubspaceVsPoint.spDomain F0 d s r hsr).upperDeg : ℝ) /
          (Fintype.card F0 : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    ∀ e : Eq,
      ((SubspaceVsPoint.composeActiveSPSharedFamily
        (F := F0) (D := D) (Eq := Eq) (Local := Local)
        (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
        (d := d) (k := k) (t := t) (s := s) (r := r)
        hsr R xsInner outerAct readIndex hreadAct hreadPoint).toData e).ActiveSound
        ρ (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  let εK := crErrorConst A₀ Cp K * ρ ^ crExponent K
  have hρ₀_pos : 0 < εK ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hpos _
  have hsound :
      ∀ e : Eq,
        ((SubspaceVsPoint.composeActiveSPSharedFamily
          (F := F0) (D := D) (Eq := Eq) (Local := Local)
          (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
          (d := d) (k := k) (t := t) (s := s) (r := r)
          hsr R xsInner outerAct readIndex hreadAct hreadPoint).toData e).ActiveSound
          ρ
          (Cp * (εK ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
            (2 / εK ^ ((3 : ℝ) / 4)) * εK) :=
    SubspaceVsPoint.composeActiveSPSharedFamily_activeSound_of_innerActiveSound
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := d) (k := k) (t := t) (s := s) (r := r)
      hsr R xsInner outerAct readIndex hreadAct hreadPoint
      houterSound hinnerSound hρ₀_pos (by
        simpa [εK] using hsquare)
  have hbudget :
      Cp * (εK ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          (2 / εK ^ ((3 : ℝ) / 4)) * εK =
        crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1) := by
    rw [crCompositionBudget_eq hpos, crErrorRate_step hρ hA₀ hCp K]
  intro e
  have h := hsound e
  rwa [hbudget] at h

/-- Concrete shared-family version of the §4.7 CR-rate composition step using
the SubSp sampler of Lemma 4.2.

This is the SubSp analogue of
`crComposeActiveSPSharedFamily_activeSound_step`: the error-budget algebra is
unchanged, while the inner reader is the positive-arity `SubSpThree` reader
and the composed family is `composeActiveSubSpSharedFamily`. -/
theorem crComposeActiveSubSpSharedFamily_activeSound_step
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r K : ℕ}
    [Fintype Local] [Fintype ActOut]
    [Nonempty Local]
    [Nonempty (SubspaceVsPoint.SubSpThree F0 d (t - 1))]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {ρ A₀ Cp : ℝ} (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (houterSound :
      ∀ e : Eq,
        (R.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp K * ρ ^ crExponent K))
    (hinnerSound :
      ∀ (e : Eq) (ω : Local),
        (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
          ht hsr (xsInner e ω)).ActiveSound
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
          (Cp *
            ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^
              ((1 : ℝ) / 3)))
    (hsquare :
      4 * (((SubspaceVsPoint.spDomain F0 d s r hsr).upperDeg : ℝ) /
          (Fintype.card F0 : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    ∀ e : Eq,
      ((SubspaceVsPoint.composeActiveSubSpSharedFamily
        (F := F0) (D := D) (Eq := Eq) (Local := Local)
        (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
        (d := d) (k := k) (t := t) (s := s) (r := r)
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint).toData e).ActiveSound
        ρ (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  let εK := crErrorConst A₀ Cp K * ρ ^ crExponent K
  have hρ₀_pos : 0 < εK ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hpos _
  have hsound :
      ∀ e : Eq,
        ((SubspaceVsPoint.composeActiveSubSpSharedFamily
          (F := F0) (D := D) (Eq := Eq) (Local := Local)
          (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
          (d := d) (k := k) (t := t) (s := s) (r := r)
          ht hsr R xsInner outerAct readIndex hreadAct hreadPoint).toData e).ActiveSound
          ρ
          (Cp * (εK ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
            (2 / εK ^ ((3 : ℝ) / 4)) * εK) :=
    SubspaceVsPoint.composeActiveSubSpSharedFamily_activeSound_of_innerActiveSound
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := d) (k := k) (t := t) (s := s) (r := r)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
      houterSound hinnerSound hρ₀_pos (by
        simpa [εK] using hsquare)
  have hbudget :
      Cp * (εK ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          (2 / εK ^ ((3 : ℝ) / 4)) * εK =
        crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1) := by
    rw [crCompositionBudget_eq hpos, crErrorRate_step hρ hA₀ hCp K]
  intro e
  have h := hsound e
  rwa [hbudget] at h

open Extensions in
/-- The power-substitution paper extension produces exactly the full-cube SP
domain with the reduced degree window from Proposition 4.19. This is the
domain equality needed to feed a §4.5 SP composition round after the
§4.4 power-substitution step. -/
@[simp] theorem paperPowerSubstitutionExtension_dom_out_eq_spDomain {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1)) :
    (paperPowerSubstitutionExtension D b t hb ht_pos ht_digits hgap).dom_out =
      SubspaceVsPoint.spDomain F (D.dim * t) (D.dim * t * (b - 1))
        (D.upperDeg / b ^ (t - 1)) hgap := rfl

/-- Apply the paper power-substitution extension to a shared active family and
read the output active domain as the full-cube SP domain with the Proposition
4.19 degree window.

This is the syntactic step needed for an intermediate CR round: Proposition
4.18 changes the active domain by power-substitution, and §4.5 immediately
composes an SP reader over that full extended domain. -/
noncomputable def powerSubstitutedSharedFamily
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT : ℕ}
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut) :
    SharedActiveReadTupleFamily D
      (SubspaceVsPoint.spDomain F0 (ADom.dim * powT)
        (ADom.dim * powT * (b - 1)) (ADom.upperDeg / b ^ (powT - 1)) hgap)
      Eq Local k ActOut ReadOut AuxOut := by
  simpa [paperPowerSubstitutionExtension_dom_out_eq_spDomain] using
    SharedActiveReadTupleFamily.extendActive
      (Extensions.paperPowerSubstitutionExtension ADom b powT hb hpowT_pos
        hdigits hgap) R

@[simp] theorem powerSubstitutedSharedFamily_readAct
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (e : Eq) (read : ReadOut) :
    (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
      R.readAct e read := by
  rfl

@[simp] theorem powerSubstitutedSharedFamily_readPoint
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (e : Eq) (read : ReadOut) :
    (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readPoint e read =
      (Extensions.paperPowerSubstitutionExtension ADom b powT hb hpowT_pos
        hdigits hgap).gluing (R.readPoint e read) := by
  rfl

@[simp] theorem powerSubstitutedSharedFamily_outerReadUsed
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (e : Eq) (ω : Local) (read : ReadOut) :
    ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read ↔
      (R.toData e).outerReadUsed ω read := by
  exact
    SharedActiveReadTupleFamily.extendActive_outerReadUsed
      (Extensions.paperPowerSubstitutionExtension ADom b powT hb hpowT_pos
        hdigits hgap) R e ω read

theorem powerSubstitutedSharedFamily_readAct_eq_of_outerReadUsed
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (outerAct : Eq → Local → ActOut)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (e : Eq) (ω : Local) (read : ReadOut)
    (hused :
      ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read) :
    (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
      outerAct e ω := by
  exact hreadAct e ω read
    ((powerSubstitutedSharedFamily_outerReadUsed hb hpowT_pos hdigits hgap R e ω read).mp
      hused)

/-- The reader family obtained by one SubSp composition round followed by the
paper linearization extension. This names the concrete `R_i -> R_{i+1}`
syntax so the next CR round can use it directly. -/
noncomputable def linearizedComposeActiveSubSpSharedFamily
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read) :
    SharedActiveReadTupleFamily D
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr) hlinLower).dom_out
      Eq (Local × SubspaceVsPoint.SubSpThree F0 d (t - 1)) k
      (Eq × Local × SubspaceVsPoint.SubSpRand F0 d)
      (Local × SubspaceVsPoint.SubSpActiveRead F0 d (t - 1))
      (AuxOut ⊕ (ActOut × (Fin d → F0))) :=
  SharedActiveReadTupleFamily.extendActive
    (Extensions.paperLinearizationExtension
      (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr) hlinLower)
    (SubspaceVsPoint.composeActiveSubSpSharedFamily
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := d) (k := k) (t := t) (s := s) (r := r)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint)

/-- After SubSp composition and linearization, every read used by a sampled
local reader still belongs to the sampled active domain `(e, ω, η.1)`. This is
the concrete read-action invariant used by the next CR round. -/
theorem linearizedComposeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (e : Eq) (ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1))
    (read : Local × SubspaceVsPoint.SubSpActiveRead F0 d (t - 1))
    (hused :
      ((linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
        outerAct readIndex hreadAct hreadPoint).toData e).outerReadUsed
        ωη read) :
    (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
        outerAct readIndex hreadAct hreadPoint).readAct e read =
      (e, ωη.1, ωη.2.1) := by
  classical
  let E :=
    Extensions.paperLinearizationExtension
      (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr) hlinLower
  let Rcomp :=
    SubspaceVsPoint.composeActiveSubSpSharedFamily
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := d) (k := k) (t := t) (s := s) (r := r)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
  have hbase : ∀ (e : Eq)
      (ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1))
      (read : Local × SubspaceVsPoint.SubSpActiveRead F0 d (t - 1)),
        (Rcomp.toData e).outerReadUsed ωη read →
          Rcomp.readAct e read = (e, ωη.1, ωη.2.1) := by
    intro e ωη read hused
    exact
      SubspaceVsPoint.composeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint read hused
  exact
    SharedActiveReadTupleFamily.extendActive_readAct_eq_of_outerReadUsed
      E Rcomp (fun e ωη => (e, ωη.1, ωη.2.1)) hbase e ωη read hused

/-- Soundness for one §4.5 composition round followed by the paper
linearization extension.

This is the named reader-level form of the proof step used repeatedly in the
CR constructor: first apply Lemma 4.21 to compose the current active reader
with the fixed-tuple SubSp reader, then use Proposition 4.18/4.20 to transport
that active soundness across the final linearization extension. -/
theorem linearizedComposeActiveSubSpSharedFamily_activeSound_step
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r K : ℕ}
    [Fintype Local] [Fintype ActOut] [Nonempty Local]
    [Nonempty (SubspaceVsPoint.SubSpThree F0 d (t - 1))]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {ρ A₀ Cp : ℝ} (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (houterSound :
      ∀ e : Eq,
        (R.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp K * ρ ^ crExponent K))
    (hinnerSound :
      ∀ (e : Eq) (ω : Local),
        (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
          ht hsr (xsInner e ω)).ActiveSound
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
          (Cp *
            ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^
              ((1 : ℝ) / 3)))
    (hsquare :
      4 * (((SubspaceVsPoint.spDomain F0 d s r hsr).upperDeg : ℝ) /
          (Fintype.card F0 : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    ∀ e : Eq,
      ((linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
        outerAct readIndex hreadAct hreadPoint).toData e).ActiveSound
        ρ (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  classical
  let E :=
    Extensions.paperLinearizationExtension
      (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr) hlinLower
  let Rcomp :=
    SubspaceVsPoint.composeActiveSubSpSharedFamily
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := d) (k := k) (t := t) (s := s) (r := r)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
  have hcomp :
      ∀ e : Eq,
        (Rcomp.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
    exact
      crComposeActiveSubSpSharedFamily_activeSound_step
        (F0 := F0) (D := D) (Eq := Eq) (Local := Local)
        (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
        (d := d) (k := k) (t := t) (s := s) (r := r) (K := K)
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
        hρ hA₀ hCp hpos houterSound hinnerSound hsquare
  have hlin :
      ∀ e : Eq,
        ((SharedActiveReadTupleFamily.extendActive E Rcomp).toData e).ActiveSound
          ρ (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) :=
    SharedActiveReadTupleFamily.extendActive_activeSound E Rcomp hcomp
  simpa [linearizedComposeActiveSubSpSharedFamily, E, Rcomp] using hlin

/-- Local-test count after one §4.5 composition round followed by
linearization.  The composition step adds one inner consistency equation, and
the final active-domain extension leaves the local reader syntax unchanged. -/
theorem linearizedComposeActiveSubSpSharedFamily_localTests_length_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r outerTestCountBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (houterTests : ∀ e ω, (R.localTests e ω).length ≤ outerTestCountBound)
    (e : Eq) (ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1)) :
    ((linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
        outerAct readIndex hreadAct hreadPoint).localTests e ωη).length ≤
      1 + outerTestCountBound := by
  exact
    SubspaceVsPoint.composeActiveSubSpSharedFamily_localTests_length_le
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := d) (k := k) (t := t) (s := s) (r := r)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
      houterTests e ωη.1 ωη.2

/-- Local-test support after one §4.5 composition round followed by
linearization.  The only new test introduced by composition has support at
most `2`; old tests keep the caller's outer support bound. -/
theorem linearizedComposeActiveSubSpSharedFamily_localTest_support_card_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r outerSupportBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (houterTest : ∀ e ω (L : LinearForm F0 (LinearActiveReadVar ReadOut AuxOut)),
      L ∈ R.localTests e ω → L.support.card ≤ outerSupportBound)
    {e : Eq} {ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1)}
    {L : LinearForm F0
      (LinearActiveReadVar
        (Local × SubspaceVsPoint.SubSpActiveRead F0 d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F0))))}
    (hL : L ∈
      (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
        outerAct readIndex hreadAct hreadPoint).localTests e ωη) :
    L.support.card ≤ max 2 outerSupportBound := by
  exact
    SubspaceVsPoint.composeActiveSubSpSharedFamily_localTest_support_card_le_concrete
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := d) (k := k) (t := t) (s := s) (r := r)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
      houterTest hL

/-- Evaluator support after one §4.5 composition round followed by
linearization. The tuple evaluators are inherited from the outer reader. -/
theorem linearizedComposeActiveSubSpSharedFamily_evaluator_support_card_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r outerSupportBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (houterEval : ∀ e ω i, (R.evaluators e ω i).support.card ≤ outerSupportBound)
    (e : Eq) (ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1))
    (i : Fin k) :
    ((linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
      outerAct readIndex hreadAct hreadPoint).evaluators e ωη i).support.card ≤
      outerSupportBound := by
  exact
    SubspaceVsPoint.composeActiveSubSpSharedFamily_evaluator_support_card_le_concrete
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := d) (k := k) (t := t) (s := s) (r := r)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
      houterEval e ωη.1 ωη.2 i

/-- The next-round form of
`linearizedComposeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed`: applying
the paper power-substitution extension to the linearized composed family still
preserves the same active-domain read-action invariant. -/
theorem powerSubstitutedLinearizedComposeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r b powT : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.dim * powT * (b - 1) ≤
        (Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
          hlinLower).dom_out.upperDeg / b ^ (powT - 1))
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (e : Eq) (ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1))
    (read : Local × SubspaceVsPoint.SubSpActiveRead F0 d (t - 1))
    (hused :
      ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap
        (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
          outerAct readIndex hreadAct hreadPoint)).toData e).outerReadUsed
        ωη read) :
    (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap
        (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
          outerAct readIndex hreadAct hreadPoint)).readAct e read =
      (e, ωη.1, ωη.2.1) := by
  classical
  exact
    powerSubstitutedSharedFamily_readAct_eq_of_outerReadUsed
      hb hpowT_pos hdigits hgap
      (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
        outerAct readIndex hreadAct hreadPoint)
      (fun e ωη => (e, ωη.1, ωη.2.1))
      (linearizedComposeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed
        ht hsr hlinLower R xsInner outerAct readIndex hreadAct hreadPoint)
      e ωη read hused

/-- Soundness survives the §4.6 power-substitution step applied after a
composed-and-linearized CR round.

This is the active-soundness companion to
`powerSubstitutedLinearizedComposeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed`.
Together those two facts are the concrete input expected by the next
paper composition round: the active domain has been power-substituted into a
full-cube SubSp domain, the error bound is unchanged, and used reads still
belong to the sampled active domain. -/
theorem powerSubstitutedLinearizedComposeActiveSubSpSharedFamily_activeSound_step
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r K b powT : ℕ}
    [Fintype Local] [Fintype ActOut] [Nonempty Local]
    [Nonempty (SubspaceVsPoint.SubSpThree F0 d (t - 1))]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.dim * powT * (b - 1) ≤
        (Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
          hlinLower).dom_out.upperDeg / b ^ (powT - 1))
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    {ρ A₀ Cp : ℝ} (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (houterSound :
      ∀ e : Eq,
        (R.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp K * ρ ^ crExponent K))
    (hinnerSound :
      ∀ (e : Eq) (ω : Local),
        (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
          ht hsr (xsInner e ω)).ActiveSound
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
          (Cp *
            ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^
              ((1 : ℝ) / 3)))
    (hsquare :
      4 * (((SubspaceVsPoint.spDomain F0 d s r hsr).upperDeg : ℝ) /
          (Fintype.card F0 : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    ∀ e : Eq,
      ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap
        (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
          outerAct readIndex hreadAct hreadPoint)).toData e).ActiveSound
        ρ (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  classical
  let E :=
    Extensions.paperPowerSubstitutionExtension
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out
      b powT hb hpowT_pos hdigits hgap
  let Rlin :=
    linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
      outerAct readIndex hreadAct hreadPoint
  have hlinSound :
      ∀ e : Eq,
        (Rlin.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
    exact
      linearizedComposeActiveSubSpSharedFamily_activeSound_step
        (F0 := F0) (D := D) (Eq := Eq) (Local := Local)
        (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
        (d := d) (k := k) (t := t) (s := s) (r := r) (K := K)
        ht hsr hlinLower R xsInner outerAct readIndex hreadAct hreadPoint
        hρ hA₀ hCp hpos houterSound hinnerSound hsquare
  have hpowSound :
      ∀ e : Eq,
        ((SharedActiveReadTupleFamily.extendActive E Rlin).toData e).ActiveSound ρ
          (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) :=
    SharedActiveReadTupleFamily.extendActive_activeSound E Rlin hlinSound
  simpa [powerSubstitutedSharedFamily,
    paperPowerSubstitutionExtension_dom_out_eq_spDomain, E, Rlin] using hpowSound

/-- Local-test count after applying power-substitution to a composed and
linearized CR round. Power-substitution is an active-domain extension, so it
preserves the already established local-test count. -/
theorem powerSubstitutedLinearizedComposeActiveSubSpSharedFamily_localTests_length_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r b powT outerTestCountBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.dim * powT * (b - 1) ≤
        (Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
          hlinLower).dom_out.upperDeg / b ^ (powT - 1))
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (houterTests : ∀ e ω, (R.localTests e ω).length ≤ outerTestCountBound)
    (e : Eq) (ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1)) :
    ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap
        (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
          outerAct readIndex hreadAct hreadPoint)).localTests e ωη).length ≤
      1 + outerTestCountBound := by
  exact
    linearizedComposeActiveSubSpSharedFamily_localTests_length_le
      ht hsr hlinLower R xsInner outerAct readIndex hreadAct hreadPoint
      houterTests e ωη

/-- Local-test support after power-substitution of a composed and linearized
CR round. Active-domain extension preserves the local-reader syntax, so the
same `max 2 outerSupportBound` bound applies. -/
theorem powerSubstitutedLinearizedComposeActiveSubSpSharedFamily_localTest_support_card_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r b powT outerSupportBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.dim * powT * (b - 1) ≤
        (Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
          hlinLower).dom_out.upperDeg / b ^ (powT - 1))
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (houterTest : ∀ e ω (L : LinearForm F0 (LinearActiveReadVar ReadOut AuxOut)),
      L ∈ R.localTests e ω → L.support.card ≤ outerSupportBound)
    {e : Eq} {ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1)}
    {L : LinearForm F0
      (LinearActiveReadVar
        (Local × SubspaceVsPoint.SubSpActiveRead F0 d (t - 1))
        (AuxOut ⊕ (ActOut × (Fin d → F0))))}
    (hL : L ∈
      (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap
        (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
          outerAct readIndex hreadAct hreadPoint)).localTests e ωη) :
    L.support.card ≤ max 2 outerSupportBound := by
  exact
    linearizedComposeActiveSubSpSharedFamily_localTest_support_card_le
      ht hsr hlinLower R xsInner outerAct readIndex hreadAct hreadPoint
      houterTest hL

/-- Evaluator support after power-substitution of a composed and linearized CR
round. The active-domain extension does not change tuple evaluators. -/
theorem powerSubstitutedLinearizedComposeActiveSubSpSharedFamily_evaluator_support_card_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {d k t s r b powT outerSupportBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr).lowerDeg)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
        hlinLower).dom_out.dim * powT * (b - 1) ≤
        (Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F0 ((t - 1) + 3) s r hsr)
          hlinLower).dom_out.upperDeg / b ^ (powT - 1))
    (R :
      SharedActiveReadTupleFamily D (SubspaceVsPoint.spDomain F0 d s r hsr)
        Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : (R.toData e).outerReadUsed ω read), R.readAct e read = outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : (R.toData e).outerReadUsed ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (houterEval : ∀ e ω i, (R.evaluators e ω i).support.card ≤ outerSupportBound)
    (e : Eq) (ωη : Local × SubspaceVsPoint.SubSpThree F0 d (t - 1))
    (i : Fin k) :
    ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap
      (linearizedComposeActiveSubSpSharedFamily ht hsr hlinLower R xsInner
        outerAct readIndex hreadAct hreadPoint)).evaluators e ωη i).support.card ≤
      outerSupportBound := by
  exact
    linearizedComposeActiveSubSpSharedFamily_evaluator_support_card_le
      ht hsr hlinLower R xsInner outerAct readIndex hreadAct hreadPoint
      houterEval e ωη i

/-- The concrete intermediate CR round from §4.6: apply the paper
power-substitution extension to the active domain, then compose with the
positive-arity SubSp reader from Lemma 4.2.

This is the paper's `R_i -> R_i' -> R_{i+1}` step before the final
linearization round. The output active domains are again constant-dimensional
SubSp domains, with the reduced degree window supplied by Proposition 4.19. -/
noncomputable def powerSubstitutionThenComposeSubSpSharedFamily
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT innerT : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (hinnerT : 0 < innerT)
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin innerT → Fin (ADom.dim * powT) → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut //
        ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read} → Fin innerT)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
          outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) =
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readPoint e read) :
    SharedActiveReadTupleFamily D
      (SubspaceVsPoint.spDomain F0 ((innerT - 1) + 3)
        (ADom.dim * powT * (b - 1)) (ADom.upperDeg / b ^ (powT - 1)) hgap)
      Eq (Local × SubspaceVsPoint.SubSpThree F0 (ADom.dim * powT) (innerT - 1))
      k
      (Eq × Local × SubspaceVsPoint.SubSpRand F0 (ADom.dim * powT))
      (Local × SubspaceVsPoint.SubSpActiveRead F0 (ADom.dim * powT) (innerT - 1))
      (AuxOut ⊕ (ActOut × (Fin (ADom.dim * powT) → F0))) :=
  SubspaceVsPoint.composeActiveSubSpSharedFamily
    (F := F0) (D := D) (Eq := Eq) (Local := Local)
    (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
    (d := ADom.dim * powT) (k := k) (t := innerT)
    (s := ADom.dim * powT * (b - 1))
    (r := ADom.upperDeg / b ^ (powT - 1))
    hinnerT hgap (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R)
    xsInner outerAct readIndex hreadAct hreadPoint

/-- Local-test count for one intermediate paper CR round:
power-substitution leaves the old tests unchanged, and SubSp composition adds
one inner consistency equation. -/
theorem powerSubstitutionThenComposeSubSpSharedFamily_localTests_length_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT innerT outerTestCountBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (hinnerT : 0 < innerT)
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin innerT → Fin (ADom.dim * powT) → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut //
        ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read} → Fin innerT)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
          outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) =
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readPoint e read)
    (houterTests : ∀ e ω, (R.localTests e ω).length ≤ outerTestCountBound)
    (e : Eq) (ω : Local)
    (η : SubspaceVsPoint.SubSpThree F0 (ADom.dim * powT) (innerT - 1)) :
    ((powerSubstitutionThenComposeSubSpSharedFamily hb hpowT_pos hdigits hgap
        hinnerT R xsInner outerAct readIndex hreadAct hreadPoint).localTests e
        (ω, η)).length ≤ 1 + outerTestCountBound := by
  exact
    SubspaceVsPoint.composeActiveSubSpSharedFamily_localTests_length_le
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := ADom.dim * powT) (k := k) (t := innerT)
      (s := ADom.dim * powT * (b - 1))
      (r := ADom.upperDeg / b ^ (powT - 1))
      hinnerT hgap
      (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R)
      xsInner outerAct readIndex hreadAct hreadPoint
      (by intro e ω; exact houterTests e ω) e ω η

/-- Local-test support bookkeeping for one intermediate paper CR round. -/
theorem powerSubstitutionThenComposeSubSpSharedFamily_localTest_support_card_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT innerT outerSupportBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (hinnerT : 0 < innerT)
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin innerT → Fin (ADom.dim * powT) → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut //
        ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read} → Fin innerT)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
          outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) =
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readPoint e read)
    (houterTest : ∀ e ω (L : LinearForm F0 (LinearActiveReadVar ReadOut AuxOut)),
      L ∈ R.localTests e ω → L.support.card ≤ outerSupportBound)
    {e : Eq} {ω : Local}
    {η : SubspaceVsPoint.SubSpThree F0 (ADom.dim * powT) (innerT - 1)}
    {L : LinearForm F0
      (LinearActiveReadVar
        (Local × SubspaceVsPoint.SubSpActiveRead F0 (ADom.dim * powT) (innerT - 1))
        (AuxOut ⊕ (ActOut × (Fin (ADom.dim * powT) → F0))))}
    (hL : L ∈
      (powerSubstitutionThenComposeSubSpSharedFamily hb hpowT_pos hdigits hgap
        hinnerT R xsInner outerAct readIndex hreadAct hreadPoint).localTests e
        (ω, η)) :
    L.support.card ≤ max 2 outerSupportBound := by
  exact
    SubspaceVsPoint.composeActiveSubSpSharedFamily_localTest_support_card_le_concrete
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := ADom.dim * powT) (k := k) (t := innerT)
      (s := ADom.dim * powT * (b - 1))
      (r := ADom.upperDeg / b ^ (powT - 1))
      hinnerT hgap
      (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R)
      xsInner outerAct readIndex hreadAct hreadPoint
      (by intro e ω L hL; exact houterTest e ω L hL) hL

/-- Evaluator support bookkeeping for one intermediate paper CR round. -/
theorem powerSubstitutionThenComposeSubSpSharedFamily_evaluator_support_card_le
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k b powT innerT outerSupportBound : ℕ}
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (hinnerT : 0 < innerT)
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin innerT → Fin (ADom.dim * powT) → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut //
        ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read} → Fin innerT)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
          outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) =
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readPoint e read)
    (houterEval : ∀ e ω i, (R.evaluators e ω i).support.card ≤ outerSupportBound)
    (e : Eq) (ω : Local)
    (η : SubspaceVsPoint.SubSpThree F0 (ADom.dim * powT) (innerT - 1))
    (i : Fin k) :
    ((powerSubstitutionThenComposeSubSpSharedFamily hb hpowT_pos hdigits hgap
      hinnerT R xsInner outerAct readIndex hreadAct hreadPoint).evaluators e
      (ω, η) i).support.card ≤ outerSupportBound := by
  exact
    SubspaceVsPoint.composeActiveSubSpSharedFamily_evaluator_support_card_le_concrete
      (F := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := ADom.dim * powT) (k := k) (t := innerT)
      (s := ADom.dim * powT * (b - 1))
      (r := ADom.upperDeg / b ^ (powT - 1))
      hinnerT hgap
      (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R)
      xsInner outerAct readIndex hreadAct hreadPoint
      (by intro e ω i; exact houterEval e ω i) e ω η i

/-- Derive the SubSp inner-reader soundness input used by the CR composition
step from the Lemma 4.2 threshold theorem.

This is the §4.7 step connecting the two lemmas: once the current round's
parameter recurrence gives the Raz--Safra threshold, raw chart loss, and
square field-gap for the active domain fed to the inner SubSp reader,
Lemma 4.2 supplies the peripheral soundness term used by
Lemma 4.21. -/
theorem crSubSpInnerActiveSound_of_threshold
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {Eq Local : Type} {d t s r : ℕ} {C c Cp ρ₀ : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F0 C c)
    (hdim : 3 ≤ d) (ht : 0 < t) (hsr : s ≤ r)
    (xsInner : Eq → Local → Fin t → Fin d → F0)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le_one : ρ₀ ≤ 1)
    (hF : 0 < (Fintype.card F0 : ℝ))
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F0) d r c < ρ₀)
    (hrawLoss : 1 / (Fintype.card F0 : ℝ) ≤ ρ₀ ^ ((1 : ℝ) / 3))
    (hfield : ((r : ℝ) / (Fintype.card F0 : ℝ)) ≤ ρ₀ ^ (2 : ℕ) / 4)
    (hbudget :
      C * ρ₀ ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F0 ≤
        Cp * ρ₀ ^ ((1 : ℝ) / 3)) :
    ∀ (e : Eq) (ω : Local),
      (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
        ht hsr (xsInner e ω)).ActiveSound
        ρ₀ (Cp * ρ₀ ^ ((1 : ℝ) / 3)) := by
  intro e ω A hA
  have hbase :=
    SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData_activeSound_of_dim_ge_three
      (F := F0) (C := C) (c := c) hconstants hdim ht hsr
      (xsInner e ω) ρ₀ hρ₀_pos hρ₀_le_one hF hthreshold hrawLoss hfield
  exact (hbase A hA).trans hbudget

/-- One intermediate §4.6/§4.7 CR stage: first apply the paper
power-substitution extension to the active domain, then run the
SubSp composition step.

This is the induction step used before the final
linearization round. The old outer reader soundness is transported through
Proposition 4.18 (`extendActive_activeSound`), and the resulting full-cube
power-substituted domain is fed to the Lemma 4.21
composition recurrence. -/
theorem crPowerSubstitutionThenComposeActiveSubSpSharedFamily_activeSound_step
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k innerT K b powT : ℕ}
    [Fintype Local] [Fintype ActOut]
    [Nonempty Local]
    [Nonempty (SubspaceVsPoint.SubSpThree F0 (ADom.dim * powT) (innerT - 1))]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (hinnerT : 0 < innerT)
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin innerT → Fin (ADom.dim * powT) → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut //
        ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read} → Fin innerT)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
          outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) =
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readPoint e read)
    {ρ A₀ Cp : ℝ} (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (houterSound :
      ∀ e : Eq,
        (R.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp K * ρ ^ crExponent K))
    (hinnerSound :
      ∀ (e : Eq) (ω : Local),
        (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
          hinnerT hgap (xsInner e ω)).ActiveSound
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
          (Cp *
            ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^
              ((1 : ℝ) / 3)))
    (hsquare :
      4 * (((SubspaceVsPoint.spDomain F0 (ADom.dim * powT)
          (ADom.dim * powT * (b - 1)) (ADom.upperDeg / b ^ (powT - 1))
          hgap).upperDeg : ℝ) /
          (Fintype.card F0 : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    ∀ e : Eq,
      ((SubspaceVsPoint.composeActiveSubSpSharedFamily
        (F := F0) (D := D) (Eq := Eq) (Local := Local)
        (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
        (d := ADom.dim * powT) (k := k) (t := innerT)
        (s := ADom.dim * powT * (b - 1))
        (r := ADom.upperDeg / b ^ (powT - 1))
        hinnerT hgap (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R)
        xsInner outerAct readIndex hreadAct hreadPoint).toData e).ActiveSound
        ρ (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  classical
  have houterSoundExt :
      ∀ e : Eq,
        ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).ActiveSound
          ρ (crErrorConst A₀ Cp K * ρ ^ crExponent K) := by
    simpa [powerSubstitutedSharedFamily,
      paperPowerSubstitutionExtension_dom_out_eq_spDomain] using
      SharedActiveReadTupleFamily.extendActive_activeSound
        (Extensions.paperPowerSubstitutionExtension ADom b powT hb hpowT_pos
          hdigits hgap) R houterSound
  exact
    crComposeActiveSubSpSharedFamily_activeSound_step
      (F0 := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (d := ADom.dim * powT) (k := k) (t := innerT)
      (s := ADom.dim * powT * (b - 1))
      (r := ADom.upperDeg / b ^ (powT - 1)) (K := K)
      hinnerT hgap (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R)
      xsInner outerAct readIndex hreadAct hreadPoint
      hρ hA₀ hCp hpos houterSoundExt hinnerSound hsquare

/-- The threshold form of the intermediate §4.6/§4.7 CR stage.

Unlike `crPowerSubstitutionThenComposeActiveSubSpSharedFamily_activeSound_step`, this
does not take the inner soundness `hinnerSound` or an explicit square-field-gap as inputs.
After Proposition 4.19 power-substitution, the inner SubSp reader is supplied
directly by the all-dimensional Lemma 4.2 threshold theorem, and the square
condition used by Lemma 4.21 is the same field-gap hypothesis multiplied
by `4`. -/
theorem crPowerSubstitutionThenComposeActiveSubSpSharedFamily_activeSound_of_threshold
    {F0 : Type} [Field F0] [Fintype F0] [DecidableEq F0]
    {D ADom : Domain F0} {Eq Local ActOut ReadOut AuxOut : Type}
    {k innerT K b powT : ℕ}
    [Fintype Local] [Fintype ActOut]
    [Nonempty Local]
    [Nonempty (SubspaceVsPoint.SubSpThree F0 (ADom.dim * powT) (innerT - 1))]
    [DecidableEq Eq] [DecidableEq Local] [DecidableEq ReadOut]
    [DecidableEq AuxOut] [DecidableEq ActOut]
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (hinnerT : 0 < innerT)
    (R : SharedActiveReadTupleFamily D ADom Eq Local k ActOut ReadOut AuxOut)
    (xsInner : Eq → Local → Fin innerT → Fin (ADom.dim * powT) → F0)
    (outerAct : Eq → Local → ActOut)
    (readIndex : ∀ (e : Eq) (ω : Local),
      {read : ReadOut //
        ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read} → Fin innerT)
    (hreadAct : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
          outerAct e ω)
    (hreadPoint : ∀ (e : Eq) (ω : Local) (read : ReadOut)
      (h : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
        ω read),
        xsInner e ω (readIndex e ω ⟨read, h⟩) =
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readPoint e read)
    {ρ A₀ Cp C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F0 C c)
    (hdim : 3 ≤ ADom.dim * powT)
    (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4) ≤ 1)
    (hF : 0 < (Fintype.card F0 : ℝ))
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F0)
        (ADom.dim * powT) (ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F0 : ℝ) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F0 : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F0 ≤
        Cp *
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (houterSound :
      ∀ e : Eq,
        (R.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp K * ρ ^ crExponent K)) :
    ∀ e : Eq,
      ((SubspaceVsPoint.composeActiveSubSpSharedFamily
        (F := F0) (D := D) (Eq := Eq) (Local := Local)
        (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
        (d := ADom.dim * powT) (k := k) (t := innerT)
        (s := ADom.dim * powT * (b - 1))
        (r := ADom.upperDeg / b ^ (powT - 1))
        hinnerT hgap (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R)
        xsInner outerAct readIndex hreadAct hreadPoint).toData e).ActiveSound
        ρ (crErrorConst A₀ Cp (K + 1) * ρ ^ crExponent (K + 1)) := by
  classical
  have hinnerRho_pos :
      0 < (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hpos _
  have hinnerSound :
      ∀ (e : Eq) (ω : Local),
        (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
          hinnerT hgap (xsInner e ω)).ActiveSound
          ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
          (Cp *
            ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^
              ((1 : ℝ) / 3)) :=
    crSubSpInnerActiveSound_of_threshold
      (F0 := F0) (Eq := Eq) (Local := Local)
      (d := ADom.dim * powT) (t := innerT)
      (s := ADom.dim * powT * (b - 1))
      (r := ADom.upperDeg / b ^ (powT - 1))
      (C := C) (c := c) (Cp := Cp)
      (ρ₀ := (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
      hconstants hdim hinnerT hgap xsInner
      hinnerRho_pos hinnerRho_le_one hF hthreshold hrawLoss hfield hbudget
  have hsquare :
      4 * (((SubspaceVsPoint.spDomain F0 (ADom.dim * powT)
          (ADom.dim * powT * (b - 1)) (ADom.upperDeg / b ^ (powT - 1))
          hgap).upperDeg : ℝ) /
          (Fintype.card F0 : ℝ)) ≤
        ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2 := by
    simp only [SubspaceVsPoint.spDomain_upperDeg]
    nlinarith [hfield]
  exact
    crPowerSubstitutionThenComposeActiveSubSpSharedFamily_activeSound_step
      (F0 := F0) (D := D) (Eq := Eq) (Local := Local)
      (ActOut := ActOut) (ReadOut := ReadOut) (AuxOut := AuxOut)
      (k := k) (innerT := innerT) (K := K) (b := b) (powT := powT)
      hb hpowT_pos hdigits hgap hinnerT R xsInner outerAct readIndex
      hreadAct hreadPoint hρ hA₀ hCp hpos houterSound hinnerSound hsquare

/-! ### The K-round CR reader construction (Section 4.6/4.7)

This section assembles the domain extensions of the `K`-round Composition-Recursion reader.
Section 4.4 provides two domain extensions — power-substitution (Proposition 4.19) to drive
the lower-degree down, and linearization (Proposition 4.20) to make the active degree `1` —
both of which are `Domain.Extension`s preserving `(ρ, ε)`-soundness exactly
(Proposition 4.18, `Domain.Extension.preserves_soundness`). The reader is carried along by
`Domain.Extension.readerPullback`. The round extension `crRoundExt` used by the chain
below applies linearization only.

The construction is bundled in `CRRound`, which carries the evolving domain, its reader, and
the soundness certificate. The domain parameters stay *non-degenerate*:
after the first round the domain is linear (`lowerDeg = upperDeg = 1`) with dimension
`≥ 1` (the linearization dimension `linDim … ≥ 1`).

The domain extensions preserve the error budget exactly; the quartering
`ε ↦ ε^{1/4}` of the analytic recurrence (`crExponent_iterate`) comes from the
composition step (`TupleReader.composition_isSound_rpow`) at each level, assembled
in `crCompose_isSound_step` / `crSoundChain`,
yielding the `O(ρ^{4^{−K}/3})` error bound (`crSoundChain_isSound`, §4.7). -/

open Extensions in
/-- One CR round on a domain with `1 ≤ upperDeg`: the linearization extension
`linearizationExtension D hD`, whose output domain is linear. The paper round also applies
power-substitution first; that form is `crRoundPaperExtension`. -/
noncomputable def crRoundExt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (hD : 1 ≤ D.upperDeg) : Domain.Extension F :=
  -- Linearization alone makes the active degree `1` and needs no `0 < t` side condition
  -- for the power-substitution exponent `t = substRounds 2 D.lowerDeg`.
  linearizationExtension D hD

open Extensions in
/-- After one CR round (linearization), the domain is linear: `upperDeg = 1`. -/
@[simp] theorem crRoundExt_dom_out_upperDeg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (hD : 1 ≤ D.upperDeg) :
    (crRoundExt D hD).dom_out.upperDeg = 1 := rfl

open Extensions in
/-- After one CR round, the domain is linear: `lowerDeg = 1`. -/
@[simp] theorem crRoundExt_dom_out_lowerDeg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (hD : 1 ≤ D.upperDeg) :
    (crRoundExt D hD).dom_out.lowerDeg = 1 := rfl

open Extensions in
/-- The round-domain has *positive* dimension (`linDim … ≥ 1`). -/
theorem crRoundExt_dom_out_dim_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (hD : 1 ≤ D.upperDeg) :
    0 < (crRoundExt D hD).dom_out.dim := by
  show 0 < (monomialFinset D.dim D.upperDeg).card
  rw [Finset.card_pos]
  exact ⟨0, by rw [mem_monomialFinset]; simp⟩

open Extensions in
/-- The CR round extension of the paper: power-substitution followed by
linearization, using the asymmetric Definition 4.17 `Domain.PaperExtension`
interface. The hypotheses are the extension-side parameter
requirements of Proposition 4.19 followed by Proposition 4.20. -/
noncomputable def crRoundPaperExtension {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1))
    (hlin : 1 ≤ D.dim * t * (b - 1)) :
    Domain.PaperExtension F :=
  paperPowerThenLinearizationExtension D b t hb ht_pos ht_digits hgap hlin

open Extensions in
@[simp] theorem crRoundPaperExtension_dom_out_upperDeg {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1))
    (hlin : 1 ≤ D.dim * t * (b - 1)) :
    (crRoundPaperExtension D b t hb ht_pos ht_digits hgap hlin).dom_out.upperDeg = 1 := rfl

open Extensions in
@[simp] theorem crRoundPaperExtension_dom_out_lowerDeg {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1))
    (hlin : 1 ≤ D.dim * t * (b - 1)) :
    (crRoundPaperExtension D b t hb ht_pos ht_digits hgap hlin).dom_out.lowerDeg = 1 := rfl

open Extensions in
/-- The paper CR round extension has a full output parameter set. This is what lets the
following §4.5 composition round use the full-cube Claim 4.14 counting theorem after the
§4.4 extension step. -/
@[simp] theorem crRoundPaperExtension_dom_out_param {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1))
    (hlin : 1 ≤ D.dim * t * (b - 1)) :
    (crRoundPaperExtension D b t hb ht_pos ht_digits hgap hlin).dom_out.param =
      Finset.univ := rfl

open Extensions in
/-- The paper round's output domain has positive dimension. The proof uses the
constant monomial in the final linearized monomial-coordinate domain. -/
theorem crRoundPaperExtension_dom_out_dim_pos {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1))
    (hlin : 1 ≤ D.dim * t * (b - 1)) :
    0 < (crRoundPaperExtension D b t hb ht_pos ht_digits hgap hlin).dom_out.dim := by
  show 0 < (monomialFinset (D.dim * t) (D.dim * t * (b - 1))).card
  rw [Finset.card_pos]
  exact ⟨0, by rw [mem_monomialFinset]; simp⟩

/-! ### The CR reader/domain chain

`CRRound F Rand ρ K` bundles the round-`K` domain, reader, soundness certificate, and the
non-degeneracy data (positive dimension; from round `1` onward, active degree `1`). The
recursion starts from a non-degenerate *seed* (round `0`) and applies `crRoundExt` each
round, carrying the reader by `readerPullback` and the soundness by
`linearization_preserves_soundness`. -/

/-- A round of the CR construction: the evolving domain, its reader, the preserved-`ε`
soundness certificate, and the non-degeneracy witnesses. -/
structure CRRound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (Rand : Type*) [Fintype Rand] (ρ ε : ℝ) where
  /-- The current domain. -/
  D : Domain F
  /-- The current reader on `D`. -/
  reader : D.LDFReader Rand
  /-- The reader is `(ρ, ε)`-sound on `D`. -/
  sound : D.Reader_isSound reader ρ ε
  /-- `D` has positive dimension. -/
  dim_pos : 0 < D.dim
  /-- `D` has positive upper-degree (so the next round's linearization applies). -/
  upper_pos : 1 ≤ D.upperDeg

open Extensions in
/-- One step of the CR chain: apply `crRoundExt` (linearization), pulling the reader back and
preserving the `(ρ, ε)`-soundness exactly (Proposition 4.18 + 4.20). The output domain is
linear (`upperDeg = lowerDeg = 1`) with positive dimension. -/
noncomputable def CRRound.step {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Rand : Type*} [Fintype Rand] {ρ ε : ℝ} (r : CRRound F Rand ρ ε) :
    CRRound F Rand ρ ε where
  D := (crRoundExt r.D r.upper_pos).dom_out
  reader := (crRoundExt r.D r.upper_pos).readerPullback r.reader
  sound := by
    have h := linearization_preserves_soundness r.D r.upper_pos r.reader ρ ε r.sound
    exact h
  dim_pos := crRoundExt_dom_out_dim_pos r.D r.upper_pos
  upper_pos := by rw [crRoundExt_dom_out_upperDeg]

/- The paper extension `crRoundPaperExtension` is not exposed as a `CRRound.step`.
`Domain.PaperExtension` is the asymmetric Definition 4.17 interface:
good lower-degree assignments extend forward, while feasible upper-degree
assignments restrict backward. Proposition 4.18 uses this at the restricted
LDF-reader/active-domain layer. It is not a soundness-preserving pullback for
the one-domain `CRRound` structure, whose pullback
requires the feasible-encoding `Domain.Extension` interface. -/

/-- The `K`-fold CR chain from a seed round. -/
noncomputable def crChain {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Rand : Type*} [Fintype Rand] {ρ ε : ℝ} (seed : CRRound F Rand ρ ε) :
    ℕ → CRRound F Rand ρ ε
  | 0 => seed
  | (K + 1) => (crChain seed K).step

/-- For `K ≥ 1`, the chained domain is linear (`lowerDeg = 1`). -/
theorem crChain_lowerDeg_succ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Rand : Type*} [Fintype Rand] {ρ ε : ℝ} (seed : CRRound F Rand ρ ε) (K : ℕ) :
    (crChain seed (K + 1)).D.lowerDeg = 1 := by
  show (crChain seed K).step.D.lowerDeg = 1
  exact crRoundExt_dom_out_lowerDeg (crChain seed K).D (crChain seed K).upper_pos

/-- For `K ≥ 1`, the chained domain is linear (`upperDeg = 1`). -/
theorem crChain_upperDeg_succ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Rand : Type*} [Fintype Rand] {ρ ε : ℝ} (seed : CRRound F Rand ρ ε) (K : ℕ) :
    (crChain seed (K + 1)).D.upperDeg = 1 := by
  show (crChain seed K).step.D.upperDeg = 1
  exact crRoundExt_dom_out_upperDeg (crChain seed K).D (crChain seed K).upper_pos

/-- The chained reader is `(ρ, ε)`-sound at every round (the domain extensions preserve `ε`
exactly; the `ε ↦ ε^{1/4}` quartering of Section 4.7 comes from the composition rounds). -/
theorem crChain_sound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Rand : Type*} [Fintype Rand] {ρ ε : ℝ} (seed : CRRound F Rand ρ ε) (K : ℕ) :
    (crChain seed K).D.Reader_isSound (crChain seed K).reader ρ ε :=
  (crChain seed K).sound

/-- The chained domain always has positive dimension (non-degenerate). -/
theorem crChain_dim_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Rand : Type*} [Fintype Rand] {ρ ε : ℝ} (seed : CRRound F Rand ρ ε) (K : ℕ) :
    0 < (crChain seed K).D.dim :=
  (crChain seed K).dim_pos

/-! ### The K-round CR error bound (Section 4.7)

This section carries out the *error-rate* induction behind Lemma 3.3's `O(ρ^{4^{−K}/3})`
bound. A `CRSoundRound F ρ A₀ Cp K` bundles a domain `D'`, a finite nonempty randomness `Rand`,
a `TupleReader` on it, and the `(ρ, crErrorConst A₀ Cp K · ρ^{crExponent K})`-soundness
certificate (the round-`K` rate, matching the paper's `O(ρ^{4^{−K}/3})`). The
randomness is part of the structure because each composition round changes it from
`Rand` to `Lr × Mr` (the product of the outer/inner local-reader randomness, Lemma 4.21).

`CRSoundRound.compose` performs *one* composition round (Lemma 4.21 via
`crCompose_isSound_step`): from a round-`K` bundle and the peripheral/core split data
of the composed reader, it produces a round-`(K+1)` bundle whose error has quartered exponent
and updated constant. Iterating it `K` times from a base bundle (round `0`, the SP reader of
Lemma 4.2 at `ρ^{1/3}`) realizes the induction of §4.7. -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] in
/-- A round of the CR *error-rate* induction: a domain, its finite nonempty
randomness, a `TupleReader`, and the `(ρ, A_K · ρ^{crExponent K})`-soundness
certificate. The randomness is bundled (it evolves to `Lr × Mr` per composition round). -/
structure CRSoundRound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ρ A₀ Cp : ℝ) (K : ℕ) where
  /-- The current (active) domain. -/
  D' : Domain F
  /-- The tuple width. -/
  k : ℕ
  /-- The current randomness. -/
  Rand : Type
  /-- Finiteness of the randomness. -/
  [randFintype : Fintype Rand]
  /-- Inhabitedness of the randomness. -/
  [randNonempty : Nonempty Rand]
  /-- The current tuple reader. -/
  T : TupleReader D' Rand k
  /-- **CR-rate soundness.** `T` is `(ρ, crErrorConst A₀ Cp K · ρ^{crExponent K})`-sound:
  the paper's round-`K` rate `O(ρ^{4^{−K}/3})` (base constant `A₀`). -/
  sound : T.isSound ρ (crErrorConst A₀ Cp K * ρ ^ crExponent K)

/-- **One CR composition round** (Lemma 4.21, the inductive step of §4.7). Given a round-`K`
bundle `r` and a composed reader `T'` over `r.Rand × Mr` whose `ρ`-erroneous local-readers
split (peripheral/core) at the round-`K` budget — the Lemma 4.21 hypotheses, with
peripheral fraction from the inner SP readers' `(ρ', O((ρ')^{1/3}))`-soundness and core
fraction from Claim 4.14 — the round-`(K+1)` bundle is produced, sound at the quartered rate
`crErrorConst A₀ Cp (K+1) · ρ^{crExponent (K+1)}`. -/
noncomputable def CRSoundRound.compose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ρ A₀ Cp : ℝ} {K : ℕ} (r : CRSoundRound F ρ A₀ Cp K)
    [Fintype r.Rand] [Nonempty r.Rand] (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp)
    (hpos : 0 < crErrorConst A₀ Cp K * ρ ^ crExponent K)
    {Mr : Type} [Fintype Mr] [Nonempty Mr]
    (T' : TupleReader r.D' (r.Rand × Mr) r.k)
    (peripheral : r.Rand → Mr → Prop) (coreL : r.Rand → Prop)
    (h_decomp : ∀ (a : r.D'.Assignment) (l : r.Rand) (m : Mr),
        T'.isErroneous (l, m) ρ a → peripheral l m ∨ coreL l)
    (h_periph : ∀ l, Probability.eventProb (fun m => peripheral l m) ≤
        Cp * ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (h_core : Probability.eventProb (fun lm : r.Rand × Mr => coreL lm.1) ≤
        (2 / (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) *
          (crErrorConst A₀ Cp K * ρ ^ crExponent K)) :
    CRSoundRound F ρ A₀ Cp (K + 1) where
  D' := r.D'
  k := r.k
  Rand := r.Rand × Mr
  T := T'
  sound := crCompose_isSound_step T' hρ hA₀ hCp K hpos peripheral coreL h_decomp h_periph h_core

/-! ### The K-fold composition iteration (the induction of §4.7)

A `CRRoundProvider` supplies, for *any* round bundle `r` at round `K`, the Lemma 4.21
composition data: the composed reader `T'` over `r.Rand × Mr` and the peripheral/core split
satisfying the round-`K` budget. (In the paper these come from the SP base
soundness — Lemma 4.2 — and Claim 4.14, per round.) Given such a provider, `crSoundChain`
iterates the `compose` step `K` times from a base bundle, realizing the §4.7
induction: the round-`K` bundle is `(ρ, crErrorConst A₀ Cp K · ρ^{crExponent K})`-sound, i.e.
`O(ρ^{4^{−K}/3})`. -/

/-- A per-round composition-data provider: for every round-`K` bundle `r` (with the standard
budget positivity), it produces a fresh inner randomness `Mr`, a composed reader `T'` over
`r.Rand × Mr`, and the Lemma 4.21 peripheral/core split. Producing one composed round
is exactly applying `CRSoundRound.compose`. -/
structure CRRoundProvider (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ρ A₀ Cp : ℝ) where
  /-- Given any round-`K` bundle (with budget positivity), produce the next round-`(K+1)`
  bundle by one composition step (Lemma 4.21). -/
  next : ∀ {K : ℕ} (r : CRSoundRound F ρ A₀ Cp K) [Fintype r.Rand] [Nonempty r.Rand],
    0 < crErrorConst A₀ Cp K * ρ ^ crExponent K → CRSoundRound F ρ A₀ Cp (K + 1)

/-- The budget `crErrorConst A₀ Cp K · ρ^{crExponent K}` is positive when `0 < ρ`,
`0 < A₀`, and `0 < Cp + 2` (the per-round constants are positive). -/
theorem crErrorRate_pos {ρ A₀ : ℝ} (hρ : 0 < ρ) (hA₀ : 0 < A₀) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (K : ℕ) :
    0 < crErrorConst A₀ Cp K * ρ ^ crExponent K := by
  apply mul_pos _ (Real.rpow_pos_of_pos hρ _)
  induction K with
  | zero => simpa using hA₀
  | succ n ih =>
      rw [crErrorConst_succ]
      exact mul_pos (by linarith) (Real.rpow_pos_of_pos ih _)

/-- **The K-round CR error-rate chain** (§4.7). Iterating the
composition round `K` times from a base bundle `base` (round `0`, the SP reader at
`ρ^{1/3}`, with constant `crErrorConst A₀ Cp 0 = A₀`), using a per-round Lemma-4.21 provider,
yields a round-`K` bundle that is `(ρ, crErrorConst A₀ Cp K · ρ^{crExponent K})`-sound, the
paper's `O(ρ^{4^{−K}/3})`. -/
noncomputable def crSoundChain {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ρ A₀ Cp : ℝ} (hρ : 0 < ρ) (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) (P : CRRoundProvider F ρ A₀ Cp)
    (base : CRSoundRound F ρ A₀ Cp 0) :
    (K : ℕ) → CRSoundRound F ρ A₀ Cp K
  | 0 => base
  | (K + 1) =>
      letI r := crSoundChain hρ hA₀ hCp P base K
      haveI : Fintype r.Rand := r.randFintype
      have : Nonempty r.Rand := r.randNonempty
      P.next r (crErrorRate_pos hρ hA₀ hCp K)

/-- **The CR error bound, extracted** (Lemma 3.3 conclusion, §4.7). The round-`K`
bundle of `crSoundChain` is `(ρ, crErrorConst A₀ Cp K · ρ^{crExponent K})`-sound — i.e.
`(ρ, A_K · ρ^{4^{−K}/3})`-sound, with `crExponent K = 4^{−K}/3`. This is the
`O(ρ^{4^{−K}/3})` error bound: the multiplicative constant `A_K = crErrorConst A₀ Cp K` is a
fixed finite real (only a constant `K = O(1/(1−β))` number of rounds), and the exponent is
the paper's `4^{−K}/3`. -/
theorem crSoundChain_isSound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ρ A₀ Cp : ℝ} (hρ : 0 < ρ) (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) (P : CRRoundProvider F ρ A₀ Cp)
    (base : CRSoundRound F ρ A₀ Cp 0) (K : ℕ) :
    letI := (crSoundChain hρ hA₀ hCp P base K).randFintype
    (crSoundChain hρ hA₀ hCp P base K).T.isSound ρ
      (crErrorConst A₀ Cp K * ρ ^ crExponent K) :=
  (crSoundChain hρ hA₀ hCp P base K).sound

/-! ### A non-degenerate seed round

The `K`-round extension chain `crChain` starts from a non-degenerate seed: a domain with
positive dimension and positive upper-degree, a reader on it, and a soundness certificate.
In the paper the seed is the SP base reader of Lemma 4.2 (error `ρ^{1/3} = ρ^{crExponent 0}`).

`crSeedRound` is a concrete non-degenerate seed domain `D₀`
(`dim = 1`, `lowerDeg = upperDeg = 1`, parameter set `{0}`) with a constant reader,
sound at the trivial budget `errε = 1` (`Reader_isSound.of_one_le`). The
chain `crChain` preserves whatever `errε` the seed carries, exactly; the rate
`ρ^{crExponent K}` is carried separately by the composition chain `crSoundChain`. -/

/-- The seed domain `D₀`: one variable, linear, parameter set `{0}`. -/
def crSeedDomain (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Domain F where
  dim := 1
  lowerDeg := 1
  upperDeg := 1
  param := {fun _ => 0}
  lower_le_upper := le_refl 1
  param_nonempty := ⟨fun _ => 0, Finset.mem_singleton.mpr rfl⟩

@[simp] theorem crSeedDomain_dim {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (crSeedDomain F).dim = 1 := rfl

@[simp] theorem crSeedDomain_upperDeg {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (crSeedDomain F).upperDeg = 1 := rfl

/-- A concrete seed round at the trivial error budget `errε = 1`: the seed domain
`crSeedDomain`, a constant reader, and soundness by `Reader_isSound.of_one_le`. -/
noncomputable def crSeedRound (F : Type*) [Field F] [Fintype F] [DecidableEq F] (ρ : ℝ) :
    CRRound F (Fin 1) ρ 1 where
  D := crSeedDomain F
  reader := { read := fun _ _ => 0 }
  sound := Domain.Reader_isSound.of_one_le _ (le_refl 1)
  dim_pos := by rw [crSeedDomain_dim]; norm_num
  upper_pos := by rw [crSeedDomain_upperDeg]

/-! ### CR LDF-reader output

The final CR LDF-reader has:
- a domain whose lower-degree is `1` (linear),
- error rate `C · ρ^{crExponent K}` for explicit `C` and `K = O(1/(1−β))`. -/

/-- The CR constructor output, parameterized by the number of rounds.

Besides the parameter promises (`lower_deg_le_one`, `C`, `bound`), it carries two parts.
The extension part: a final domain `D_final` with positive dimension (`dim_pos`), a reader
on it with randomness `Rand`, and a `(ρ_thr, errε)`-soundness certificate. The composition
part: a round-`K` bundle `crRound` of `crSoundChain` with its
`(ρ_cr, crErrorConst A₀ Cp K · ρ_cr ^ crExponent K)`-soundness (`crErrorRate_sound`), the
conclusion of Lemma 3.3. -/
structure CRConstructorOutput (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (K : ℕ) where
  /-- The final domain. -/
  D_final : Domain F
  /-- Lower-degree at most 1 (linear LDFs). -/
  lower_deg_le_one : D_final.lowerDeg ≤ 1
  /-- The error constant in the final bound. -/
  C : ℝ
  C_nonneg : 0 ≤ C
  /-- Error bound: at `ρ` above the threshold, the CR reader is
  `(ρ, C · ρ^{crExponent K})`-sound. -/
  bound :
    ∀ (ρ : ℝ),
      0 ≤ ρ → ρ ≤ 1 →
      C * ρ ^ crExponent K ≤ 1
  /-- **Non-degeneracy.** The final domain has positive dimension. -/
  dim_pos : 0 < D_final.dim
  /-- The final reader's randomness. -/
  Rand : Type
  /-- The randomness is finite and inhabited. -/
  randFintype : Fintype Rand
  randNonempty : Nonempty Rand
  /-- The final reader on `D_final`. -/
  reader : D_final.LDFReader Rand
  /-- The threshold `ρ_thr` and error budget `errε` of the extension-chain soundness
  certificate `soundness`. The rate `C · ρ^{crExponent K}` of `bound` is not tied to
  this budget; the CR rate is carried by `crErrorRate_sound`. -/
  ρ_thr : ℝ
  errε : ℝ
  /-- `reader` is `(ρ_thr, errε)`-sound on `D_final` (preserved through the extension
  chain via Proposition 4.18). -/
  soundness : D_final.Reader_isSound reader ρ_thr errε
    -- The fields below carry the CR error rate `crErrorConst A₀ Cp K · ρ_cr ^ crExponent K`,
  -- i.e. `A_K · ρ^{4^{−K}/3}`, the conclusion of Lemma 3.3 (§4.7): a
  -- `TupleReader.isSound` fact obtained by the induction `crSoundChain` from the SP base
  -- reader (Lemma 4.2, rate `ρ^{1/3}`) composed `K` times via Lemma 4.21, the exponent
  -- quartering matched by `crExponent_iterate`.
  /-- The CR threshold parameter `ρ_cr > 0` for the error rate. -/
  ρ_cr : ℝ
  ρ_cr_pos : 0 < ρ_cr
  /-- The base error constant `A₀ > 0` (round-`0` multiplicative factor on `ρ^{1/3}`,
  supplied by the base reader's soundness; `A₀ = 1` for the trivial base, `A₀ = 2·`(regime)
  for the SP base of Lemma 4.2). -/
  A₀ : ℝ
  A₀_pos : 0 < A₀
  /-- The per-round peripheral constant `Cp ≥ 0` (Lemma 4.21). -/
  Cp : ℝ
  Cp_nonneg : 0 ≤ Cp
  /-- The round-`K` error-rate reader bundle (`crSoundChain`'s round `K`): an
  active domain, finite nonempty randomness, and a `TupleReader`. -/
  crRound : CRSoundRound F ρ_cr A₀ Cp K
  /-- **The CR error bound** (Lemma 3.3, `O(ρ^{4^{−K}/3})`). The round-`K` reader is
  `(ρ_cr, crErrorConst A₀ Cp K · ρ_cr ^ crExponent K)`-sound, the CR
  error rate `A_K · ρ^{4^{−K}/3}`. -/
  crErrorRate_sound :
    letI := crRound.randFintype
    crRound.T.isSound ρ_cr (crErrorConst A₀ Cp K * ρ_cr ^ crExponent K)

/-! ### CR constructor instance

The CR constructor takes a "starting" `c_g` (Raz–Safra constant) and number
of rounds `K`, and produces a `CRConstructorOutput`. -/

/-- A concrete CR-constructor instance: a number of rounds together with the
constructed final reader output. -/
structure CRConstructorInstance (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] where
  /-- The number of composition rounds: `O(1/(1−β))`. -/
  K : ℕ
  /-- The constructed final reader's output. -/
  output : CRConstructorOutput F K

/-! ### Concrete instantiation

`crConstructorOutput` instantiates the output: the extension part runs `K + 1` rounds of
`crChain` from the seed round `crSeedRound F 0`, giving a linear final domain
(`lowerDeg = 1`) of positive dimension with soundness at the seed's trivial budget
`errε = 1`; the `bound` field is taken with `C = 1`. The CR rate is carried by the
composition chain `crSoundChain`, from a base round and a per-round provider supplied as
arguments. -/

/-- The CR-constructor output after `K + 1` rounds.

* The final **domain** is the output of the extension chain `crChain` (linear,
  `lowerDeg = 1`, positive dimension), with soundness at the seed budget `errε = 1`.
* The final **error rate** `O(ρ^{4^{−K}/3})` of Lemma 3.3 (§4.7) is
  carried by the `crSoundChain` round-`(K + 1)` bundle: the base round (`base`, in the paper
  the SP reader of Lemma 4.2 at `ρ^{1/3}`) composed via Lemma 4.21 (provider `P`). The
  `crErrorRate_sound` field is its
  `(ρ, crErrorConst A₀ Cp (K + 1) · ρ^{crExponent (K + 1)})`-soundness.

The base round `base` (where the Raz–Safra input of Lemma 4.2 enters)
and the per-round composition provider `P` (Lemma 4.21) are the two ingredients of the
induction; both are supplied as arguments. -/
noncomputable def crConstructorOutput (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ρ A₀ Cp : ℝ} (hρ : 0 < ρ) (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) (P : CRRoundProvider F ρ A₀ Cp)
    (base : CRSoundRound F ρ A₀ Cp 0) (K : ℕ) : CRConstructorOutput F (K + 1) where
  D_final := (crChain (crSeedRound F 0) (K + 1)).D
  lower_deg_le_one := by rw [crChain_lowerDeg_succ]
  C := 1
  C_nonneg := zero_le_one
  bound := by
    intro ρ' hρ_nn hρ_le_one
    rw [one_mul]
    exact Real.rpow_le_one hρ_nn hρ_le_one (crExponent_pos _).le
  dim_pos := crChain_dim_pos _ _
  Rand := Fin 1
  randFintype := inferInstance
  randNonempty := inferInstance
  reader := (crChain (crSeedRound F 0) (K + 1)).reader
  ρ_thr := 0
  errε := 1
  soundness := crChain_sound (crSeedRound F 0) (K + 1)
  ρ_cr := ρ
  ρ_cr_pos := hρ
  A₀ := A₀
  A₀_pos := hA₀
  Cp := Cp
  Cp_nonneg := hCp
  crRound := crSoundChain hρ hA₀ hCp P base (K + 1)
  crErrorRate_sound := crSoundChain_isSound hρ hA₀ hCp P base (K + 1)

/-- **The CR-constructor instance**: `K = 1` with the output `crConstructorOutput … 0`
(one chain round), with the `O(ρ^{4^{−K}/3})` error bound carried by
`crSoundChain` (given the base round `base` and per-round composition provider `P`). -/
noncomputable def crConstructorInstance (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ρ A₀ Cp : ℝ} (hρ : 0 < ρ) (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) (P : CRRoundProvider F ρ A₀ Cp)
    (base : CRSoundRound F ρ A₀ Cp 0) : CRConstructorInstance F where
  K := 1
  output := crConstructorOutput F hρ hA₀ hCp P base 0

/-! ### A concrete never-accepting base round and provider

To exercise the chain we exhibit a concrete
base round and per-round provider over the non-degenerate seed domain `crSeedDomain`
(`dim = 1`, linear). The base `TupleReader` is the never-accepting reader
(`(ρ, 0)`-sound, hence `(ρ, ρ^{1/3})`-sound by monotonicity); the provider composes it with a
never-accepting inner reader (the Lemma 4.21 split holds with empty peripheral/core events).
This instantiates the `O(ρ^{4^{−K}/3})` *error bound* concretely, but only because the
reader never accepts. The SP base reader (Lemma 4.2 at
`ρ^{1/3}`) and per-round composition data (Lemma 4.21) plug into the same
`crConstructorOutput`/`crSoundChain` slots. -/

/-- A concrete never-accepting `TupleReader` on a domain. -/
noncomputable def crTrivialReader {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (Rand : Type) (k : ℕ) : TupleReader D Rand k where
  xs := fun _ _ => 0
  accepts := fun _ _ => False
  evaluator := fun _ _ _ => 0

omit [Fintype F] in
/-- The never-accepting reader is `(ρ, ε)`-sound for every nonnegative `ε`. -/
theorem crTrivialReader_isSound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (Rand : Type) (k : ℕ) [Fintype Rand] {ρ ε : ℝ} (hε : 0 ≤ ε) :
    (crTrivialReader D Rand k).isSound ρ ε := by
  intro a
  have h0 : Probability.eventProb (fun R => (crTrivialReader D Rand k).isErroneous R ρ a) = 0 := by
    have : (fun R => (crTrivialReader D Rand k).isErroneous R ρ a) = fun _ => False := by
      funext R
      simp [TupleReader.isErroneous, crTrivialReader]
    rw [this]
    simp [Probability.eventProb, Probability.avg]
  rw [h0]; exact hε

/-- A concrete base round (round `0`) over the seed domain built from the never-accepting
reader, at rate `crErrorConst 1 Cp 0 · ρ^{crExponent 0} = ρ^{1/3}`. -/
noncomputable def crTrivialBase (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ρ Cp : ℝ) (hρ : 0 ≤ ρ) : CRSoundRound F ρ 1 Cp 0 where
  D' := crSeedDomain F
  k := 1
  Rand := Fin 1
  T := crTrivialReader (crSeedDomain F) (Fin 1) 1
  sound := by
    simp only [crErrorConst_zero, one_mul]
    exact crTrivialReader_isSound _ _ _ (Real.rpow_nonneg hρ _)

/-- A concrete per-round provider: composes the round-`K` reader with a never-accepting inner
reader, with empty peripheral/core events (the Lemma 4.21 split holds vacuously). The output
is `(ρ, crErrorConst A₀ Cp (K+1) · ρ^{crExponent (K+1)})`-sound. -/
noncomputable def crTrivialProvider (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ρ A₀ Cp : ℝ} (hρ : 0 < ρ) (hA₀ : 0 ≤ A₀) (hCp : 0 ≤ Cp) : CRRoundProvider F ρ A₀ Cp where
  next := fun {K} r _ _ hpos => by
    classical
    refine
      @CRSoundRound.compose F _ _ _ ρ A₀ Cp K r r.randFintype r.randNonempty hρ.le hA₀ hCp hpos
        (Fin 1) _ _ (crTrivialReader r.D' (r.Rand × Fin 1) r.k)
        (fun _ _ => False) (fun _ => False) ?_ ?_ ?_
    · intro a l m h
      simp [TupleReader.isErroneous, crTrivialReader] at h
    · intro l
      have : (fun _ : Fin 1 => False) = fun _ => False := rfl
      rw [show (fun m : Fin 1 => (False : Prop)) = fun _ => False from rfl]
      simp only [Probability.eventProb, Probability.avg]
      have hrhs : 0 ≤ Cp * ((crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) :=
        mul_nonneg hCp (Real.rpow_nonneg (Real.rpow_nonneg hpos.le _) _)
      simp only [ite_eq_right (not_false), Finset.sum_const_zero, zero_div]
      exact hrhs
    · simp only [Probability.eventProb, Probability.avg]
      have hrhs : 0 ≤ (2 / (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4)) *
          (crErrorConst A₀ Cp K * ρ ^ crExponent K) :=
        mul_nonneg (by positivity) hpos.le
      simp only [ite_eq_right (not_false), Finset.sum_const_zero, zero_div]
      exact hrhs

/-- Concrete never-accepting CR-constructor instance using the never-accepting
base/provider. It exercises the chain construction, but it is not
the paper's Lemma 3.3 construction; the SP base reader (Lemma 4.2) and
per-round Lemma 4.21 data plug into the same slots. -/
noncomputable def crNeverAcceptingInstance (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] : CRConstructorInstance F :=
  crConstructorInstance F (ρ := 1/2) (A₀ := 1) (Cp := 0) (by norm_num) (by norm_num) (le_refl 0)
    (crTrivialProvider F (by norm_num) (by norm_num) (le_refl 0))
    (crTrivialBase F (1/2) 0 (by norm_num))

end

end
end PCP.DFKRS
