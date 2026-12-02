import PCP.SlidingScale.Conjectures
import PCP.SlidingScale.AlmostLinear
import Games.FeigeKilian.Matching
import Games.General.Edge
import Games.General.EdgeRepetition
import Games.MRY.NoGo
import Games.Rao.Theorem4
import Games.DinurSteurer.Repetition
import Probability.FDist.Uniform
import Games.FeigeKilian.Orientation
import Games.FeigeKilian.Digit.Counting
import Games.FeigeKilian.Explicit.MGG

/-!
# Approach 6.1: Error Reduction by Parallel Repetition

This module formalizes §6.1 of Moshkovitz, *Sliding Scale Conjectures in PCP* (2019):

> One could prove the Sliding Scale Conjecture by decreasing the error of existing PCP
> verifiers.  Parallel repetition is a natural method for decreasing the error without
> increasing the number of queries.  Suppose that we start with a PCP in projection form.  The
> proof in the repeated PCP consists of all `k`-tuples of symbols of the original proof.  The
> repeated verifier picks independently `k` randomness strings and performs the `k` tests by
> querying two `k`-tuples.  There is vast literature ultimately showing that parallel
> repetition decreases the error from `ε` to roughly `ε^{Ω(k)}` [23, 37, 25, 36, 21, 30, 13].
> However, the size is raised to a power `k`, and hence one typically uses parallel repetition
> only for constant `k`.  If one could save in randomness and perform error reduction to
> polynomially small error while keeping the size polynomial, it would have proved the
> Projection Games Conjecture.  Unfortunately, there are impossibility results for
> randomness-efficient parallel repetition: when the initial PCP has low degree [23] and for
> black box analyses of parallel repetition [32].

## Contents

1. **Parameter accounting** for `Games.ProjectionGame.parallelRepeat`: the
   repeated game is again in projection form with the *coordinatewise* projection
   (`parallelRepeat_proj_eq`, `parallelRepeat_wins_iff`); the alphabets and question sets are
   raised to the power `k` (`card_repeatedQuestionsLeft` and friends); the randomness is
   multiplied by `k` (`randomBits_parallelRepeat`); and the size is raised to the power `k`
   (`questionPairCount_parallelRepeat`, `questionCount_parallelRepeat_le`).

2. **The low-value decay**, `parallelRepetition_lowError`.  The library proves the
   *soundness-gap* form of parallel repetition (`Games.Rao.raoTheorem4_projection`:
   value `≤ 1 - ε` implies repeated value `≤ (1 - ε/2)^{Ω(εn)}`).  That form is vacuous in the
   low-error regime the column is talking about — at `value = ε` small it only gives
   `(1/2)^{Ω(k)}`, never `ε^{Ω(k)}`.  The low-error form follows from the
   Dinur–Steurer collision-value tensor bound and its small-value numerical corollary.

3. **The conditional of the column**: `RandomnessEfficientRepetition` (an error-reduction
   operation on projection Label-Cover instances that reaches arbitrary error `ε` while keeping
   the size polynomial in the original size and `1/ε`) implies the Projection Games Conjecture,
   given an *external* constant-error Label-Cover hardness result to start from
   (`projectionGamesConjecture_of_randomnessEfficientRepetition`).

4. **The impossibility side**: `feigeKilian_value_lower_bound`, a finite form of
   the no-go theorem of Feige–Kilian [23], *Impossibility results for recycling random bits in
   two-prover proof systems*.  It talks directly about a low-degree base game and a
   correlated repetition, rather than treating an arbitrary game-to-game function as a
   repetition operation.

Note on "randomness efficiency": a Label-Cover verifier picks a uniform edge, so its randomness
is `log₂|E| ≤ log₂ (size)`.  "Saving in randomness" and "keeping the size polynomial" are
therefore the same constraint, and the latter is what the definitions below use.
-/

namespace PCP.SlidingScale

noncomputable section

open Games PCP
open Classical

/-! ## 1. Parameter accounting for parallel repetition -/

section Accounting

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **The repeated game is again in projection form**, and the witnessing projection is the
coordinatewise one: `f_{e₁,…,e_k}(a₁,…,a_k) = (f_{e₁}(a₁),…,f_{e_k}(a_k))`.

This is the column's "the repeated verifier … performs the `k` tests by querying two
`k`-tuples": no new constraint shape is introduced, which is why the number of queries stays
at two. -/
theorem parallelRepeat_proj_eq (G : ProjectionGame X Y A B) (k : ℕ) :
    (G.parallelRepeat k).proj = fun xs ys bs i => G.proj (xs i) (ys i) (bs i) :=
  rfl

/-- The repeated verifier accepts exactly when all `k` of the original tests accept. -/
theorem parallelRepeat_wins_iff (G : ProjectionGame X Y A B) (k : ℕ)
    (xs : Fin k → X) (ys : Fin k → Y) (as : Fin k → A) (bs : Fin k → B) :
    (G.parallelRepeat k).wins xs ys as bs ↔ ∀ i, G.wins (xs i) (ys i) (as i) (bs i) := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

/-- **`|X|^k` left questions.**  Reuses
`Games.EdgeUniqueGame.card_parallel_questions_left`, which is stated at the level
of types and so applies verbatim to projection games. -/
theorem card_repeatedQuestionsLeft (X : Type*) [Fintype X] (k : ℕ) :
    Fintype.card (Fin k → X) = Fintype.card X ^ k :=
  EdgeUniqueGame.card_parallel_questions_left k

/-- **`|Y|^k` right questions.** -/
theorem card_repeatedQuestionsRight (Y : Type*) [Fintype Y] (k : ℕ) :
    Fintype.card (Fin k → Y) = Fintype.card Y ^ k :=
  EdgeUniqueGame.card_parallel_questions_right k

/-- **`|Σ|^k` symbols.**  The proof of the repeated PCP "consists of all `k`-tuples of symbols
of the original proof". -/
theorem card_repeatedAlphabet (A : Type*) [Fintype A] (k : ℕ) :
    Fintype.card (Fin k → A) = Fintype.card A ^ k :=
  EdgeUniqueGame.card_parallel_alphabet k

/-- **Size blowup, exact form.**  The number of question pairs — equivalently, the number of
random strings of the repeated verifier — is raised to the power `k`.  This is the column's
"the size is raised to a power `k`". -/
theorem questionPairCount_parallelRepeat (X Y : Type*) [Fintype X] [Fintype Y] (k : ℕ) :
    Fintype.card ((Fin k → X) × (Fin k → Y)) = Fintype.card (X × Y) ^ k := by
  rw [Fintype.card_prod, card_repeatedQuestionsLeft, card_repeatedQuestionsRight,
    Fintype.card_prod, mul_pow]

/-- Number of random bits needed to sample uniformly from a set of `c` elements. -/
def randomBitsOfCard (c : ℕ) : ℝ := Real.log c / Real.log 2

/-- **Randomness accounting: `r ↦ k · r`.**  "The repeated verifier picks independently `k`
randomness strings", so the repeated randomness is exactly `k` times the original. -/
theorem randomBits_parallelRepeat (X Y : Type*) [Fintype X] [Fintype Y] (k : ℕ) :
    randomBitsOfCard (Fintype.card ((Fin k → X) × (Fin k → Y)))
      = (k : ℝ) * randomBitsOfCard (Fintype.card (X × Y)) := by
  rw [questionPairCount_parallelRepeat, randomBitsOfCard, randomBitsOfCard, Nat.cast_pow,
    Real.log_pow]
  ring

/-- The number of proof positions of a projection game with question sets `X`, `Y`: one symbol
per vertex on each side. -/
def questionCount (X Y : Type*) [Fintype X] [Fintype Y] : ℕ := Fintype.card X + Fintype.card Y

/-- **Size blowup, proof-length form.**  The repeated proof has at most `size^k` positions. -/
theorem questionCount_parallelRepeat_le (X Y : Type*) [Fintype X] [Fintype Y] {k : ℕ}
    (hk : k ≠ 0) :
    questionCount (Fin k → X) (Fin k → Y) ≤ questionCount X Y ^ k := by
  rw [questionCount, questionCount, card_repeatedQuestionsLeft, card_repeatedQuestionsRight]
  exact pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk

end Accounting

/-! ## 2. The low-error decay -/

/-- For `0 < ε ≤ 1/16`, the base `2 √ε / (1 + ε)` of the Dinur–Steurer projection-game bound is
at most `ε^{1/4}`.  This is the numerical step of the small-value corollary, at the cutoff used by
`parallelRepetition_lowError`.
-/
theorem dinurSteurer_smallValue_base_le_quarter {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ (1 : ℝ) / 16) :
    2 * Real.sqrt ε / (1 + ε) ≤ ε ^ (1 / 4 : ℝ) := by
  have hsqrt0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have hsqrt_sq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε0.le
  have hsqrt_le : Real.sqrt ε ≤ (1 : ℝ) / 4 := by
    nlinarith
  have hroot_eq : ε ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt ε) := by
    calc
      ε ^ (1 / 4 : ℝ) = ε ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by norm_num
      _ = (ε ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_mul hε0.le]
      _ = (Real.sqrt ε) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow ε]
      _ = Real.sqrt (Real.sqrt ε) := by
        rw [Real.sqrt_eq_rpow (Real.sqrt ε)]
  have hroot0 : 0 ≤ Real.sqrt (Real.sqrt ε) := Real.sqrt_nonneg _
  have hroot_sq : (Real.sqrt (Real.sqrt ε)) ^ 2 = Real.sqrt ε :=
    Real.sq_sqrt hsqrt0
  have hroot_le : Real.sqrt (Real.sqrt ε) ≤ (1 : ℝ) / 2 := by
    nlinarith
  have htwo : 2 * Real.sqrt ε ≤ Real.sqrt (Real.sqrt ε) := by
    have hfactor : 0 ≤ 1 - 2 * Real.sqrt (Real.sqrt ε) := by
      linarith
    have hprod : 0 ≤ Real.sqrt (Real.sqrt ε) *
        (1 - 2 * Real.sqrt (Real.sqrt ε)) :=
      mul_nonneg hroot0 hfactor
    nlinarith
  have hden : 0 < 1 + ε := by linarith
  have hdiv : 2 * Real.sqrt ε / (1 + ε) ≤ 2 * Real.sqrt ε := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.sqrt ε by positivity) hε0.le]
  calc
    2 * Real.sqrt ε / (1 + ε) ≤ 2 * Real.sqrt ε := hdiv
    _ ≤ Real.sqrt (Real.sqrt ε) := htwo
    _ = ε ^ (1 / 4 : ℝ) := hroot_eq.symm

/-- For `0 < ε ≤ 1/16`, `(2 √ε / (1 + ε))^{k/2} ≤ ε^{k/8}`: the base comparison
`dinurSteurer_smallValue_base_le_quarter` raised to the power `k / 2` of the Dinur–Steurer bound.
-/
theorem dinurSteurer_smallValue_power_le {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ (1 : ℝ) / 16) (k : ℕ) :
    (2 * Real.sqrt ε / (1 + ε)) ^ ((k : ℝ) / 2) ≤ ε ^ ((k : ℝ) / 8) := by
  have hden : 0 < 1 + ε := by linarith
  have hbase0 : 0 ≤ 2 * Real.sqrt ε / (1 + ε) := by
    exact div_nonneg (by positivity) hden.le
  have hbase := dinurSteurer_smallValue_base_le_quarter hε0 hε1
  have hpow0 : 0 ≤ (k : ℝ) / 2 := by positivity
  calc
    (2 * Real.sqrt ε / (1 + ε)) ^ ((k : ℝ) / 2) ≤
        (ε ^ (1 / 4 : ℝ)) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow hbase0 hbase hpow0
    _ = ε ^ ((1 / 4 : ℝ) * ((k : ℝ) / 2)) := by
      rw [Real.rpow_mul hε0.le]
    _ = ε ^ ((k : ℝ) / 8) := by
      congr 1
      ring

/-- The Dinur–Steurer scalar function `dinurSteurer_phi` is monotone on `[0, 1]`. -/
theorem dinurSteurer_phi_mono_on_unit_interval {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy1 : y ≤ 1) :
    Games.DinurSteurer.dinurSteurer_phi x ≤ Games.DinurSteurer.dinurSteurer_phi y := by
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hsy0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  have hsx_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
  have hsy_sq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  have hsxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hsy1 : Real.sqrt y ≤ 1 := by
    nlinarith
  have hsx1 : Real.sqrt x ≤ 1 := hsxy.trans hsy1
  have hprod : Real.sqrt x * Real.sqrt y ≤ 1 := by
    calc
      Real.sqrt x * Real.sqrt y ≤ 1 * Real.sqrt y :=
        mul_le_mul_of_nonneg_right hsx1 hsy0
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hsy1 (by norm_num)
      _ = 1 := by ring
  have hfactor : 0 ≤ (Real.sqrt y - Real.sqrt x) *
      (1 - Real.sqrt x * Real.sqrt y) :=
    mul_nonneg (sub_nonneg.mpr hsxy) (sub_nonneg.mpr hprod)
  have hcore : Real.sqrt x * (1 + y) ≤ Real.sqrt y * (1 + x) := by
    have hdiff : 0 ≤ Real.sqrt y * (1 + (Real.sqrt x) ^ 2) -
        Real.sqrt x * (1 + (Real.sqrt y) ^ 2) := by
      rw [show Real.sqrt y * (1 + (Real.sqrt x) ^ 2) -
          Real.sqrt x * (1 + (Real.sqrt y) ^ 2) =
            (Real.sqrt y - Real.sqrt x) *
              (1 - Real.sqrt x * Real.sqrt y) by ring]
      exact hfactor
    nlinarith [hsx_sq, hsy_sq, hdiff]
  have hxden : 0 < 1 + x := by linarith
  have hyden : 0 < 1 + y := by linarith
  apply (div_le_div_iff₀ hxden hyden).2
  have htwice := mul_le_mul_of_nonneg_left hcore (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

/--
**Low-value parallel repetition** for projection games: in the small-value regime, a game of
value at most `ε` has `k`-fold repeated value at most `ε^{Ω(k)}`.

This is the form quoted by the column ("parallel repetition decreases the error from `ε` to
roughly `ε^{Ω(k)}`"), with the explicit exponent `α = 1/8` and the cutoff `ε ≤ 1/16`.  The
soundness-gap theorem `Games.Rao.raoTheorem4_projection` has the form
`value ≤ 1 - ε → (G.parallelRepeat n).value ≤ (1 - ε/2)^(α ε n)`; instantiating it at a small
value `ε` means taking its gap parameter close to `1`, which yields only a bound of the shape
`2^{-Ω(k)}` — exponential in `k` but with a base bounded away from `ε`.  Passing to the
low-value regime requires the Dinur–Steurer multiplicative-relaxation theorem (or the
small-value theorem of Braverman–Garg).  Dinur–Steurer's projection-game bound is
`(2 * sqrt ε / (1 + ε))^(k/2)`, from which an `ε^(Ω(k))` corollary follows only after an explicit
small-value cutoff; a statement for all `0 < ε < 1` would be stronger than that theorem.  The
proof applies the Dinur–Steurer collision-value repetition theorem in the range `ε ≤ 1/16`.
-/
theorem parallelRepetition_lowError :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B],
        ∀ (G : ProjectionGame X Y A B) {ε : ℝ} (k : ℕ),
          0 < ε → ε ≤ (1 : ℝ) / 16 → G.value ≤ ε →
            (G.parallelRepeat k).value ≤ ε ^ (α * (k : ℝ)) := by
  refine ⟨(1 : ℝ) / 8, by norm_num, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G ε k hε0 hεsmall hval
  have hXY : Nonempty (X × Y) := by
    by_contra h
    let : IsEmpty (X × Y) := not_nonempty_iff.mp h
    have hzero : (∑ z : X × Y, G.q.p z) = 0 := by simp
    have hone := G.q.mass_one
    rw [hzero] at hone
    norm_num at hone
  have hX : Nonempty X := by
    rcases hXY with ⟨⟨x, y⟩⟩
    exact ⟨x⟩
  have hY : Nonempty Y := by
    rcases hXY with ⟨⟨x, y⟩⟩
    exact ⟨y⟩
  let : Nonempty X := hX
  let : Nonempty Y := hY
  have hC : Games.DinurSteurer.collisionValueSq G ≤ ε :=
    le_trans (Games.DinurSteurer.collisionValueSq_le_value G) hval
  have hC0 : 0 ≤ Games.DinurSteurer.collisionValueSq G :=
    le_trans (sq_nonneg G.value)
      (Games.DinurSteurer.value_sq_le_collisionValueSq G)
  have hphiC0 : 0 ≤ Games.DinurSteurer.dinurSteurer_phi
      (Games.DinurSteurer.collisionValueSq G) := by
    unfold Games.DinurSteurer.dinurSteurer_phi
    positivity
  have hphi : Games.DinurSteurer.dinurSteurer_phi
      (Games.DinurSteurer.collisionValueSq G) ≤
      Games.DinurSteurer.dinurSteurer_phi ε :=
    dinurSteurer_phi_mono_on_unit_interval hC0 hC (by linarith)
  have hpow := Games.DinurSteurer.dinurSteurer_collisionValueSq_parallelRepeat_le_phi_pow G k
  have hsq :
      (G.parallelRepeat k).value ^ 2 ≤
        (Real.sqrt (Games.DinurSteurer.dinurSteurer_phi
          (Games.DinurSteurer.collisionValueSq G) ^ k)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact (Games.DinurSteurer.value_sq_le_collisionValueSq
      (G.parallelRepeat k)).trans hpow
  have hv0 : 0 ≤ (G.parallelRepeat k).value :=
    ProjectionGame.value_nonneg _
  have hv_sqrt :
      (G.parallelRepeat k).value ≤
        Real.sqrt (Games.DinurSteurer.dinurSteurer_phi
          (Games.DinurSteurer.collisionValueSq G) ^ k) :=
    (sq_le_sq₀ hv0 (Real.sqrt_nonneg _)).mp hsq
  have hsqrt :
      Real.sqrt (Games.DinurSteurer.dinurSteurer_phi
          (Games.DinurSteurer.collisionValueSq G) ^ k) =
        Games.DinurSteurer.dinurSteurer_phi
          (Games.DinurSteurer.collisionValueSq G) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    rw [← Real.rpow_mul hphiC0]
    congr 1
    ring
  have hpowr :
      Games.DinurSteurer.dinurSteurer_phi
          (Games.DinurSteurer.collisionValueSq G) ^ ((k : ℝ) / 2) ≤
        Games.DinurSteurer.dinurSteurer_phi ε ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow hphiC0 hphi (by positivity)
  have hnum := dinurSteurer_smallValue_power_le hε0 hεsmall k
  calc
    (G.parallelRepeat k).value ≤
        Real.sqrt (Games.DinurSteurer.dinurSteurer_phi
          (Games.DinurSteurer.collisionValueSq G) ^ k) := hv_sqrt
    _ = Games.DinurSteurer.dinurSteurer_phi
          (Games.DinurSteurer.collisionValueSq G) ^ ((k : ℝ) / 2) := hsqrt
    _ ≤ Games.DinurSteurer.dinurSteurer_phi ε ^ ((k : ℝ) / 2) := hpowr
    _ ≤ ε ^ ((k : ℝ) / 8) := hnum
    _ = ε ^ ((1 / 8 : ℝ) * (k : ℝ)) := by
      congr 1
      ring

/-- The real-analytic content of "how many repetitions are needed to reach error `τ`": for a
base `ε ∈ (0,1)`, the exponent `t` must be at least `log τ / log ε`. -/
theorem rpow_le_of_log_div_log_le {ε τ t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ)
    (h : Real.log τ / Real.log ε ≤ t) : ε ^ t ≤ τ := by
  have hlog : Real.log ε < 0 := Real.log_neg hε0 hε1
  have ht : t * Real.log ε ≤ Real.log τ := (div_le_iff_of_neg hlog).mp h
  calc ε ^ t = Real.exp (Real.log ε * t) := Real.rpow_def_of_pos hε0 t
    _ ≤ Real.exp (Real.log τ) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_comm]
        exact ht
    _ = τ := Real.exp_log hτ0

/--
**The small-value tradeoff of §6.1, in one statement.**  For every `k`, `k`-fold parallel
repetition simultaneously

* reduces the error polynomially, from `ε` to `ε^{α k}`, and
* raises the size (the number of verifier random strings) to the power `k`.

Hence a *constant* `k` keeps the size polynomial but only reduces the error by a constant
power — which is why, as the column says, "one typically uses parallel repetition only for
constant `k`".
-/
theorem constantRepetition_error_and_size :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B],
        ∀ (G : ProjectionGame X Y A B) {ε : ℝ} (k : ℕ),
          0 < ε → ε ≤ (1 : ℝ) / 16 → G.value ≤ ε →
            (G.parallelRepeat k).value ≤ ε ^ (α * (k : ℝ)) ∧
              Fintype.card ((Fin k → X) × (Fin k → Y)) = Fintype.card (X × Y) ^ k := by
  obtain ⟨α, hα, H⟩ := parallelRepetition_lowError
  refine ⟨α, hα, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G ε k hε0 hεsmall hval
  exact ⟨H G k hε0 hεsmall hval, questionPairCount_parallelRepeat X Y k⟩

/--
**Reaching a target error `τ`.**  To push the value of the repeated game below `τ` it suffices
to repeat `k ≥ log τ / (α log ε)` times.  Combined with
`questionPairCount_parallelRepeat`, the resulting instance has size `N^k`: reaching
polynomially small `τ ≈ 1/N` needs `k ≈ log N` and hence quasi-polynomial size, which is
exactly the obstruction §6.1 describes.
-/
theorem repetitions_for_target_error :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B],
        ∀ (G : ProjectionGame X Y A B) {ε τ : ℝ} (k : ℕ),
          0 < ε → ε ≤ (1 : ℝ) / 16 → 0 < τ → G.value ≤ ε →
            Real.log τ / Real.log ε ≤ α * (k : ℝ) →
              (G.parallelRepeat k).value ≤ τ := by
  obtain ⟨α, hα, H⟩ := parallelRepetition_lowError
  refine ⟨α, hα, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G ε τ k hε0 hεsmall hτ0 hval hk
  have hε1 : ε < 1 := by linarith
  exact (H G k hε0 hεsmall hval).trans (rpow_le_of_log_div_log_le hε0 hε1 hτ0 hk)

/-! ## 3. Randomness-efficient error reduction implies the Projection Games Conjecture -/

/--
A **size-efficient error-reduction operation** on projection Label-Cover instances satisfying
the domain predicate `Dom`.

Given an instance with a *constant* gap (perfect completeness versus value `1 - eps1`) and a
target error `ε`, it produces an instance with perfect completeness and value at most `ε`,
whose size is polynomial in the original size and in `1/ε`, and whose alphabets are
`poly(1/ε)`.

Since a Label-Cover verifier's randomness is `log₂|E| ≤ log₂(size)`, "keeping the size
polynomial" is precisely the column's "saving in randomness".  Parallel repetition *is* such an
operation except for the size clause: by `questionPairCount_parallelRepeat` its size is
`N^{Θ(log(1/ε))}`, not `poly(N, 1/ε)`.

This structure is a *hypothesis* of the conditional theorems below, i.e. the approach being
surveyed; it is not claimed to exist.
-/
structure SizeEfficientErrorReduction (Dom : BundledProjectionGame → Prop) (eps1 : ℝ) where
  /-- The error-reduction operation: an instance and a target error in, an instance out. -/
  reduce : BundledProjectionGame → ℝ → BundledProjectionGame
  /-- **Completeness** is preserved. -/
  perfect : ∀ (G : BundledProjectionGame) (ε : ℝ), Dom G → 0 < ε → ε < 1 →
    G.Perfect → (reduce G ε).Perfect
  /-- **Soundness** is amplified from the constant `1 - eps1` down to the target `ε`. -/
  sound : ∀ (G : BundledProjectionGame) (ε : ℝ), Dom G → 0 < ε → ε < 1 →
    G.No (1 - eps1) → (reduce G ε).No ε
  /-- Leading constant of the size bound. -/
  sizeC : ℝ
  /-- The leading constant is positive. -/
  sizeC_pos : 0 < sizeC
  /-- Exponent of the original size in the size bound. -/
  sizeP : ℝ
  /-- The size exponent is nonnegative. -/
  sizeP_nonneg : 0 ≤ sizeP
  /-- Exponent of `1/ε` in the size bound. -/
  sizeQ : ℝ
  /-- The `1/ε` exponent is nonnegative. -/
  sizeQ_nonneg : 0 ≤ sizeQ
  /-- **The size stays polynomial** in the original size and in `1/ε`.  Phrasing the bound
  against an arbitrary upper bound `N` for the input size builds in monotonicity, which is what
  a reduction from a size-stratified problem needs. -/
  size_le : ∀ (G : BundledProjectionGame) (ε : ℝ) (N : ℕ), Dom G → 0 < ε → ε < 1 →
    G.size ≤ N → ((reduce G ε).size : ℝ) ≤ sizeC * (N : ℝ) ^ sizeP * inverseErrorScale ε ^ sizeQ
  /-- Leading constant of the alphabet bound. -/
  alphC : ℝ
  /-- The alphabet constant is positive. -/
  alphC_pos : 0 < alphC
  /-- Exponent of `1/ε` in the alphabet bound. -/
  alphP : ℝ
  /-- The alphabet exponent is nonnegative. -/
  alphP_nonneg : 0 ≤ alphP
  /-- **The left alphabet stays `poly(1/ε)`**. -/
  leftAlphabet_le : ∀ (G : BundledProjectionGame) (ε : ℝ), Dom G → 0 < ε → ε < 1 →
    ((reduce G ε).sX : ℝ) ≤ alphC * inverseErrorScale ε ^ alphP
  /-- **The right alphabet stays `poly(1/ε)`**. -/
  rightAlphabet_le : ∀ (G : BundledProjectionGame) (ε : ℝ), Dom G → 0 < ε → ε < 1 →
    ((reduce G ε).sY : ℝ) ≤ alphC * inverseErrorScale ε ^ alphP

/-- Randomness-efficient error reduction starting from the fixed constant gap `1 - eps1`. -/
def RandomnessEfficientRepetitionAt (eps1 : ℝ) : Prop :=
  Nonempty (SizeEfficientErrorReduction (fun _ => True) eps1)

/--
**"If one could save in randomness and perform error reduction to polynomially small error
while keeping the size polynomial"** — the hypothesis of the column's conditional.
-/
def RandomnessEfficientRepetition : Prop :=
  ∃ eps1 : ℝ, 0 < eps1 ∧ eps1 < 1 ∧ RandomnessEfficientRepetitionAt eps1

/-! ### Polynomial-scale bookkeeping -/

/-- `1/ε ≥ 0` on the meaningful range. -/
theorem inverseErrorScale_nonneg {ε : ℝ} (h0 : 0 < ε) : 0 ≤ inverseErrorScale ε := by
  rw [inverseErrorScale]
  positivity

/-- A nonnegative power of a polynomially bounded nonnegative function is polynomially
bounded. -/
theorem PolyInN.rpow {f : ℕ → ℝ} (hf : PolyInN f) (hf0 : ∀ n, 0 ≤ f n) {q : ℝ} (hq : 0 ≤ q) :
    PolyInN fun n => f n ^ q := by
  obtain ⟨C, p, hC, hp, hbound⟩ := hf
  refine ⟨C ^ q, p * q, Real.rpow_pos_of_pos hC q, mul_nonneg hp hq, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc f n ^ q ≤ (C * (n : ℝ) ^ p) ^ q := Real.rpow_le_rpow (hf0 n) (hbound n hn) hq
    _ = C ^ q * ((n : ℝ) ^ p) ^ q :=
        Real.mul_rpow hC.le (Real.rpow_nonneg hn0 p)
    _ = C ^ q * (n : ℝ) ^ (p * q) := by rw [← Real.rpow_mul hn0]

/-- A product of polynomially bounded functions, the second nonnegative, is polynomially
bounded. -/
theorem PolyInN.mul {f g : ℕ → ℝ} (hf : PolyInN f) (hg : PolyInN g)
    (hg0 : ∀ n, 0 ≤ g n) : PolyInN fun n => f n * g n := by
  obtain ⟨C₁, p₁, hC₁, hp₁, hb₁⟩ := hf
  obtain ⟨C₂, p₂, hC₂, hp₂, hb₂⟩ := hg
  refine ⟨C₁ * C₂, p₁ + p₂, mul_pos hC₁ hC₂, add_nonneg hp₁ hp₂, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  calc f n * g n ≤ (C₁ * (n : ℝ) ^ p₁) * (C₂ * (n : ℝ) ^ p₂) :=
        mul_le_mul (hb₁ n hn) (hb₂ n hn) (hg0 n)
          (mul_nonneg hC₁.le (Real.rpow_nonneg hn0.le p₁))
    _ = C₁ * C₂ * (n : ℝ) ^ (p₁ + p₂) := by
        rw [Real.rpow_add hn0]
        ring

/-- Scaling by a positive constant preserves polynomial boundedness. -/
theorem PolyInN.const_mul_pos {f : ℕ → ℝ} (hf : PolyInN f) {c : ℝ} (hc : 0 < c) :
    PolyInN fun n => c * f n := by
  obtain ⟨C, p, hC, hp, hbound⟩ := hf
  refine ⟨c * C, p, mul_pos hc hC, hp, fun n hn => ?_⟩
  calc c * f n ≤ c * (C * (n : ℝ) ^ p) := by
        exact mul_le_mul_of_nonneg_left (hbound n hn) hc.le
    _ = c * C * (n : ℝ) ^ p := by ring

/-- Rounding up preserves polynomial boundedness. -/
theorem PolyInN.ceil {f : ℕ → ℝ} (hf : PolyInN f) (hf0 : ∀ n, 0 ≤ f n) :
    PolyInN fun n => ((⌈f n⌉₊ : ℕ) : ℝ) := by
  obtain ⟨C, p, hC, hp, hbound⟩ := hf
  refine ⟨C + 1, p, by linarith, hp, fun n hn => ?_⟩
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ p := by
    refine Real.one_le_rpow ?_ hp
    have : (1 : ℕ) ≤ n := le_trans (by norm_num) hn
    exact_mod_cast this
  have hceil : ((⌈f n⌉₊ : ℕ) : ℝ) ≤ f n + 1 := (Nat.ceil_lt_add_one (hf0 n)).le
  nlinarith [hbound n hn]

/-- `ε₀(n) = 1/n` is an inverse-polynomial error floor. -/
theorem polyLowerBoundInN_one_div_n : PolyLowerBoundInN fun n => 1 / (n : ℝ) := by
  refine ⟨1, 1, one_pos, zero_le_one, fun n _ => ?_⟩
  rw [Real.rpow_one, one_mul]

/-- If the error never drops below `1/n`, then `1/ε` is polynomially bounded in `n`. -/
theorem polyInN_inverseErrorScale {eps : ℕ → ℝ} (hpos : ∀ n, 0 < eps n)
    (hge : ∀ n : ℕ, 1 / (n : ℝ) ≤ eps n) : PolyInN fun n => inverseErrorScale (eps n) := by
  refine ⟨1, 1, one_pos, zero_le_one, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  simp only [inverseErrorScale, Real.rpow_one, one_mul]
  rw [div_le_iff₀ (hpos n)]
  have h := (div_le_iff₀ hn0).mp (hge n)
  linarith [mul_comm (eps n) ((n : ℝ))]

/-! ### The composed reduction -/

variable {P : SizedPromiseProblem} {eps1 : ℝ}

/--
The composite reduction: apply the external constant-error Label-Cover hardness result, then
apply the hypothesised error-reduction operation with target error `eps n`.
-/
def composeErrorReduction (Op : SizeEfficientErrorReduction (fun _ => True) eps1)
    (R₀ : LabelCoverReduction P fun _ => 1 - eps1) (eps : ℕ → ℝ)
    (hpos : ∀ n, 0 < eps n) (hlt : ∀ n, eps n < 1) : LabelCoverReduction P eps where
  reduce := fun {n} x => Op.reduce (R₀.reduce x) (eps n)
  completeness := fun n x hx =>
    Op.perfect _ _ trivial (hpos n) (hlt n) (R₀.completeness n x hx)
  soundness := fun n x hx => Op.sound _ _ trivial (hpos n) (hlt n) (R₀.soundness n x hx)
  sizeBound := fun n =>
    ⌈Op.sizeC * (R₀.sizeBound n : ℝ) ^ Op.sizeP * inverseErrorScale (eps n) ^ Op.sizeQ⌉₊
  size_le := fun n x => by
    refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
    exact Op.size_le _ _ _ trivial (hpos n) (hlt n) (R₀.size_le n x)
  alphabetBound := fun n => ⌈Op.alphC * inverseErrorScale (eps n) ^ Op.alphP⌉₊
  leftAlphabet_le := fun n x => by
    refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
    exact Op.leftAlphabet_le _ _ trivial (hpos n) (hlt n)
  rightAlphabet_le := fun n x => by
    refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
    exact Op.rightAlphabet_le _ _ trivial (hpos n) (hlt n)

/-- The composite reduction has `poly(1/ε)` alphabets. -/
theorem composeErrorReduction_hasPolyAlphabet
    (Op : SizeEfficientErrorReduction (fun _ => True) eps1)
    (R₀ : LabelCoverReduction P fun _ => 1 - eps1) (eps : ℕ → ℝ)
    (hpos : ∀ n, 0 < eps n) (hlt : ∀ n, eps n < 1) :
    (composeErrorReduction Op R₀ eps hpos hlt).HasPolyAlphabet := by
  refine ⟨Op.alphC + 1, Op.alphP, by linarith [Op.alphC_pos], Op.alphP_nonneg, ?_⟩
  intro n _ h0 h1
  have hpow : (1 : ℝ) ≤ inverseErrorScale (eps n) ^ Op.alphP :=
    one_le_inverseErrorScale_rpow h0 h1 Op.alphP_nonneg
  have hnn : (0 : ℝ) ≤ Op.alphC * inverseErrorScale (eps n) ^ Op.alphP := by
    nlinarith [Op.alphC_pos]
  have hceil : ((⌈Op.alphC * inverseErrorScale (eps n) ^ Op.alphP⌉₊ : ℕ) : ℝ)
      ≤ Op.alphC * inverseErrorScale (eps n) ^ Op.alphP + 1 :=
    (Nat.ceil_lt_add_one hnn).le
  show ((⌈Op.alphC * inverseErrorScale (eps n) ^ Op.alphP⌉₊ : ℕ) : ℝ) ≤ _
  nlinarith

/-- The composite reduction has polynomial size, given that the base reduction does and that
the error is at least inverse-polynomial. -/
theorem composeErrorReduction_hasPolySize
    (Op : SizeEfficientErrorReduction (fun _ => True) eps1)
    (R₀ : LabelCoverReduction P fun _ => 1 - eps1) (eps : ℕ → ℝ)
    (hpos : ∀ n, 0 < eps n) (hlt : ∀ n, eps n < 1)
    (hR₀ : R₀.HasPolySize) (hEps : PolyInN fun n => inverseErrorScale (eps n)) :
    (composeErrorReduction Op R₀ eps hpos hlt).HasPolySize := by
  have h1 : PolyInN fun n => (R₀.sizeBound n : ℝ) ^ Op.sizeP :=
    hR₀.rpow (fun n => Nat.cast_nonneg _) Op.sizeP_nonneg
  have h2 : PolyInN fun n => inverseErrorScale (eps n) ^ Op.sizeQ :=
    hEps.rpow (fun n => inverseErrorScale_nonneg (hpos n)) Op.sizeQ_nonneg
  have h3 : PolyInN fun n =>
      (R₀.sizeBound n : ℝ) ^ Op.sizeP * inverseErrorScale (eps n) ^ Op.sizeQ :=
    h1.mul h2 fun n => Real.rpow_nonneg (inverseErrorScale_nonneg (hpos n)) _
  have h4 : PolyInN fun n =>
      Op.sizeC * ((R₀.sizeBound n : ℝ) ^ Op.sizeP * inverseErrorScale (eps n) ^ Op.sizeQ) :=
    h3.const_mul_pos Op.sizeC_pos
  have h5 : PolyInN fun n =>
      Op.sizeC * (R₀.sizeBound n : ℝ) ^ Op.sizeP * inverseErrorScale (eps n) ^ Op.sizeQ := by
    simpa [mul_assoc] using h4
  refine h5.ceil fun n => ?_
  have hb1 : (0 : ℝ) ≤ (R₀.sizeBound n : ℝ) ^ Op.sizeP :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb2 : (0 : ℝ) ≤ inverseErrorScale (eps n) ^ Op.sizeQ :=
    Real.rpow_nonneg (inverseErrorScale_nonneg (hpos n)) _
  exact mul_nonneg (mul_nonneg Op.sizeC_pos.le hb1) hb2

/--
**The column's conditional.**

> If one could save in randomness and perform error reduction to polynomially small error while
> keeping the size polynomial, it would have proved the Projection Games Conjecture.

Two hypotheses:

* `hER`, the error-reduction operation.  This is the *approach* being surveyed, so it is
  correctly a hypothesis of a conditional theorem, exactly as the column states it.
* `R₀` together with `hR₀`, an **external** constant-error Label-Cover hardness result: a
  gap-preserving reduction to projection Label-Cover with perfect completeness, soundness
  `1 - eps1` for a fixed constant `eps1`, and polynomial size.  This is the PCP theorem in
  Label-Cover form, used here as an external input (compare `PCP.EncodedLabelCover.Projection`).

The error floor produced is `ε₀(n) = 1/(n+2)`, inverse-polynomial and strictly
below one at every input size, so the range of admissible schedules is nonempty.
-/
theorem projectionGamesConjecture_of_randomnessEfficientRepetition
    (hER : RandomnessEfficientRepetitionAt eps1)
    (R₀ : LabelCoverReduction P fun _ => 1 - eps1) (hR₀ : R₀.HasPolySize) :
    ProjectionGamesConjecture P := by
  obtain ⟨Op⟩ := hER
  refine ⟨floorError, inversePolyInN_floorError, floorError_lt_one, ?_⟩
  intro eps hpos hlt hge
  exact ⟨composeErrorReduction Op R₀ eps hpos hlt,
    composeErrorReduction_hasPolyAlphabet Op R₀ eps hpos hlt,
    composeErrorReduction_hasPolySize Op R₀ eps hpos hlt hR₀
      (by
        refine ⟨2, 1, by norm_num, zero_le_one, ?_⟩
        intro n hn
        rw [Real.rpow_one]
        exact inverseErrorScale_le_two_mul hge n hn)⟩

/-- The same conditional, with the constant gap `eps1` quantified existentially on both sides:
the external base hardness is supplied at whatever constant gap the error-reduction operation
starts from. -/
theorem projectionGamesConjecture_of_randomnessEfficientRepetition'
    (hER : RandomnessEfficientRepetition)
    (base : ∀ e : ℝ, 0 < e → e < 1 →
      ∃ R₀ : LabelCoverReduction P fun _ => 1 - e, R₀.HasPolySize) :
    ProjectionGamesConjecture P := by
  obtain ⟨e, he0, he1, hER⟩ := hER
  obtain ⟨R₀, hR₀⟩ := base e he0 he1
  exact projectionGamesConjecture_of_randomnessEfficientRepetition hER R₀ hR₀

/-! ## 4. The Feige–Kilian impossibility theorem -/

/-!
Feige–Kilian's theorem is an assertion about a *particular class of games*, not about an
arbitrary function `G ↦ reduce G ε`.  If `G` has `n` question pairs, is `η`-soft, and has degree
at most `d`, then every correlated repetition `H` of `k` copies whose verifier uses at most
`c log₂ n` random bits has

`val(H) ≥ (2d)^(-(2c/η + 1) * (2c/η))`.

The definitions below retain the question set, the coordinatewise embedding into the base game,
and the randomness bound.  The statement is not phrased in terms of
`SizeEfficientErrorReduction`: that structure allows `reduce` to inspect `G.Perfect` and return
unrelated games, so a no-go statement about it would be false.

Terminology for the proof.  A *seed* is a random string `r : E'` of the repeated verifier, and
`source r i : E` is the base edge it queries in coordinate `i`.  A *seed carrier* is a finite set
of seeds (the event conditioned on so far).  The proof processes the coordinates in order; in
each round the current carrier is split, according to the base edge in the current coordinate,
into a *core* (won by one strategy), its *border*, and a *matching* in the remainder, and the
seeds whose edge is in the core or in the fiber of a matching edge survive to the next round.
The recursion over rounds is the *common-seed tree* (`repeatedSeedGoodTailFrom`).  An update is
*endpoint-local* when each prover can compute it from its own question alone, which is what makes
the resulting strategies legitimate prover strategies.
-/

section FeigeKilian

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The number of question pairs in an explicitly edge-sampled game. -/
def edgeQuestionPairCount (_G : EdgeGame X Y A B E) : ℕ := Fintype.card E

/-- Number of support edges incident to a left question. -/
noncomputable def edgeLeftQuestionDegree (G : EdgeGame X Y A B E) (x : X) : ℕ :=
  G.leftDegreeOn Finset.univ x

/-- Number of support edges incident to a right question. -/
noncomputable def edgeRightQuestionDegree (G : EdgeGame X Y A B E) (y : Y) : ℕ :=
  G.rightDegreeOn Finset.univ y

/-- Feige–Kilian's bounded-degree condition on the visible question graph. -/
def questionDegreeAtMost (G : EdgeGame X Y A B E) (d : ℕ) : Prop :=
  (∀ x, edgeLeftQuestionDegree G x ≤ d) ∧ ∀ y, edgeRightQuestionDegree G y ≤ d

/-- A game is `η`-soft when every set of fewer than `n^η` support question pairs is
simultaneously won by some deterministic pair of prover strategies.  Equivalently, every hard
core has size at least `n^η`. -/
noncomputable def edgeGameSoft (G : EdgeGame X Y A B E) (η : ℝ) : Prop := by
  classical
  exact ∀ S : Finset E, (S.card : ℝ) < (Fintype.card E : ℝ) ^ η →
    ∃ σ : Strategy X Y A B, ∀ e ∈ S,
      G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))

/-- **Softness of the Feige–Kilian orientation game.**  If `H` is `d`-regular on `n` vertices with
`d ≥ 4`, every vertex set of size at most `n / d` has edge expansion at least `k`, and
`1 < |darts|^η` with `d² ⌊|darts|^η⌋ < n`, then `orientationGame H k` is `η`-soft.  The floor
appears because `edgeGameSoft` counts darts, while the degree condition of the graph lemma is
stated in terms of the number of vertices. -/
theorem feigeKilian_orientationGame_edgeGameSoft_of_floor
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [LinearOrder V] [DecidableEq V] [Nonempty H.Dart]
    (η : ℝ) (n d k : ℕ) (hcard : Fintype.card V = n)
    (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hd : 4 ≤ d)
    (hthreshold : 1 < (Fintype.card H.Dart : ℝ) ^ η)
    (hdegree : d ^ 2 * Nat.floor ((Fintype.card H.Dart : ℝ) ^ η) < n)
    (hexpand : ∀ Q : Finset V, Q.card ≤ Fintype.card V / d →
      Games.FeigeKilian.edgeExpansionAtLeast H d k Q) :
    edgeGameSoft (Games.FeigeKilian.orientationGame H k) η := by
  let r : ℝ := (Fintype.card H.Dart : ℝ) ^ η
  have ht : 0 < Nat.floor r := by
    exact (Nat.floor_pos).2 (by simpa [r] using hthreshold.le)
  have hscale :=
    Games.FeigeKilian.feigeKilian_orientation_y_soft_of_degree_sq
      H n d (Nat.floor r) k hcard hreg hk hd ht (by simpa [r] using hdegree) hexpand
  obtain ⟨oA, _hoA, _hfeedA, hcarrier⟩ := hscale ∅ (by simp)
  unfold edgeGameSoft
  intro S hS
  have hScard : S.card ≤ Nat.floor r := by
    apply Nat.le_floor
    exact (by simpa [r] using hS.le)
  obtain ⟨o, _ho, _hagree, hwin⟩ := hcarrier S hScard
  refine ⟨(fun x => o x, fun y => o y), ?_⟩
  intro e he
  simpa [Games.FeigeKilian.orientationGame,
    Games.EdgeGame.wins] using hwin e he

/-- The finite form of Feige–Kilian's Lemma 15: if every vertex set of size at most `m` has edge
expansion at least `k` and `7 ⌊|darts|^η⌋ < 2m`, the orientation game is `η`-soft.  Unlike
`feigeKilian_orientationGame_edgeGameSoft_of_floor`, the expansion cutoff `m` is a free parameter
rather than `n / d`. -/
theorem feigeKilian_orientationGame_edgeGameSoft_of_expansion_range
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [LinearOrder V] [DecidableEq V] [Nonempty H.Dart]
    (η : ℝ) (d k m : ℕ) (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hthreshold : 1 < (Fintype.card H.Dart : ℝ) ^ η)
    (hsize : 7 * Nat.floor ((Fintype.card H.Dart : ℝ) ^ η) < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m →
      Games.FeigeKilian.edgeExpansionAtLeast H d k Q) :
    edgeGameSoft (Games.FeigeKilian.orientationGame H k) η := by
  let r : ℝ := (Fintype.card H.Dart : ℝ) ^ η
  have ht : 0 < Nat.floor r := by
    exact (Nat.floor_pos).2 (by simpa [r] using hthreshold.le)
  have hsize4 : 4 * Nat.floor r < 2 * m := by
    have hsize' : 7 * Nat.floor r < 2 * m := by
      simpa [r] using hsize
    omega
  have hscale :=
    Games.FeigeKilian.feigeKilian_orientation_y_soft_extension
      H d k m 0 (Nat.floor r) hreg hk (by simpa using hsize4) hexpand ∅ (by simp)
  obtain ⟨oA, _hoA, _hfeedA, hcarrier⟩ := hscale
  unfold edgeGameSoft
  intro S hS
  have hScard : S.card ≤ Nat.floor r := by
    apply Nat.le_floor
    exact (by simpa [r] using hS.le)
  obtain ⟨o, _ho, _hagree, hwin⟩ := hcarrier S hScard
  refine ⟨(fun x => o x, fun y => o y), ?_⟩
  intro e he
  simpa [Games.FeigeKilian.orientationGame,
    Games.EdgeGame.wins] using hwin e he

/-- The digitized orientation game of Section 5.3, in which outgoing darts are replaced by digit
lists computed at each endpoint, is `η`-soft under the hypotheses of
`feigeKilian_orientationGame_edgeGameSoft_of_floor`. -/
theorem feigeKilian_digitOrientationGame_edgeGameSoft_of_floor
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [LinearOrder V] [DecidableEq V] [Nonempty H.Dart]
    (η : ℝ) (n d k q ell h : ℕ) (hcard : Fintype.card V = n)
    (hreg : H.IsRegularOfDegree d)
    (hd : 4 ≤ d)
    (hthreshold : 1 < (Fintype.card H.Dart : ℝ) ^ η)
    (hdegree : d ^ 2 * Nat.floor ((Fintype.card H.Dart : ℝ) ^ η) < n)
    (hexpand : ∀ Q : Finset V, Q.card ≤ Fintype.card V / d →
      Games.FeigeKilian.edgeExpansionAtLeast H d k Q)
    (hhalf : 2 * h = ell)
    (codeLeft codeRight : H.Dart → Fin ell → Fin q) :
    edgeGameSoft
      (Games.FeigeKilian.digitOrientationGame H q ell h k codeLeft codeRight) η := by
  let r : ℝ := (Fintype.card H.Dart : ℝ) ^ η
  have ht : 0 < Nat.floor r := by
    exact (Nat.floor_pos).2 (by simpa [r] using hthreshold.le)
  have hsizeN :=
    Games.FeigeKilian.feigeKilian_degree_sq_range_slack
      n d (Nat.floor r) hd ht (by simpa [r] using hdegree)
  have hstep : ∀ Q : Finset V, Q.Nonempty → Q.card ≤ Fintype.card V / d →
      ∃ v, Games.FeigeKilian.orientationBoundaryStep H d k Q v := by
    intro Q hQ hQcard
    exact Games.FeigeKilian.feigeKilian_exists_boundary_step_of_expansion H d k Q hQ
      (hexpand Q hQcard)
  unfold edgeGameSoft
  intro S hS
  have hScard : S.card ≤ Nat.floor r := by
    apply Nat.le_floor
    exact (by simpa [r] using hS.le)
  have h2t : 2 * Nat.floor r ≤ Fintype.card V / d := by
    have hsizeN' : 3 * Nat.floor r + 4 * Nat.floor r <
        2 * (Fintype.card V / d) := by
      simpa [hcard] using hsizeN
    omega
  have hSsize : 2 * S.card ≤ Fintype.card V / d := by
    exact (Nat.mul_le_mul_left 2 hScard).trans h2t
  obtain ⟨σ, hσ⟩ :=
    Games.FeigeKilian.feigeKilian_digit_orientation_perfect_strategy_on_dart_subset
      H d k (Fintype.card V / d) q ell h hreg hstep hhalf S hSsize codeLeft codeRight
  exact ⟨σ, by
    intro e he
    change (Games.FeigeKilian.digitOrientationGame
      H q ell h k codeLeft codeRight).wins e
      (σ.1 e.fst) (σ.2 e.snd)
    exact hσ e he⟩

/-- Softness of the orientation game from the `YSoftExtension` property at a scale
`t ≥ ⌊|darts|^η⌋`.  `YSoftExtension` is stated for sets of ordered vertex pairs, while
`edgeGameSoft` quantifies over sets of darts; a set of darts is sent to its sets of right
endpoints and of ordered pairs, which are no larger, and the strategy obtained there wins every
dart of the original set. -/
theorem feigeKilian_orientationGame_edgeGameSoft_of_y_soft_extension
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [Nonempty H.Dart]
    (η : ℝ) (k t : ℕ)
    (hfloor : Nat.floor ((Fintype.card H.Dart : ℝ) ^ η) ≤ t)
    (hysoft : Games.FeigeKilian.YSoftExtension
      (Games.FeigeKilian.orientationGameSupport H)
      (Games.FeigeKilian.orientationPairAccept H k) t) :
    edgeGameSoft (Games.FeigeKilian.orientationGame H k) η := by
  unfold edgeGameSoft
  intro S hS
  have hScard : S.card ≤ Nat.floor ((Fintype.card H.Dart : ℝ) ^ η) := by
    apply Nat.le_floor
    exact hS.le
  have hSt : S.card ≤ t := hScard.trans hfloor
  let C_Y : Finset V := S.image (fun e : H.Dart => e.snd)
  let C : Finset (V × V) := S.image (fun e : H.Dart => (e.fst, e.snd))
  have hCY : C_Y.card ≤ t := by
    simpa [C_Y] using (Finset.card_image_le.trans hSt)
  have hC : C.card ≤ t := by
    simpa [C] using (Finset.card_image_le.trans hSt)
  have hCsub : C ⊆ Games.FeigeKilian.orientationGameSupport H := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  obtain ⟨f, hf⟩ := hysoft C_Y hCY
  obtain ⟨σ, _hagree, hwin⟩ := hf C hCsub hC
  refine ⟨σ, ?_⟩
  intro e he
  have hp : (e.fst, e.snd) ∈ C := by
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  have hpwin := hwin (e.fst, e.snd) hp
  simpa [Games.FeigeKilian.orientationGame,
    Games.EdgeGame.wins,
    Games.FeigeKilian.orientationWins,
    Games.FeigeKilian.orientationPairAccept] using hpwin

/-- The orientation game (`k = 29`) on the lift of the Margulis–Gabber–Galil (MGG) graph,
`PCP.DinurReingold.MGGLift.liftGraph`, is `η`-soft for `m ≥ 13` whenever `⌊|darts|^η⌋ ≤ m`. -/
theorem mgg_orientationGame_edgeGameSoft_of_linear_budget
    (m : ℕ) [NeZero m] (hm : 13 ≤ m) (η : ℝ)
    (hfloor :
      Nat.floor
        ((Fintype.card
          (Games.FeigeKilian.regularGraphToSimpleGraph
            (PCP.DinurReingold.MGGLift.liftGraph (m := m))).Dart : ℝ) ^ η) ≤ m) :
    letI : Nonempty
      (Games.FeigeKilian.regularGraphToSimpleGraph
        (PCP.DinurReingold.MGGLift.liftGraph (m := m))).Dart :=
      Games.FeigeKilian.mgg_orientation_dart_nonempty m
    edgeGameSoft
      (Games.FeigeKilian.orientationGame
        (Games.FeigeKilian.regularGraphToSimpleGraph
          (PCP.DinurReingold.MGGLift.liftGraph (m := m))) 29) η := by
  let : Nonempty
      (Games.FeigeKilian.regularGraphToSimpleGraph
        (PCP.DinurReingold.MGGLift.liftGraph (m := m))).Dart :=
    Games.FeigeKilian.mgg_orientation_dart_nonempty m
  apply feigeKilian_orientationGame_edgeGameSoft_of_y_soft_extension
    (H := Games.FeigeKilian.regularGraphToSimpleGraph
      (PCP.DinurReingold.MGGLift.liftGraph (m := m))) (η := η) (k := 29) (t := m) hfloor
  exact Games.FeigeKilian.mgg_orientation_game_y_soft_of_linear_budget m hm

/-- For `m ≥ 40`, the MGG orientation game is `1/3`-soft: it has `40 m²` darts, and
`(40 m²)^{1/3} ≤ m`. -/
theorem mgg_orientationGame_edgeGameSoft_of_one_third
    (m : ℕ) [NeZero m] (hm : 40 ≤ m) :
    letI : Nonempty
      (Games.FeigeKilian.regularGraphToSimpleGraph
        (PCP.DinurReingold.MGGLift.liftGraph (m := m))).Dart :=
      Games.FeigeKilian.mgg_orientation_dart_nonempty m
    edgeGameSoft
      (Games.FeigeKilian.orientationGame
        (Games.FeigeKilian.regularGraphToSimpleGraph
          (PCP.DinurReingold.MGGLift.liftGraph (m := m))) 29) (1 / 3 : ℝ) := by
  let : Nonempty
      (Games.FeigeKilian.regularGraphToSimpleGraph
        (PCP.DinurReingold.MGGLift.liftGraph (m := m))).Dart :=
    Games.FeigeKilian.mgg_orientation_dart_nonempty m
  have hcard :
      Fintype.card
        (Games.FeigeKilian.regularGraphToSimpleGraph
          (PCP.DinurReingold.MGGLift.liftGraph (m := m))).Dart =
        40 * m ^ 2 := by
    exact Games.FeigeKilian.mgg_orientation_dart_card m (by omega)
  have hfloor :
      Nat.floor
        ((Fintype.card
          (Games.FeigeKilian.regularGraphToSimpleGraph
            (PCP.DinurReingold.MGGLift.liftGraph (m := m))).Dart : ℝ) ^ (1 / 3 : ℝ)) ≤ m := by
    rw [hcard]
    have hm0 : 0 ≤ (m : ℝ) := by positivity
    have hbase : (40 * (m : ℝ) ^ 2 : ℝ) ≤ (m : ℝ) ^ 3 := by
      have hmR : (40 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hpow :
        (40 * (m : ℝ) ^ 2 : ℝ) ^ (1 / 3 : ℝ) ≤
          ((m : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    have hroot : ((m : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
      norm_num
    apply Nat.floor_le_of_le
    norm_num [Nat.cast_mul, Nat.cast_pow]
    rw [hroot] at hpow
    exact hpow
  exact mgg_orientationGame_edgeGameSoft_of_linear_budget m (by omega) (1 / 3 : ℝ) hfloor

/-- If `G` is `η`-soft and `1 < |E|^η`, every support edge has some accepting pair of answers.
This is the local satisfiability input used by the matching strategy step in
`Games.FeigeKilian.Matching`. -/
theorem edgeGameSoft.edgeLocallySatisfiable
    (G : EdgeGame X Y A B E) {η : ℝ}
    (hsoft : edgeGameSoft G η)
    (hcardη : 1 < (Fintype.card E : ℝ) ^ η) :
    G.EdgeLocallySatisfiable := by
  intro e
  have hsmall : (({e} : Finset E).card : ℝ) < (Fintype.card E : ℝ) ^ η := by
    simpa using hcardη
  obtain ⟨σ, hσ⟩ := hsoft {e} hsmall
  exact ⟨σ.1 (G.left e), σ.2 (G.right e), hσ e (by simp)⟩

/-- The randomness cost of an explicitly edge-sampled game, measured in base-2 bits. -/
def edgeRandomBits (G : EdgeGame X Y A B E) : ℝ :=
  randomBitsOfCard (edgeQuestionPairCount G)

/-- The random-bit budget in the Feige–Kilian theorem: at most `c log₂ n` bits for `n` base
question pairs. -/
def EdgeGame.RepeatedEdgeGame.randomBitsAtMost
    {G : EdgeGame X Y A B E}
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E') (c : ℝ) : Prop :=
  edgeRandomBits R.H ≤ c * edgeRandomBits G

/-- The random-bit budget bounds the cardinality of the repeated verifier's explicit seed
carrier.  This is the numerical input used in Feige–Kilian's count of possible
`n^(eta/2)`-fold seed restrictions. -/
theorem repeatedEdge_seedCard_le_pow
    {G : EdgeGame X Y A B E} [Nonempty E]
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E') {c : ℝ}
    (hbits : EdgeGame.RepeatedEdgeGame.randomBitsAtMost R c) :
    (Fintype.card E' : ℝ) ≤ (Fintype.card E : ℝ) ^ c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbits' :
      Real.log (Fintype.card E') / Real.log 2 ≤
        c * (Real.log (Fintype.card E) / Real.log 2) := by
    simpa [EdgeGame.RepeatedEdgeGame.randomBitsAtMost, edgeRandomBits,
      edgeQuestionPairCount, randomBitsOfCard] using hbits
  have hlog : Real.log (Fintype.card E') ≤ c * Real.log (Fintype.card E) := by
    have h := (div_le_iff₀ hlog2).mp hbits'
    calc
      Real.log (Fintype.card E') ≤
          c * (Real.log (Fintype.card E) / Real.log 2) * Real.log 2 := h
      _ = c * Real.log (Fintype.card E) := by
        field_simp
  have hEpos : (0 : ℝ) < Fintype.card E := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty E)
  have hE'pos : (0 : ℝ) < Fintype.card E' := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty E')
  calc
    (Fintype.card E' : ℝ) = Real.exp (Real.log (Fintype.card E')) :=
      (Real.exp_log hE'pos).symm
    _ ≤ Real.exp (Real.log (Fintype.card E) * c) := by
      apply Real.exp_le_exp.mpr
      simpa [mul_comm] using hlog
    _ = (Fintype.card E : ℝ) ^ c := by
      rw [Real.rpow_def_of_pos hEpos]

/-- **Feige–Kilian epoch bound under the random-bit budget.**  Let `G` have left and right degrees
at most `d`, let every set of at most `q` edges be won by one strategy, where
`⌈|E|^{η/2}⌉ (2d)^K ≤ q`, and let the correlated repetition `R` use at most `c log₂ |E|` random
bits, with `|E'| < α^K`.  Then there are disjoint core and matching edge sets for every epoch
state such that each state of `Games.EdgeGame.feigeKilian_epochStates` has at least a `1/(dα)`
fraction of its seeds in its matching or terminal event, there are no states after
`⌈2c/η⌉ + 1` epochs, and the terminal events of these epochs together contain at least a
`(1/(dα))^{⌈2c/η⌉+1}` fraction of all seeds.  The seeds are the elements of `E'`, and `R.source`
maps a seed to its base edge in each coordinate. -/
theorem feigeKilian_repeatedEdge_terminal_bound_of_random_bits
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E') (i : Fin k)
    {d q K : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (Finset.univ : Finset E) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (Finset.univ : Finset E) y ≤ d)
    {α : ℝ} (halpha : 1 < α)
    (hcarrier : (Fintype.card E' : ℝ) < α ^ K)
    {η c : ℝ} (hN : 1 < (Fintype.card E : ℝ)) (hη : 0 < η)
    (hbits : EdgeGame.RepeatedEdgeGame.randomBitsAtMost R c)
    (hqfactor : Nat.ceil ((Fintype.card E : ℝ) ^ (η / 2)) * (2 * d) ^ K ≤ q)
    (hsoft : ∀ U : Finset E, U.card ≤ q →
      ∃ σ : Strategy X Y A B, ∀ e ∈ U,
        G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
    (hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hq : 0 ≤ 1 - 1 / ((d : ℝ) * α)) :
    ∃ (aSets mSets : (Finset E' × Fin k) → Fin k → Finset E),
      (∀ state j, Disjoint ((aSets state) j) ((mSets state) j)) ∧
      (∀ t state,
        state ∈ Games.EdgeGame.feigeKilian_epochStates
            (Finset.univ : Finset E') i R.source aSets mSets t →
        1 / ((d : ℝ) * α) * (∑ _ ∈ state.1, (1 : ℝ)) ≤
          (∑ _ ∈ Games.EdgeGame.feigeKilian_matchingBeforeFailure state.1 R.source
              (aSets state) (mSets state) state.2, (1 : ℝ)) +
            ∑ _ ∈ Games.EdgeGame.feigeKilian_terminalAEvent
                state.1 R.source (aSets state) state.2,
              (1 : ℝ)) ∧
      Games.EdgeGame.feigeKilian_epochStates
          (Finset.univ : Finset E') i R.source aSets mSets
          (Nat.ceil (2 * c / η) + 1) = ∅ ∧
      (1 / ((d : ℝ) * α)) ^ (Nat.ceil (2 * c / η) + 1) *
          (Fintype.card E' : ℝ) ≤
          ∑ t ∈ Finset.range (Nat.ceil (2 * c / η) + 1),
          ∑ state ∈ Games.EdgeGame.feigeKilian_epochStates
              (Finset.univ : Finset E') i R.source aSets mSets t,
            ∑ _ ∈ Games.EdgeGame.feigeKilian_terminalAEvent
                state.1 R.source (aSets state) state.2,
              (1 : ℝ) := by
  have hseed := repeatedEdge_seedCard_le_pow R hbits
  have hseed' : ((Finset.univ : Finset E').card : ℝ) ≤
      (Fintype.card E : ℝ) ^ c := by
    simpa using hseed
  have hcarrier' : ((Finset.univ : Finset E').card : ℝ) < α ^ K := by
    simpa using hcarrier
  have h := Games.EdgeGame.feigeKilian_exists_stateIndexed_unit_terminal_bound_of_real_seed_budget
    (G := G) (carrier := (Finset.univ : Finset E')) (i := i) (roundPair := R.source)
    hd hleft hright halpha hcarrier' hN hη hseed' hqfactor hsoft hlocal hq
  simpa using h

open scoped BigOperators
open Probability

/-- The base-incidence support seen at one coordinate of a finite current seed carrier. -/
noncomputable def repeatedSeedSupport {E E' : Type*} [DecidableEq E]
    (R : Finset E') (source : E' → E) : Finset E :=
  R.image source

/-- The seed fiber over one base incidence at one repeated-game coordinate. -/
noncomputable def repeatedSeedFiber {E E' : Type*} [DecidableEq E]
    (R : Finset E') (source : E' → E) (e : E) : Finset E' :=
  R.filter (fun r => source r = e)

/-- Feige–Kilian's conditional probability of a base incidence under the current seed carrier. -/
noncomputable def repeatedSeedMass {E E' : Type*} [DecidableEq E]
    (R : Finset E') (source : E' → E) (e : E) : ℝ :=
  ((repeatedSeedFiber R source e).card : ℝ) / (R.card : ℝ)

/-- The current seed carrier restricted to a selected base-incidence set at one coordinate. -/
noncomputable def repeatedSeedRestriction {E E' : Type*} [DecidableEq E]
    {k : ℕ} (R : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (T : Finset E) : Finset E' :=
  R.filter (fun r => source r i ∈ T)

/-- The left prover's endpoint-local update of a common seed carrier. -/
noncomputable def repeatedSeedLeftUpdate {X Y A B E E' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (R : Finset E')
    (source : E' → Fin k → E) (i : Fin k) (T : Finset E) (x : X) : Finset E' :=
  if _ : ∃ e ∈ T, G.left e = x then repeatedSeedRestriction R source i T else ∅

/-- The right prover's endpoint-local update of a common seed carrier. -/
noncomputable def repeatedSeedRightUpdate {X Y A B E E' : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (R : Finset E')
    (source : E' → Fin k → E) (i : Fin k) (T : Finset E) (y : Y) : Finset E' :=
  if _ : ∃ e ∈ T, G.right e = y then repeatedSeedRestriction R source i T else ∅

theorem repeatedSeedLeftUpdate_eq_restriction_of_mem
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype E] [DecidableEq E] {k : ℕ} (G : EdgeGame X Y A B E) (R : Finset E')
    (source : E' → Fin k → E) (i : Fin k) (T : Finset E)
    {e : E} (he : e ∈ T) :
    repeatedSeedLeftUpdate G R source i T (G.left e) =
      repeatedSeedRestriction R source i T := by
  unfold repeatedSeedLeftUpdate
  rw [dite_eq_left ⟨e, he, rfl⟩]

theorem repeatedSeedRightUpdate_eq_restriction_of_mem
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype E] [DecidableEq E] {k : ℕ} (G : EdgeGame X Y A B E) (R : Finset E')
    (source : E' → Fin k → E) (i : Fin k) (T : Finset E)
    {e : E} (he : e ∈ T) :
    repeatedSeedRightUpdate G R source i T (G.right e) =
      repeatedSeedRestriction R source i T := by
  unfold repeatedSeedRightUpdate
  rw [dite_eq_left ⟨e, he, rfl⟩]

/-- The two endpoint-local updates agree on a currently selected edge. -/
theorem repeatedSeed_updates_agree_on_selected_edge
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype E] [DecidableEq E] {k : ℕ} (G : EdgeGame X Y A B E) (R : Finset E')
    (source : E' → Fin k → E) (i : Fin k) (T : Finset E)
    {r : E'} {e : E} (hr : r ∈ R) (hsource : source r i = e) (he : e ∈ T) :
    r ∈ repeatedSeedLeftUpdate G R source i T (G.left e) ∧
      r ∈ repeatedSeedRightUpdate G R source i T (G.right e) ∧
      r ∈ repeatedSeedRestriction R source i T := by
  have hleft := repeatedSeedLeftUpdate_eq_restriction_of_mem G R source i T he
  have hright := repeatedSeedRightUpdate_eq_restriction_of_mem G R source i T he
  have hrestrict : r ∈ repeatedSeedRestriction R source i T := by
    simp [repeatedSeedRestriction, hr, hsource, he]
  exact ⟨hleft ▸ hrestrict, hright ▸ hrestrict, hrestrict⟩

theorem repeatedSeedMass_nonneg {E E' : Type*} [DecidableEq E]
    (R : Finset E') (source : E' → E) (e : E) :
    0 ≤ repeatedSeedMass R source e := by
  unfold repeatedSeedMass
  positivity

theorem repeatedSeedMass_ge_min {E E' : Type*} [DecidableEq E]
    (R : Finset E') (source : E' → E) (hR : R.Nonempty) (e : E)
    (he : e ∈ repeatedSeedSupport R source) :
    1 / (R.card : ℝ) ≤ repeatedSeedMass R source e := by
  classical
  unfold repeatedSeedMass
  have hcard : 0 < (R.card : ℝ) := by
    exact_mod_cast hR.card_pos
  have hfilter : 0 < (repeatedSeedFiber R source e).card := by
    obtain ⟨r, hr, hsource⟩ := Finset.mem_image.mp he
    have hmem : r ∈ repeatedSeedFiber R source e := by
      simp [repeatedSeedFiber, hr, hsource]
    exact Finset.card_pos.mpr ⟨r, hmem⟩
  have hfilter' : (1 : ℝ) ≤ ((repeatedSeedFiber R source e).card : ℝ) := by
    exact_mod_cast hfilter
  rw [div_le_div_iff_of_pos_right hcard]
  exact hfilter'

theorem repeatedSeedMass_sum_eq_one {E E' : Type*} [DecidableEq E]
    (R : Finset E') (source : E' → E) (hR : R.Nonempty) :
    ∑ e ∈ repeatedSeedSupport R source, repeatedSeedMass R source e = 1 := by
  classical
  have hcard : R.card =
      ∑ e ∈ repeatedSeedSupport R source,
        (repeatedSeedFiber R source e).card := by
    simpa [repeatedSeedFiber, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using
      (Finset.card_eq_sum_card_fiberwise
        (f := source) (s := R) (t := repeatedSeedSupport R source)
        (by
          intro r hr
          exact Finset.mem_image.mpr ⟨r, hr, rfl⟩))
  unfold repeatedSeedMass
  have hcardR : (R.card : ℝ) =
      ∑ e ∈ repeatedSeedSupport R source,
        ((repeatedSeedFiber R source e).card : ℝ) := by
    exact_mod_cast hcard
  have hden : (R.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hR.card_pos)
  calc
    ∑ e ∈ repeatedSeedSupport R source,
        ((repeatedSeedFiber R source e).card : ℝ) / (R.card : ℝ) =
      (∑ e ∈ repeatedSeedSupport R source,
        ((repeatedSeedFiber R source e).card : ℝ)) / (R.card : ℝ) := by
          rw [← Finset.sum_div]
    _ = (R.card : ℝ) / (R.card : ℝ) := by rw [hcardR]
    _ = 1 := by field_simp

/-- The finite Lemma 7 partition instantiated with the conditional mass of one repeated-game
coordinate.  It connects seed fibers to the bounded-degree edge theorem; the
initial high-mass set `A₀` is a parameter. -/
theorem exists_repeatedSeed_good_partition
    [DecidableEq E]
    (G : EdgeGame X Y A B E) (R : Finset E') (source : E' → E)
    (hR : R.Nonempty) {d : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (repeatedSeedSupport R source) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (repeatedSeedSupport R source) y ≤ d)
    {α : ℝ} (halpha : 1 < α) (A₀ : Finset E)
    (hA₀ : A₀ ⊆ repeatedSeedSupport R source)
    (r : ℕ) (hbudget : (R.card : ℝ) < α ^ r) :
    ∃ A B C, A₀ ⊆ A ∧ A ⊆ repeatedSeedSupport R source ∧
      A.card ≤ A₀.card * (2 * d) ^ r ∧
      B = EdgeGame.edgeBoundary G (repeatedSeedSupport R source) A ∧
      C = EdgeGame.edgeRemainder G (repeatedSeedSupport R source) A ∧
      EdgeGame.matchingWeight (repeatedSeedMass R source) (B ∪ C) ≤
        α * EdgeGame.matchingWeight (repeatedSeedMass R source) C := by
  classical
  have hweight : ∀ e ∈ repeatedSeedSupport R source,
      0 ≤ repeatedSeedMass R source e := by
    intro e he
    exact repeatedSeedMass_nonneg R source e
  have hmin : ∀ e ∈ repeatedSeedSupport R source,
      1 / (R.card : ℝ) ≤ repeatedSeedMass R source e := by
    intro e he
    exact repeatedSeedMass_ge_min R source hR e he
  have htotal :
      EdgeGame.matchingWeight (repeatedSeedMass R source)
        (repeatedSeedSupport R source) = 1 := by
    unfold EdgeGame.matchingWeight
    exact repeatedSeedMass_sum_eq_one R source hR
  have houtside :
      EdgeGame.matchingWeight (repeatedSeedMass R source)
        (repeatedSeedSupport R source \ A₀) ≤ 1 := by
    calc
      EdgeGame.matchingWeight (repeatedSeedMass R source)
          (repeatedSeedSupport R source \ A₀) ≤
          EdgeGame.matchingWeight (repeatedSeedMass R source)
            (repeatedSeedSupport R source) := by
        unfold EdgeGame.matchingWeight
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
          (by
            intro e he _hne
            exact hweight e he)
      _ = 1 := htotal
  have hdiff :
      repeatedSeedSupport R source \ A₀ =
        @sdiff (Finset E) (@Finset.instSDiff E
          (fun a b => Classical.propDecidable (a = b)))
          (repeatedSeedSupport R source) A₀ := by
    ext e
    simp
  have houtside' :
      EdgeGame.matchingWeight (repeatedSeedMass R source)
        (@sdiff (Finset E) (@Finset.instSDiff E
          (fun a b => Classical.propDecidable (a = b)))
          (repeatedSeedSupport R source) A₀) ≤ 1 := by
    simpa [hdiff] using houtside
  have hcardRpos : 0 < (R.card : ℝ) := by
    exact_mod_cast hR.card_pos
  have hbudget' : (1 : ℝ) < (1 / (R.card : ℝ)) * α ^ r := by
    have hquot : (1 : ℝ) < α ^ r / (R.card : ℝ) := by
      apply (lt_div_iff₀ hcardRpos).2
      simpa using hbudget
    simpa [div_eq_mul_inv, mul_comm] using hquot
  obtain ⟨A, B, C, hA₀A, hAS, hAcard, hB, hC, hgood⟩ :=
    EdgeGame.exists_good_partition_of_mass (β := 1) (μ := 1 / (R.card : ℝ))
      G (repeatedSeedSupport R source) hd hleft hright (repeatedSeedMass R source) halpha
      hweight hmin A₀ hA₀ (by norm_num) r houtside' hbudget'
  have hunion : B ∪ C =
      @Max.max (Finset E) (@Finset.instMax E
        (fun a b => Classical.propDecidable (a = b))) B C := by
    ext e
    simp
  have hgood' :
      EdgeGame.matchingWeight (repeatedSeedMass R source) (B ∪ C) ≤
        α * EdgeGame.matchingWeight (repeatedSeedMass R source) C := by
    simpa [hunion] using hgood
  exact ⟨A, B, C, hA₀A, hAS, hAcard, hB, hC, hgood'⟩

/-- Feige–Kilian [23], Lemma 7 for a conditioned repeated-game coordinate.  The initial set is
chosen by finite maximum mass, so the later small-mass conclusion is not based on an arbitrary
subset of the support. -/
theorem exists_repeatedSeed_top_partition
    [DecidableEq E]
    (G : EdgeGame X Y A B E) (R : Finset E') (source : E' → E)
    (hR : R.Nonempty) {d : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (repeatedSeedSupport R source) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (repeatedSeedSupport R source) y ≤ d)
    {α : ℝ} (halpha : 1 < α) {q r : ℕ}
    (hq : q ≤ (repeatedSeedSupport R source).card)
    (hbudget : (R.card : ℝ) < α ^ r) :
    ∃ A₀ A B C,
      A₀ ⊆ repeatedSeedSupport R source ∧ A₀.card = q ∧
      (∀ e ∈ A₀, ∀ e' ∈ repeatedSeedSupport R source \ A₀,
        repeatedSeedMass R source e' ≤ repeatedSeedMass R source e) ∧
      A₀ ⊆ A ∧ A ⊆ repeatedSeedSupport R source ∧
      A.card ≤ q * (2 * d) ^ r ∧
      B = EdgeGame.edgeBoundary G (repeatedSeedSupport R source) A ∧
      C = EdgeGame.edgeRemainder G (repeatedSeedSupport R source) A ∧
      EdgeGame.matchingWeight (repeatedSeedMass R source) (B ∪ C) ≤
        α * EdgeGame.matchingWeight (repeatedSeedMass R source) C := by
  classical
  obtain ⟨A₀, hA₀, hA₀card, htop⟩ :=
    EdgeGame.exists_top_weight_subset (repeatedSeedSupport R source)
      (repeatedSeedMass R source) hq
  obtain ⟨A, B, C, hA₀A, hAS, hAcard, hB, hC, hgood⟩ :=
    exists_repeatedSeed_good_partition G R source hR hd hleft hright halpha A₀ hA₀ r hbudget
  have hdiff :
      repeatedSeedSupport R source \ A₀ =
        @sdiff (Finset E) (@Finset.instSDiff E
          (fun a b => Classical.propDecidable (a = b)))
          (repeatedSeedSupport R source) A₀ := by
    ext e
    simp
  have htop' :
      ∀ e ∈ A₀, ∀ e' ∈ repeatedSeedSupport R source \ A₀,
        repeatedSeedMass R source e' ≤ repeatedSeedMass R source e := by
    simpa [hdiff] using htop
  exact ⟨A₀, A, B, C, hA₀, hA₀card, htop', hA₀A, hAS,
    by simpa [hA₀card] using hAcard, hB, hC, hgood⟩

/-- Feige–Kilian [23], Section 3, finite Lemma 10 for a conditioned repeated-game coordinate.  The
top set is retained explicitly, as are the number of non-small-border expansions and the paper's
two terminal alternatives.  The `α` ratio is not used to bound the expansion count; that count is
charged to the disjoint border mass, which is the finite argument behind `α = 1 + o(1)`.
-/
theorem exists_repeatedSeed_lemma10_partition
    [DecidableEq E]
    (G : EdgeGame X Y A B E) (R : Finset E') (source : E' → E)
    (hR : R.Nonempty) {d : ℕ} (hd : 0 < d)
    (hleft : ∀ x, G.leftDegreeOn (repeatedSeedSupport R source) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (repeatedSeedSupport R source) y ≤ d)
    {α δ : ℝ} (hδ : 0 < δ) {q K : ℕ}
    (hq : q ≤ (repeatedSeedSupport R source).card)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * δ) :
    ∃ (A₀ A B C : Finset E) (r : ℕ),
      A₀ ⊆ repeatedSeedSupport R source ∧ A₀.card = q ∧
      (∀ e ∈ A₀, ∀ e' ∈ repeatedSeedSupport R source \ A₀,
        repeatedSeedMass R source e' ≤ repeatedSeedMass R source e) ∧
      A₀ ⊆ A ∧ A ⊆ repeatedSeedSupport R source ∧
      A.card ≤ q * (2 * d) ^ K ∧ r ≤ K ∧
      ((r : ℝ) * δ ≤
        EdgeGame.matchingWeight (repeatedSeedMass R source) (A \ A₀)) ∧
      B = EdgeGame.edgeBoundary G (repeatedSeedSupport R source) A ∧
      C = EdgeGame.edgeRemainder G (repeatedSeedSupport R source) A ∧
      (EdgeGame.matchingWeight (repeatedSeedMass R source) (B ∪ C) ≤
          α * EdgeGame.matchingWeight (repeatedSeedMass R source) C ∨
        EdgeGame.matchingWeight (repeatedSeedMass R source) B < δ) := by
  classical
  obtain ⟨A₀, hA₀, hA₀card, htop⟩ :=
    EdgeGame.exists_top_weight_subset (repeatedSeedSupport R source)
      (repeatedSeedMass R source) hq
  have hweight : ∀ e ∈ repeatedSeedSupport R source,
      0 ≤ repeatedSeedMass R source e := by
    intro e he
    exact repeatedSeedMass_nonneg R source e
  have htotal :
      EdgeGame.matchingWeight (repeatedSeedMass R source)
        (repeatedSeedSupport R source) = 1 := by
    unfold EdgeGame.matchingWeight
    exact repeatedSeedMass_sum_eq_one R source hR
  obtain ⟨A, B, C, r, hA₀A, hAS, hAcard, hr, hcharge, hB, hC, hcase⟩ :=
    EdgeGame.exists_partition_of_mass_or_small_boundary (α := α) (δ := δ) (K := K) G
      (repeatedSeedSupport R source) hd hleft hright
      (repeatedSeedMass R source) hweight htotal.le A₀ hA₀ hδ hK
  have hdiff :
      repeatedSeedSupport R source \ A₀ =
        @sdiff (Finset E) (@Finset.instSDiff E
          (fun a b => Classical.propDecidable (a = b)))
          (repeatedSeedSupport R source) A₀ := by
    ext e
    simp
  have htop' :
      ∀ e ∈ A₀, ∀ e' ∈ repeatedSeedSupport R source \ A₀,
        repeatedSeedMass R source e' ≤ repeatedSeedMass R source e := by
    simpa [hdiff] using htop
  have hAcard' : A.card ≤ q * (2 * d) ^ K := by
    simpa [hA₀card] using hAcard
  have hdiffA :
      A \ A₀ =
        @sdiff (Finset E) (@Finset.instSDiff E
          (fun a b => Classical.propDecidable (a = b))) A A₀ := by
    ext e
    simp
  have hcharge' :
      ((r : ℝ) * δ ≤
        EdgeGame.matchingWeight (repeatedSeedMass R source) (A \ A₀)) := by
    simpa [hdiffA] using hcharge
  have hunion :
      B ∪ C = @Max.max (Finset E) (@Finset.instMax E
        (fun a b => Classical.propDecidable (a = b))) B C := by
    ext e
    simp
  have hcase' :
      EdgeGame.matchingWeight (repeatedSeedMass R source) (B ∪ C) ≤
          α * EdgeGame.matchingWeight (repeatedSeedMass R source) C ∨
        EdgeGame.matchingWeight (repeatedSeedMass R source) B < δ := by
    simpa [hunion] using hcase
  exact ⟨A₀, A, B, C, r, hA₀, hA₀card, htop', hA₀A, hAS, hAcard', hr,
    hcharge', hB, hC, hcase'⟩

/-- The finite data used by one Feige–Kilian round.  The strategy is kept together with the
core, border, remainder, and matching carriers because the endpoint-local update must select
between the core strategy and the matching strategy from the prover's own question. -/
structure RepeatedSeedStepData (X Y A B E : Type*)
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] where
  core : Finset E
  border : Finset E
  remainder : Finset E
  matching : Finset E
  strategy : Strategy X Y A B

/-- The carrier update for the left prover.  A core question retains the core fiber; a matching
question retains the single matching incidence identified by that endpoint. -/
noncomputable def repeatedSeedLeftBranchUpdate
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E']
    [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E) (x : X) : Finset E' :=
  if _ : ∃ e ∈ s.core, G.left e = x then
    T.filter (fun h => source h i ∈ s.core)
  else if _ : ∃ e ∈ s.matching, G.left e = x then
    T.filter (fun h => source h i ∈ s.matching ∧ G.left (source h i) = x)
  else
    ∅

/-- The right-prover counterpart of `repeatedSeedLeftBranchUpdate`. -/
noncomputable def repeatedSeedRightBranchUpdate
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E']
    [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E) (y : Y) : Finset E' :=
  if _ : ∃ e ∈ s.core, G.right e = y then
    T.filter (fun h => source h i ∈ s.core)
  else if _ : ∃ e ∈ s.matching, G.right e = y then
    T.filter (fun h => source h i ∈ s.matching ∧ G.right (source h i) = y)
  else
    ∅

/-- The left prover's seed carrier after its first `n` questions `xs`: starting from all seeds, each
round applies `repeatedSeedLeftBranchUpdate`. -/
noncomputable def repeatedSeedLeftFamily
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E']
    [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) :
    (n : ℕ) → n ≤ k → (Fin n → X) → Finset E'
  | 0, _, _ => Finset.univ
  | n + 1, hn, xs =>
      let i : Fin k := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) hn⟩
      let T := repeatedSeedLeftFamily G source step n (Nat.le_of_succ_le hn)
        (fun j => xs j.castSucc)
      repeatedSeedLeftBranchUpdate G T source i (step T i) (xs (Fin.last n))

/-- The right prover's seed carrier after its first `n` questions `ys`; the counterpart of
`repeatedSeedLeftFamily`. -/
noncomputable def repeatedSeedRightFamily
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E']
    [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) :
    (n : ℕ) → n ≤ k → (Fin n → Y) → Finset E'
  | 0, _, _ => Finset.univ
  | n + 1, hn, ys =>
      let i : Fin k := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) hn⟩
      let T := repeatedSeedRightFamily G source step n (Nat.le_of_succ_le hn)
        (fun j => ys j.castSucc)
      repeatedSeedRightBranchUpdate G T source i (step T i) (ys (Fin.last n))

/-- The left prover's seed carrier before coordinate `i`, after seeing the questions `xs` of the
first `i` coordinates. -/
noncomputable def repeatedSeedLeftState
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E']
    [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (i : Fin k) (xs : Fin i.val → X) : Finset E' :=
  repeatedSeedLeftFamily G source step i.val (Nat.le_of_lt i.isLt) xs

/-- The right-prover counterpart of `repeatedSeedLeftState`. -/
noncomputable def repeatedSeedRightState
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E']
    [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (i : Fin k) (ys : Fin i.val → Y) : Finset E' :=
  repeatedSeedRightFamily G source step i.val (Nat.le_of_lt i.isLt) ys

/-- The seeds that survive `n` rounds starting from the carrier `T` at coordinate `start`.  In each
round a seed survives if its edge lies in the core, or in the fiber of a matching edge, in which
case the counter `l` is decremented.  The rounds follow the order in which the provers see their
questions. -/
noncomputable def repeatedSeedGoodTailFrom
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq E]
    {k : ℕ} (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) (start : ℕ) :
    (n : ℕ) → start + n ≤ k → Finset E' → ℕ → Finset E'
  | 0, _, T, _ => T
  | n + 1, hsn, T, l =>
      let i : Fin k := ⟨start, by omega⟩
      let s := step T i
      let TA := T.filter (fun h => source h i ∈ s.core)
      let gA := repeatedSeedGoodTailFrom source step (start + 1) n (by omega) TA l
      let gM := s.matching.biUnion (fun e =>
        repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
          (T.filter (fun h => source h i = e)) (l - 1))
      gA ∪ gM

/-- The seeds that survive all `k` rounds of the common-seed tree started from all seeds at
coordinate `0` (`repeatedSeedGoodTailFrom`). -/
noncomputable def repeatedSeedGood
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E']
    [DecidableEq E]
    {k : ℕ} (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) (l : ℕ) : Finset E' :=
  repeatedSeedGoodTailFrom source step 0 k (by omega) (Finset.univ : Finset E') l

/-- Seeds taking the core branch at a fixed conditioned coordinate. -/
noncomputable def repeatedSeedCoreCarrier
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (s : RepeatedSeedStepData X Y A B E) : Finset E' :=
  T.filter (fun h => source h i ∈ s.core)

/-- Seeds taking the matching branch at a fixed conditioned coordinate. -/
noncomputable def repeatedSeedMatchingCarrier
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (s : RepeatedSeedStepData X Y A B E) : Finset E' :=
  T.filter (fun h => source h i ∈ s.matching)

/-- Seeds rejected at a fixed coordinate, after removing both the core and matching branches. -/
noncomputable def repeatedSeedBadCarrier
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E) : Finset E' :=
  T \ (repeatedSeedCoreCarrier T source i s ∪ repeatedSeedMatchingCarrier T source i s)

/-- The first-transition carrier from the paper: all seeds which leave the core at this
coordinate, including the matching branch that rescues a fraction of that transition. -/
noncomputable def repeatedSeedFirstTransitionCarrier
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E) : Finset E' :=
  repeatedSeedBadCarrier T source i s ∪ repeatedSeedMatchingCarrier T source i s

/-- The seeds of `T` whose coordinate-`i` edge lies in the border `s.border`; Lemma 10 bounds these
separately from the other rejected seeds. -/
noncomputable def repeatedSeedSmallBorderCarrier
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E) : Finset E' :=
  T.filter (fun h => source h i ∈ s.border)

/-- The conditional carrier of the full remainder `C`, used in the small-border matching
estimate. -/
noncomputable def repeatedSeedRemainderCarrier
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E) : Finset E' :=
  T.filter (fun h => source h i ∈ s.remainder)

/-- The rejected seeds (`repeatedSeedBadCarrier`) outside the border carrier. -/
noncomputable def repeatedSeedNonBorderFailureCarrier
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E) : Finset E' :=
  repeatedSeedBadCarrier T source i s \ repeatedSeedSmallBorderCarrier T source i s

/-- The ratio alternative of Lemma 10 fails at `(T, i)`: the first-transition carrier has more
than `d α` times as many seeds as the matching carrier. -/
def repeatedSeedLemma10Small
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (d α : ℝ) (T : Finset E') (i : Fin k) : Prop :=
  ¬ ((repeatedSeedFirstTransitionCarrier T source i (step T i)).card : ℝ) ≤
    d * α * (repeatedSeedMatchingCarrier T source i (step T i)).card

/-- The conditions on the data `s` of one round of the Lemma 10 construction: the core lies in the
current support, has fewer than `|E|^η` edges, and together with the matching is won by
`s.strategy`; border and remainder are the edge boundary and remainder of the core; the matching
is an edge matching inside the remainder, each of whose fibers holds at most a `1/q` fraction of
`T`; and, according to `small`, either the border carrier has fewer than `δ |T|` seeds and the
remainder carrier is at most `d` times the matching carrier, or the first-transition carrier is
at most `d α` times the matching carrier.  The proposition `small` is a parameter because the
tree count charges the small-border case separately.
-/
def repeatedSeedLemma10StepSpec
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (q d : ℕ) (η α δ : ℝ) (small : Prop)
    (s : RepeatedSeedStepData X Y A B E) : Prop :=
  let S := repeatedSeedSupport T (fun h => source h i)
  s.core ⊆ S ∧
    s.border = EdgeGame.edgeBoundary G S s.core ∧
    s.remainder = EdgeGame.edgeRemainder G S s.core ∧
    s.matching ⊆ s.remainder ∧
    G.IsEdgeMatching s.matching ∧
    (∀ e ∈ s.core ∪ s.matching,
      G.wins e (s.strategy.1 (G.left e)) (s.strategy.2 (G.right e))) ∧
    ((s.core.card : ℝ) < (Fintype.card E : ℝ) ^ η) ∧
    (small →
    ((repeatedSeedSmallBorderCarrier T source i s).card : ℝ) < δ * (T.card : ℝ) ∧
        ((repeatedSeedRemainderCarrier T source i s).card : ℝ) ≤
          (d : ℝ) * (repeatedSeedMatchingCarrier T source i s).card) ∧
    (¬ small →
      ((repeatedSeedFirstTransitionCarrier T source i s).card : ℝ) ≤
        (d : ℝ) * α * (repeatedSeedMatchingCarrier T source i s).card) ∧
    (∀ e ∈ s.matching,
      ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card)

/-- The union of all border events encountered by the Lemma 10 common-seed tree. -/
noncomputable def repeatedSeedSmallBorderFrom
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E]
    {k : ℕ} (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (small : Finset E' → Fin k → Prop) (start : ℕ) :
    (n : ℕ) → start + n ≤ k → Finset E' → ℕ → Finset E'
  | 0, _, _, _ => ∅
  | n + 1, hsn, T, l =>
      let i : Fin k := ⟨start, by omega⟩
      let s := step T i
      let TA := T.filter (fun h => source h i ∈ s.core)
      let b0 := if small T i then repeatedSeedSmallBorderCarrier T source i s else ∅
      let bA := repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega) TA l
      let bM := s.matching.biUnion (fun e =>
        repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega)
          (T.filter (fun h => source h i = e)) (l - 1))
      b0 ∪ bA ∪ bM

/-- The conditions on the data `s` of one round of the Feige–Kilian construction: those of
`repeatedSeedLemma10StepSpec` without the small-border alternative, so the first-transition
carrier is at most `d α` times the matching carrier, and each matching fiber holds at most a
`1/q` fraction of `T`.  `exists_repeatedSeed_step` constructs such data. -/
def repeatedSeedStepSpec
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (q d : ℕ) (η α : ℝ) (s : RepeatedSeedStepData X Y A B E) : Prop :=
  let S := repeatedSeedSupport T (fun h => source h i)
  s.core ⊆ S ∧
    s.border = EdgeGame.edgeBoundary G S s.core ∧
    s.remainder = EdgeGame.edgeRemainder G S s.core ∧
    s.matching ⊆ s.remainder ∧
    G.IsEdgeMatching s.matching ∧
    (∀ e ∈ s.core ∪ s.matching,
      G.wins e (s.strategy.1 (G.left e)) (s.strategy.2 (G.right e))) ∧
    ((s.core.card : ℝ) < (Fintype.card E : ℝ) ^ η) ∧
    ((repeatedSeedFirstTransitionCarrier T source i s).card : ℝ) ≤
      (d : ℝ) * α * (repeatedSeedMatchingCarrier T source i s).card ∧
    (∀ e ∈ s.matching,
      ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card)

/-- The conditional mass is exactly the normalized cardinality of the corresponding seed event. -/
theorem repeatedSeed_mass_preimage_eq_card
    {E E' : Type*} [Fintype E] [Fintype E'] [DecidableEq E]
    {k : ℕ} (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (hT : T.Nonempty) (U : Finset E) :
    EdgeGame.matchingWeight
        (repeatedSeedMass T (fun h => source h i)) U =
      ((T.filter (fun h => source h i ∈ U)).card : ℝ) / (T.card : ℝ) := by
  classical
  have hcard :
      (T.filter (fun h => source h i ∈ U)).card =
        ∑ e ∈ U, (T.filter (fun h => source h i = e)).card := by
    have hcard' :=
      (Finset.card_eq_sum_card_fiberwise
        (f := fun h => source h i)
        (s := T.filter (fun h => source h i ∈ U)) (t := U)
        (by
          intro h hh
          exact (Finset.mem_filter.mp hh).2))
    rw [hcard']
    apply Finset.sum_congr rfl
    intro e he
    congr 1
    ext h
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hT, _hU⟩, heq⟩
      exact ⟨hT, heq⟩
    · rintro ⟨hT, heq⟩
      exact ⟨⟨hT, by simpa [heq] using he⟩, heq⟩
  have hden : (T.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hT.card_pos)
  unfold EdgeGame.matchingWeight repeatedSeedMass
  rw [← Finset.sum_div]
  have hcard' :
      ((T.filter (fun h => source h i ∈ U)).card : ℝ) =
        ∑ e ∈ U, ((T.filter (fun h => source h i = e)).card : ℝ) := by
    exact_mod_cast hcard
  rw [hcard']
  simp [repeatedSeedFiber]

/-- A top-mass seed incidence has at most a `1/q` fraction of the current carrier. -/
theorem repeatedSeed_top_fiber_card_mul_le
    {E E' : Type*} [Fintype E] [Fintype E'] [DecidableEq E]
    {k : ℕ} (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (hT : T.Nonempty) (A₀ : Finset E) (q : ℕ)
    (hA₀ : A₀ ⊆ repeatedSeedSupport T (fun h => source h i))
    (hA₀card : A₀.card = q)
    (htop : ∀ e ∈ A₀, ∀ e' ∈ repeatedSeedSupport T (fun h => source h i) \ A₀,
      repeatedSeedMass T (fun h => source h i) e' ≤
        repeatedSeedMass T (fun h => source h i) e)
    {e : E} (he : e ∈ repeatedSeedSupport T (fun h => source h i) \ A₀) :
    ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card := by
  classical
  have hweight : ∀ e' ∈ repeatedSeedSupport T (fun h => source h i),
      0 ≤ repeatedSeedMass T (fun h => source h i) e' := by
    intro e' he'
    exact repeatedSeedMass_nonneg T (fun h => source h i) e'
  have htotal :
      EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i))
        (repeatedSeedSupport T (fun h => source h i)) = 1 := by
    unfold EdgeGame.matchingWeight
    exact repeatedSeedMass_sum_eq_one T (fun h => source h i) hT
  have hAweight :
      EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) A₀ ≤ 1 := by
    calc
      EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) A₀ ≤
          EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i))
            (repeatedSeedSupport T (fun h => source h i)) := by
        unfold EdgeGame.matchingWeight
        exact Finset.sum_le_sum_of_subset_of_nonneg hA₀
          (by
            intro e' he' _hne
            exact hweight e' he')
      _ = 1 := htotal
  have htopweight :
      (q : ℝ) * repeatedSeedMass T (fun h => source h i) e ≤
        EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) A₀ := by
    calc
      (q : ℝ) * repeatedSeedMass T (fun h => source h i) e =
          ∑ e' ∈ A₀, repeatedSeedMass T (fun h => source h i) e := by
            rw [← hA₀card]
            simp
      _ ≤ EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) A₀ := by
        unfold EdgeGame.matchingWeight
        apply Finset.sum_le_sum
        intro e' he'
        exact htop e' he' e he
  have hmass :
      (q : ℝ) *
          ((T.filter (fun h => source h i = e)).card : ℝ) / (T.card : ℝ) ≤ 1 := by
    calc
      (q : ℝ) *
          ((T.filter (fun h => source h i = e)).card : ℝ) / (T.card : ℝ) =
          (q : ℝ) * repeatedSeedMass T (fun h => source h i) e := by
            change
              (q : ℝ) *
                  ((repeatedSeedFiber T (fun h => source h i) e).card : ℝ) /
                (T.card : ℝ) =
                (q : ℝ) * repeatedSeedMass T (fun h => source h i) e
            unfold repeatedSeedMass
            ring
      _ ≤ EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) A₀ := htopweight
      _ ≤ 1 := hAweight
  have hTpos : (0 : ℝ) < T.card := by
    exact_mod_cast hT.card_pos
  have hmul := (div_le_iff₀ hTpos).mp hmass
  nlinarith

/-- The selector and weighted matching construct one Lemma 10 step.  The small-border case is
kept as a separate alternative: it supplies the border cardinality bound, while the ratio case
supplies the first-transition bound. -/
theorem exists_repeatedSeed_lemma10_step
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] [Nonempty A] [Nonempty B]
    {k : ℕ} (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) {q K d : ℕ} {η α δ : ℝ} (hT : T.Nonempty) (hqpos : 0 < q)
    (hq : q ≤ (repeatedSeedSupport T (fun h => source h i)).card)
    (hd : 0 < d) (halpha : 1 < α) (hδ : 0 < δ)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * δ)
    (hleft : ∀ x, G.leftDegreeOn (repeatedSeedSupport T (fun h => source h i)) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (repeatedSeedSupport T (fun h => source h i)) y ≤ d)
    (hsoft : edgeGameSoft G η)
    (hlocalAll : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hcard : (q : ℝ) * (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ η) :
    ∃ (small : Prop) (s : RepeatedSeedStepData X Y A B E),
      repeatedSeedLemma10StepSpec G T source i q d η α δ small s := by
  classical
  obtain ⟨A₀, Ac, Bc, C, r, hA₀, hA₀card, htop, hA₀A, hAS, hAcard, hr,
      hcharge, hB, hC, hcase⟩ :=
    exists_repeatedSeed_lemma10_partition G T (fun h => source h i) hT hd hleft hright
      (α := α) hδ (q := q) (K := K) hq hK
  have hAcard' : (Ac.card : ℝ) ≤ (q : ℝ) * (2 * (d : ℝ)) ^ K := by
    exact_mod_cast hAcard
  have hAsoft : (Ac.card : ℝ) < (Fintype.card E : ℝ) ^ η :=
    lt_of_le_of_lt hAcard' hcard
  obtain ⟨σA, hσA⟩ := hsoft Ac hAsoft
  have hweight : ∀ e, 0 ≤ repeatedSeedMass T (fun h => source h i) e := by
    intro e
    exact repeatedSeedMass_nonneg T (fun h => source h i) e
  have hCsub : C ⊆ repeatedSeedSupport T (fun h => source h i) := by
    intro e he
    have he' : e ∈ EdgeGame.edgeRemainder G
        (repeatedSeedSupport T (fun h => source h i)) Ac := by
      simpa [hC] using he
    have he'' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
        (fun a b => Classical.propDecidable (a = b)))
        (repeatedSeedSupport T (fun h => source h i))
        (@Max.max (Finset E) (@Finset.instMax E
          (fun a b => Classical.propDecidable (a = b))) Ac
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) Ac)) := by
      simpa only [EdgeGame.edgeRemainder] using he'
    exact (@Finset.mem_sdiff E
      (fun a b => Classical.propDecidable (a = b))).mp he'' |>.1
  have hleftC : ∀ x, G.leftDegreeOn C x ≤ d := by
    intro x
    unfold EdgeGame.leftDegreeOn at hleft ⊢
    apply (Finset.card_le_card ?_).trans (hleft x)
    intro e he
    exact Finset.mem_filter.mpr ⟨hCsub (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  have hrightC : ∀ y, G.rightDegreeOn C y ≤ d := by
    intro y
    unfold EdgeGame.rightDegreeOn at hright ⊢
    apply (Finset.card_le_card ?_).trans (hright y)
    intro e he
    exact Finset.mem_filter.mpr ⟨hCsub (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  have hlocalC : ∀ e ∈ C, ∃ a : A, ∃ b : B, G.accept e a b := by
    intro e he
    exact hlocalAll e
  obtain ⟨M, σM, hMsub, hMmatch, hMweight, hσM⟩ :=
    EdgeGame.exists_strategy_wins_weighted_matching G hd C
      (repeatedSeedMass T (fun h => source h i)) hleftC hrightC hweight hlocalC
  obtain ⟨σ, hσ⟩ := EdgeGame.exists_strategy_wins_partition_union G
      (repeatedSeedSupport T (fun h => source h i)) Ac M σA σM hσA hσM (by
        simpa [hC] using hMsub)
  have hMrem : M ⊆ EdgeGame.edgeRemainder G
      (repeatedSeedSupport T (fun h => source h i)) Ac := by
    simpa [hC] using hMsub
  have hshrink : ∀ e ∈ M,
      ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card := by
    intro e he
    apply repeatedSeed_top_fiber_card_mul_le T source i hT A₀ q hA₀ hA₀card (by
      have hdiff :
          repeatedSeedSupport T (fun h => source h i) \ A₀ =
            @sdiff (Finset E) (@Finset.instSDiff E
              (fun a b => Classical.propDecidable (a = b)))
              (repeatedSeedSupport T (fun h => source h i)) A₀ := by
        ext e'
        simp
      simpa [hdiff] using htop)
    have heC : e ∈ C := hMsub he
    have heR := hMrem he
    have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
        (fun a b => Classical.propDecidable (a = b)))
        (repeatedSeedSupport T (fun h => source h i))
        (@Max.max (Finset E) (@Finset.instMax E
          (fun a b => Classical.propDecidable (a = b))) Ac
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) Ac)) := by
      simpa only [EdgeGame.edgeRemainder] using heR
    have heR'' := (@Finset.mem_sdiff E
      (fun a b => Classical.propDecidable (a = b))).mp heR'
    have heNotA : e ∉ A₀ := by
      intro heA₀'
      have heA₀'' : e ∈ @Max.max (Finset E) (@Finset.instMax E
          (fun a b => Classical.propDecidable (a = b))) Ac
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) Ac) := by
        apply (@Finset.mem_union E
          (fun a b => Classical.propDecidable (a = b))).mpr
        exact Or.inl (hA₀A heA₀')
      exact heR''.2 heA₀''
    exact Finset.mem_sdiff.mpr ⟨heR''.1, heNotA⟩
  let s : RepeatedSeedStepData X Y A B E := ⟨Ac, Bc, C, M, σ⟩
  by_cases hratio :
      EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) (Bc ∪ C) ≤
        α * EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) C
  · have hbadsub : repeatedSeedBadCarrier T source i s ⊆
        T.filter (fun h => source h i ∈ Bc ∪ C) := by
      intro h hh
      have hhT : h ∈ T := (Finset.mem_sdiff.mp hh).1
      have hhnotA : h ∉ repeatedSeedCoreCarrier T source i s := by
        intro hA
        exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_union.mpr (Or.inl hA))
      have heS : source h i ∈ repeatedSeedSupport T (fun h => source h i) :=
        Finset.mem_image.mpr ⟨h, hhT, rfl⟩
      have heNotA : source h i ∉ Ac := by
        intro heA
        apply hhnotA
        change h ∈ T.filter (fun h => source h i ∈ Ac)
        exact Finset.mem_filter.mpr ⟨hhT, heA⟩
      have heSC : source h i ∈
          EdgeGame.edgeBoundary G (repeatedSeedSupport T (fun h => source h i)) Ac ∪
            EdgeGame.edgeRemainder G
              (repeatedSeedSupport T (fun h => source h i)) Ac := by
        by_cases heB' : source h i ∈
            EdgeGame.edgeBoundary G (repeatedSeedSupport T (fun h => source h i)) Ac
        · exact Finset.mem_union.mpr (Or.inl heB')
        · apply Finset.mem_union.mpr
          right
          have heR' : source h i ∈ @sdiff (Finset E) (@Finset.instSDiff E
              (fun a b => Classical.propDecidable (a = b)))
              (repeatedSeedSupport T (fun h => source h i))
              (@Max.max (Finset E) (@Finset.instMax E
                (fun a b => Classical.propDecidable (a = b))) Ac
                (EdgeGame.edgeBoundary G
                  (repeatedSeedSupport T (fun h => source h i)) Ac)) := by
            refine (@Finset.mem_sdiff E
              (fun a b => Classical.propDecidable (a = b))).mpr ⟨heS, ?_⟩
            intro heAB
            rcases (@Finset.mem_union E
              (fun a b => Classical.propDecidable (a = b))).mp heAB with heA | heB''
            · exact heNotA heA
            · exact heB' heB''
          simpa only [EdgeGame.edgeRemainder] using heR'
      refine Finset.mem_filter.mpr ⟨hhT, ?_⟩
      simpa [hB, hC] using heSC
    have hmatchingSub : repeatedSeedMatchingCarrier T source i s ⊆
        T.filter (fun h => source h i ∈ Bc ∪ C) := by
      intro h hh
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1,
        Finset.mem_union.mpr (Or.inr (hMsub (Finset.mem_filter.mp hh).2))⟩
    have htransitionSub : repeatedSeedFirstTransitionCarrier T source i s ⊆
        T.filter (fun h => source h i ∈ Bc ∪ C) := by
      intro h hh
      change h ∈ repeatedSeedBadCarrier T source i s ∪
        repeatedSeedMatchingCarrier T source i s at hh
      rcases Finset.mem_union.mp hh with hhbad | hhmatch
      · exact hbadsub hhbad
      · exact hmatchingSub hhmatch
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hmassU := repeatedSeed_mass_preimage_eq_card (T := T) (source := source)
      (i := i) hT (Bc ∪ C)
    have htransitionCard :
        ((repeatedSeedFirstTransitionCarrier T source i s).card : ℝ) / (T.card : ℝ) ≤
          EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) (Bc ∪ C) := by
      calc
        ((repeatedSeedFirstTransitionCarrier T source i s).card : ℝ) / (T.card : ℝ) ≤
            ((T.filter (fun h => source h i ∈ Bc ∪ C)).card : ℝ) / (T.card : ℝ) := by
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card htransitionSub) hTpos.le
        _ = EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) (Bc ∪ C) :=
          hmassU.symm
    have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
    have hCmass :
        EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) C ≤
          (d : ℝ) * EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M := by
      have hdiv := (div_le_iff₀ hdreal).mp hMweight
      nlinarith
    have hBCmass :
        EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) (Bc ∪ C) ≤
          (d : ℝ) * α *
            EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M := by
      have hαpos : 0 < α := lt_trans zero_lt_one halpha
      have hgoodC := hratio
      calc
        EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) (Bc ∪ C) ≤
            α * EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) C := hgoodC
        _ ≤ α * ((d : ℝ) *
            EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M) := by
          exact mul_le_mul_of_nonneg_left hCmass hαpos.le
        _ = (d : ℝ) * α *
            EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M := by ring
    have hMmass := repeatedSeed_mass_preimage_eq_card (T := T) (source := source)
      (i := i) hT M
    rw [hMmass] at hBCmass
    have hprod := (div_le_iff₀ hTpos).mp (htransitionCard.trans hBCmass)
    have htransition :
        ((repeatedSeedFirstTransitionCarrier T source i s).card : ℝ) ≤
          (d : ℝ) * α * (repeatedSeedMatchingCarrier T source i s).card := by
      have hprod' :
          ((repeatedSeedFirstTransitionCarrier T source i s).card : ℝ) ≤
            (d : ℝ) * α *
              (((repeatedSeedMatchingCarrier T source i s).card : ℝ) /
                (T.card : ℝ)) * T.card := by
        simpa only [repeatedSeedMatchingCarrier, s] using hprod
      have hcancel :
          ((repeatedSeedMatchingCarrier T source i s).card : ℝ) /
              (T.card : ℝ) * T.card =
            (repeatedSeedMatchingCarrier T source i s).card := by
        field_simp
      calc
        ((repeatedSeedFirstTransitionCarrier T source i s).card : ℝ) ≤
            (d : ℝ) * α *
              (((repeatedSeedMatchingCarrier T source i s).card : ℝ) /
                (T.card : ℝ)) * T.card := hprod'
        _ = (d : ℝ) * α *
            (repeatedSeedMatchingCarrier T source i s).card := by
          rw [show (d : ℝ) * α *
              (((repeatedSeedMatchingCarrier T source i s).card : ℝ) /
                (T.card : ℝ)) * T.card =
              (d : ℝ) * α *
                ((((repeatedSeedMatchingCarrier T source i s).card : ℝ) /
                  (T.card : ℝ)) * T.card) by ring, hcancel]
    refine ⟨False, s, ?_⟩
    unfold repeatedSeedLemma10StepSpec
    dsimp [s]
    refine ⟨hAS, hB, hC, ?_, hMmatch, ?_, hAsoft, ?_, ?_, hshrink⟩
    · simpa [hC] using hMsub
    · intro e he
      exact hσ e (by simpa using he)
    · intro hfalse
      exact False.elim hfalse
    · intro _hnotfalse
      simpa [s] using htransition
  · obtain hBsmall :
        EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) Bc < δ :=
      Or.resolve_left hcase hratio
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hmassB := repeatedSeed_mass_preimage_eq_card (T := T) (source := source)
      (i := i) hT Bc
    rw [hmassB] at hBsmall
    have hBcard :
        ((T.filter (fun h => source h i ∈ Bc)).card : ℝ) < δ * (T.card : ℝ) :=
      (div_lt_iff₀ hTpos).mp hBsmall
    have hCmass :
        EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) C ≤
          (d : ℝ) * EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M := by
      have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
      have hdiv := (div_le_iff₀ hdreal).mp hMweight
      nlinarith
    have hmassC := repeatedSeed_mass_preimage_eq_card (T := T) (source := source)
      (i := i) hT C
    have hmassM := repeatedSeed_mass_preimage_eq_card (T := T) (source := source)
      (i := i) hT M
    rw [hmassC, hmassM] at hCmass
    have hCprod := (div_le_iff₀ hTpos).mp hCmass
    have hCcancel :
        ((T.filter (fun h => source h i ∈ M)).card : ℝ) /
            (T.card : ℝ) * T.card =
          (T.filter (fun h => source h i ∈ M)).card := by
      field_simp
    have hRcard :
        ((T.filter (fun h => source h i ∈ C)).card : ℝ) ≤
          (d : ℝ) * (T.filter (fun h => source h i ∈ M)).card := by
      calc
        ((T.filter (fun h => source h i ∈ C)).card : ℝ) ≤
            (d : ℝ) *
              (((T.filter (fun h => source h i ∈ M)).card : ℝ) / (T.card : ℝ)) * T.card :=
          hCprod
        _ = (d : ℝ) * (T.filter (fun h => source h i ∈ M)).card := by
          rw [show (d : ℝ) *
              (((T.filter (fun h => source h i ∈ M)).card : ℝ) / (T.card : ℝ)) * T.card =
              (d : ℝ) * ((((T.filter (fun h => source h i ∈ M)).card : ℝ) / (T.card : ℝ)) * T.card)
              by ring, hCcancel]
    refine ⟨True, s, ?_⟩
    unfold repeatedSeedLemma10StepSpec
    dsimp [s]
    refine ⟨hAS, hB, hC, ?_, hMmatch, ?_, hAsoft, ?_, ?_, hshrink⟩
    · simpa [hC] using hMsub
    · intro e he
      exact hσ e (by simpa using he)
    · intro _htrue
      refine ⟨?_, ?_⟩
      · simpa [repeatedSeedSmallBorderCarrier] using hBcard
      · simpa [repeatedSeedRemainderCarrier, repeatedSeedMatchingCarrier] using hRcard
    · intro hfalse
      exact False.elim (hfalse trivial)


/-- Construct one valid Feige–Kilian round from the finite Lemma 7 partition and its matching
  layer.  This is the step used by the common-seed tree below. -/
theorem exists_repeatedSeed_step
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] [Nonempty A] [Nonempty B]
    {k : ℕ} (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) {q r d : ℕ} {η α : ℝ} (hT : T.Nonempty) (hqpos : 0 < q)
    (hq : q ≤ (repeatedSeedSupport T (fun h => source h i)).card)
    (hd : 0 < d) (halpha : 1 < α)
    (hleft : ∀ x, G.leftDegreeOn (repeatedSeedSupport T (fun h => source h i)) x ≤ d)
    (hright : ∀ y, G.rightDegreeOn (repeatedSeedSupport T (fun h => source h i)) y ≤ d)
    (hsoft : edgeGameSoft G η)
    (hlocalAll : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b)
    (hbudget : (T.card : ℝ) < α ^ r)
    (hcard : (q : ℝ) * (2 * (d : ℝ)) ^ r < (Fintype.card E : ℝ) ^ η) :
    ∃ s, repeatedSeedStepSpec G T source i q d η α s := by
  classical
  obtain ⟨A₀, Ac, Bc, C, hA₀, hA₀card, htop, hA₀A, hAS, hAcard, hB, hC, hgood⟩ :=
    exists_repeatedSeed_top_partition G T (fun h => source h i) hT hd hleft hright halpha
      (q := q) (r := r) hq hbudget
  have hAcard' : (Ac.card : ℝ) ≤ (q : ℝ) * (2 * (d : ℝ)) ^ r := by
    exact_mod_cast hAcard
  have hAsoft : (Ac.card : ℝ) < (Fintype.card E : ℝ) ^ η :=
    lt_of_le_of_lt hAcard' hcard
  obtain ⟨σA, hσA⟩ := hsoft Ac hAsoft
  have hweight : ∀ e, 0 ≤ repeatedSeedMass T (fun h => source h i) e := by
    intro e
    exact repeatedSeedMass_nonneg T (fun h => source h i) e
  have hCsub : C ⊆ repeatedSeedSupport T (fun h => source h i) := by
    intro e he
    have he' : e ∈ EdgeGame.edgeRemainder G
        (repeatedSeedSupport T (fun h => source h i)) Ac := by
      simpa [hC] using he
    have he'' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
        (fun a b => Classical.propDecidable (a = b)))
        (repeatedSeedSupport T (fun h => source h i))
        (@Max.max (Finset E) (@Finset.instMax E
          (fun a b => Classical.propDecidable (a = b))) Ac
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) Ac)) := by
      simpa only [EdgeGame.edgeRemainder] using he'
    exact (@Finset.mem_sdiff E
      (fun a b => Classical.propDecidable (a = b))).mp he'' |>.1
  have hleftC : ∀ x, G.leftDegreeOn C x ≤ d := by
    intro x
    unfold EdgeGame.leftDegreeOn at hleft ⊢
    apply (Finset.card_le_card ?_).trans (hleft x)
    intro e he
    exact Finset.mem_filter.mpr ⟨hCsub (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  have hrightC : ∀ y, G.rightDegreeOn C y ≤ d := by
    intro y
    unfold EdgeGame.rightDegreeOn at hright ⊢
    apply (Finset.card_le_card ?_).trans (hright y)
    intro e he
    exact Finset.mem_filter.mpr ⟨hCsub (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  have hlocalC : ∀ e ∈ C, ∃ a : A, ∃ b : B, G.accept e a b := by
    intro e he
    exact hlocalAll e
  obtain ⟨M, σM, hMsub, hMmatch, hMweight, hσM⟩ :=
    EdgeGame.exists_strategy_wins_weighted_matching G hd C
      (repeatedSeedMass T (fun h => source h i)) hleftC hrightC hweight hlocalC
  obtain ⟨σ, hσ⟩ := EdgeGame.exists_strategy_wins_partition_union G
      (repeatedSeedSupport T (fun h => source h i)) Ac M σA σM hσA hσM (by
        simpa [hC] using hMsub)
  have hMrem : M ⊆ EdgeGame.edgeRemainder G
      (repeatedSeedSupport T (fun h => source h i)) Ac := by
    simpa [hC] using hMsub
  have hshrink : ∀ e ∈ M,
      ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card := by
    intro e he
    apply repeatedSeed_top_fiber_card_mul_le T source i hT A₀ q hA₀
      hA₀card (by
        have hdiff :
            repeatedSeedSupport T (fun h => source h i) \
              A₀ =
            @sdiff (Finset E) (@Finset.instSDiff E
              (fun a b => Classical.propDecidable (a = b)))
              (repeatedSeedSupport T (fun h => source h i)) A₀ := by
          ext e'
          simp
        simpa [hdiff] using htop)
    have heC : e ∈ C := hMsub he
    have heR := hMrem he
    have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
        (fun a b => Classical.propDecidable (a = b)))
        (repeatedSeedSupport T (fun h => source h i))
        (@Max.max (Finset E) (@Finset.instMax E
          (fun a b => Classical.propDecidable (a = b))) Ac
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) Ac)) := by
      simpa only [EdgeGame.edgeRemainder] using heR
    have heR' := (@Finset.mem_sdiff E
      (fun a b => Classical.propDecidable (a = b))).mp heR'
    have heNotA : e ∉ A₀ := by
      intro heA₀
      have heA₀' : e ∈ @Max.max (Finset E) (@Finset.instMax E
          (fun a b => Classical.propDecidable (a = b))) Ac
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) Ac) := by
        apply (@Finset.mem_union E
          (fun a b => Classical.propDecidable (a = b))).mpr
        exact Or.inl (hA₀A heA₀)
      exact heR'.2 heA₀'
    exact Finset.mem_sdiff.mpr ⟨heR'.1, heNotA⟩
  have hbadsub : repeatedSeedBadCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩ ⊆
      T.filter (fun h => source h i ∈ Bc ∪ C) := by
    intro h hh
    have hhT : h ∈ T := (Finset.mem_sdiff.mp hh).1
    have hhnotA : h ∉ repeatedSeedCoreCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩ := by
      intro hA
      exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_union.mpr (Or.inl hA))
    have heS : source h i ∈ repeatedSeedSupport T (fun h => source h i) := by
      exact Finset.mem_image.mpr ⟨h, hhT, rfl⟩
    have heNotA : source h i ∉ Ac := by
      intro heA
      apply hhnotA
      exact Finset.mem_filter.mpr ⟨hhT, heA⟩
    have heBC : source h i ∈ Bc ∪ C := by
      have hSC : source h i ∈
          repeatedSeedSupport T (fun h => source h i) \ Ac :=
        Finset.mem_sdiff.mpr ⟨heS, heNotA⟩
      have heSC : source h i ∈ EdgeGame.edgeBoundary G
          (repeatedSeedSupport T (fun h => source h i)) Ac ∪
          EdgeGame.edgeRemainder G
            (repeatedSeedSupport T (fun h => source h i)) Ac := by
        by_cases heB : source h i ∈ EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) Ac
        · exact Finset.mem_union.mpr (Or.inl heB)
        · apply Finset.mem_union.mpr
          right
          have heR'' : source h i ∈
              @sdiff (Finset E) (@Finset.instSDiff E
                (fun a b => Classical.propDecidable (a = b)))
                (repeatedSeedSupport T (fun h => source h i))
                (@Max.max (Finset E) (@Finset.instMax E
                  (fun a b => Classical.propDecidable (a = b))) Ac
                  (EdgeGame.edgeBoundary G
                    (repeatedSeedSupport T (fun h => source h i)) Ac)) := by
            refine (@Finset.mem_sdiff E
              (fun a b => Classical.propDecidable (a = b))).mpr
              ⟨(Finset.mem_sdiff.mp hSC).1, ?_⟩
            intro heAB
            rcases (@Finset.mem_union E
              (fun a b => Classical.propDecidable (a = b))).mp heAB with heA | heB'
            · exact (Finset.mem_sdiff.mp hSC).2 heA
            · exact heB heB'
          simpa only [EdgeGame.edgeRemainder] using heR''
      simpa only [hB, hC] using heSC
    exact Finset.mem_filter.mpr ⟨hhT, heBC⟩
  have hmatchingSub : repeatedSeedMatchingCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩ ⊆
      T.filter (fun h => source h i ∈ Bc ∪ C) := by
    intro h hh
    have hhT : h ∈ T := (Finset.mem_filter.mp hh).1
    have heM : source h i ∈ M := (Finset.mem_filter.mp hh).2
    exact Finset.mem_filter.mpr ⟨hhT,
      Finset.mem_union.mpr (Or.inr (hMsub heM))⟩
  have htransitionSub : repeatedSeedFirstTransitionCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩ ⊆
      T.filter (fun h => source h i ∈ Bc ∪ C) := by
    intro h hh
    change h ∈ repeatedSeedBadCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩ ∪
      repeatedSeedMatchingCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩ at hh
    rcases Finset.mem_union.mp hh with hhbad | hhmatch
    · exact hbadsub hhbad
    · exact hmatchingSub hhmatch
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  let U : Finset E := Bc ∪ C
  have htransitionSub' :
      repeatedSeedFirstTransitionCarrier T source i
          ⟨Ac, Bc, C, M, σ⟩ ⊆
        T.filter (fun h => source h i ∈ U) := by
    simpa only [U] using htransitionSub
  have hmassU :=
    repeatedSeed_mass_preimage_eq_card (T := T) (source := source) (i := i) hT U
  have htransitionCard' :
      ((repeatedSeedFirstTransitionCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩).card : ℝ) /
          (T.card : ℝ) ≤
            EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) U := by
    calc
      ((repeatedSeedFirstTransitionCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩).card : ℝ) / (T.card : ℝ) ≤
          ((T.filter (fun h => source h i ∈ U)).card : ℝ) /
            (T.card : ℝ) := by
              exact div_le_div_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card htransitionSub') hTpos.le
      _ = EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) U := hmassU.symm
  have htransitionCard :
      ((repeatedSeedFirstTransitionCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩).card : ℝ) /
          (T.card : ℝ) ≤
        EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) (Bc ∪ C) := by
    simpa only [U] using htransitionCard'
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hCmass :
      EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) C ≤
        (d : ℝ) * EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M := by
    have hMweight' := hMweight
    have hdiv := (div_le_iff₀ hdreal).mp hMweight'
    nlinarith
  have hBCmass :
      EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) (Bc ∪ C) ≤
        (d : ℝ) * α *
          EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M := by
    have hαpos : 0 < α := lt_trans zero_lt_one halpha
    calc
          EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) (Bc ∪ C) ≤
          α * EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) C := hgood
      _ ≤ α * ((d : ℝ) *
          EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M) := by
        exact mul_le_mul_of_nonneg_left hCmass hαpos.le
      _ = (d : ℝ) * α *
          EdgeGame.matchingWeight (repeatedSeedMass T (fun h => source h i)) M := by ring
  have htransition :
      ((repeatedSeedFirstTransitionCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩).card : ℝ) ≤
        (d : ℝ) * α *
          (repeatedSeedMatchingCarrier T source i
            ⟨Ac, Bc, C, M, σ⟩).card := by
    have hMmass :=
      repeatedSeed_mass_preimage_eq_card (T := T) (source := source) (i := i) hT M
    have hleft' := htransitionCard
    rw [hMmass] at hBCmass
    have hprod := (div_le_iff₀ hTpos).mp (hleft'.trans hBCmass)
    have hprod' :
        ((repeatedSeedFirstTransitionCarrier T source i
          ⟨Ac, Bc, C, M, σ⟩).card : ℝ) ≤
          (d : ℝ) * α *
            (((repeatedSeedMatchingCarrier T source i
              ⟨Ac, Bc, C, M, σ⟩).card : ℝ) /
                (T.card : ℝ)) * T.card := by
      simpa only [repeatedSeedMatchingCarrier] using hprod
    have hcancel :
        ((repeatedSeedMatchingCarrier T source i
          ⟨Ac, Bc, C, M, σ⟩).card : ℝ) /
            (T.card : ℝ) * T.card =
          (repeatedSeedMatchingCarrier T source i
            ⟨Ac, Bc, C, M, σ⟩).card := by
      field_simp
    calc
      ((repeatedSeedFirstTransitionCarrier T source i
        ⟨Ac, Bc, C, M, σ⟩).card : ℝ) ≤
          (d : ℝ) * α *
            (((repeatedSeedMatchingCarrier T source i
              ⟨Ac, Bc, C, M, σ⟩).card : ℝ) /
                (T.card : ℝ)) * T.card := hprod'
      _ = (d : ℝ) * α *
          (repeatedSeedMatchingCarrier T source i
            ⟨Ac, Bc, C, M, σ⟩).card := by
        field_simp
  let s : RepeatedSeedStepData X Y A B E :=
    ⟨Ac, Bc, C, M, σ⟩
  refine ⟨s, ?_⟩
  unfold repeatedSeedStepSpec
  dsimp [s]
  constructor
  · exact hAS
  constructor
  · exact hB
  constructor
  · exact hC
  constructor
  · exact hMsub
  constructor
  · exact hMmatch
  constructor
  · intro e he
    have he' : e ∈ @Max.max (Finset E) (@Finset.instMax E
        (fun a b => Classical.propDecidable (a = b))) Ac M := by
      simpa only [Finset.mem_union] using he
    exact hσ e he'
  constructor
  · exact hAsoft
  constructor
  · exact htransition
  · exact hshrink

/-- The recursive good-seed carrier is always contained in the carrier from which it was built. -/
theorem repeatedSeedGoodTailFrom_subset
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) :
    ∀ (start n : ℕ) (hstart : start + n ≤ k) (T : Finset E') (l : ℕ),
      repeatedSeedGoodTailFrom source step start n hstart T l ⊆ T := by
  intro start n
  induction n generalizing start with
  | zero =>
      intro hstart T l
      simp [repeatedSeedGoodTailFrom]
  | succ n ih =>
      intro hstart T l
      let i : Fin k := ⟨start, by omega⟩
      let s := step T i
      let TA := T.filter (fun h => source h i ∈ s.core)
      let gA := repeatedSeedGoodTailFrom source step (start + 1) n (by omega) TA l
      let gM := s.matching.biUnion (fun e =>
        repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
          (T.filter (fun h => source h i = e)) (l - 1))
      intro h hh
      have hh' : h ∈ gA ∪ gM := by
        simpa [repeatedSeedGoodTailFrom, i, s, TA, gA, gM] using hh
      rcases Finset.mem_union.mp hh' with hhA | hhM
      · have hTA : TA ⊆ T := by
          intro h hh
          exact (Finset.mem_filter.mp hh).1
        exact hTA ((ih (start + 1) (by omega) TA l) hhA)
      · obtain ⟨e, he, hhchild⟩ := Finset.mem_biUnion.mp hhM
        have hhchild' := (ih (start + 1) (by omega)
          (T.filter (fun h => source h i = e)) (l - 1)) hhchild
        exact (Finset.mem_filter.mp hhchild').1

/-- The adaptive border union is empty when its starting carrier is empty. -/
theorem repeatedSeedSmallBorderFrom_empty
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (small : Finset E' → Fin k → Prop) :
    ∀ (start n : ℕ) (hstart : start + n ≤ k) (l : ℕ),
      repeatedSeedSmallBorderFrom source step small start n hstart (∅ : Finset E') l = ∅ := by
  intro start n
  induction n generalizing start with
  | zero =>
      intro hstart l
      rfl
  | succ n ih =>
      intro hstart l
      let i : Fin k := ⟨start, by omega⟩
      let s := step (∅ : Finset E') i
      let bA := repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega)
        (∅ : Finset E') l
      let bM := s.matching.biUnion (fun e =>
        repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega)
          (∅ : Finset E') (l - 1))
      have hA : bA = ∅ := ih (start + 1) (by omega) l
      have hM : bM = ∅ := by
        ext h
        constructor
        · intro hh
          obtain ⟨e, he, hhchild⟩ := Finset.mem_biUnion.mp hh
          have hempty := ih (start + 1) (by omega) (l - 1)
          rw [hempty] at hhchild
          simp at hhchild
        · intro hh
          simp at hh
      simp [repeatedSeedSmallBorderFrom, repeatedSeedSmallBorderCarrier, i, s, bA, bM,
        hA, hM]

/-- The adaptive border union is bounded by the sum of its conditional local border bounds. -/
theorem repeatedSeedSmallBorderFrom_card_le
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (small : Finset E' → Fin k → Prop)
    {q d : ℕ} {η α δ : ℝ} (hq : 0 < q) (hδ : 0 ≤ δ)
    (hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      repeatedSeedLemma10StepSpec G T source i q d η α δ (small T i) (step T i)) :
    ∀ (start n : ℕ) (hstart : start + n ≤ k) (T : Finset E') (l : ℕ),
      (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      ((repeatedSeedSmallBorderFrom source step small start n hstart T l).card : ℝ) ≤
        (n : ℝ) * δ * (T.card : ℝ) := by
  intro start n
  induction n generalizing start with
  | zero =>
      intro hstart T l hT
      simp [repeatedSeedSmallBorderFrom]
  | succ n ih =>
      intro hstart T l hT
      by_cases hTempty : T.Nonempty
      · let i : Fin k := ⟨start, by omega⟩
        let s := step T i
        let TA := T.filter (fun h => source h i ∈ s.core)
        let TM := repeatedSeedMatchingCarrier T source i s
        let b0 := if small T i then repeatedSeedSmallBorderCarrier T source i s else ∅
        let bA := repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega) TA l
        let bM := s.matching.biUnion (fun e =>
          repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega)
            (T.filter (fun h => source h i = e)) (l - 1))
        have hs := hstep T i l hTempty hT
        rcases hs with ⟨hcore, hborder, hrem, hmatch, hmatching, hwins, hsoft,
          hsmallCase, hratioCase, hshrink⟩
        have hTA_sub : TA ⊆ T := by
          intro h hh
          exact (Finset.mem_filter.mp hh).1
        have hTM_sub : TM ⊆ T := by
          intro h hh
          exact (Finset.mem_filter.mp hh).1
        have hmatching_core : ∀ e ∈ s.matching, e ∉ s.core := by
          intro e heM heA
          have heR := hmatch heM
          rw [hrem] at heR
          have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
              (fun a b => Classical.propDecidable (a = b)))
              (repeatedSeedSupport T (fun h => source h i))
              (@Max.max (Finset E) (@Finset.instMax E
                (fun a b => Classical.propDecidable (a = b))) s.core
                (EdgeGame.edgeBoundary G
                  (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
            simpa only [EdgeGame.edgeRemainder] using heR
          have heR'' := (@Finset.mem_sdiff E
            (fun a b => Classical.propDecidable (a = b))).mp heR'
          exact heR''.2 ((@Finset.mem_union E
            (fun a b => Classical.propDecidable (a = b))).mpr (Or.inl heA))
        have hdisj : Disjoint TA TM := by
          apply Finset.disjoint_left.mpr
          intro h hhA hhM
          have heA : source h i ∈ s.core := (Finset.mem_filter.mp hhA).2
          have heM : source h i ∈ s.matching := (Finset.mem_filter.mp hhM).2
          exact hmatching_core (source h i) heM heA
        have hcardChildren : TA.card + TM.card ≤ T.card := by
          calc
            TA.card + TM.card = (TA ∪ TM).card :=
              (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ T.card := Finset.card_le_card (Finset.union_subset hTA_sub hTM_sub)
        have hmatching_empty_of_zero : l = 0 → s.matching = ∅ := by
          intro hlzero
          subst l
          ext e
          constructor
          · intro he
            have heR := hmatch he
            rw [hrem] at heR
            have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
                (fun a b => Classical.propDecidable (a = b)))
                (repeatedSeedSupport T (fun h => source h i))
                (@Max.max (Finset E) (@Finset.instMax E
                  (fun a b => Classical.propDecidable (a = b))) s.core
                  (EdgeGame.edgeBoundary G
                    (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
              simpa only [EdgeGame.edgeRemainder] using heR
            have heS := (@Finset.mem_sdiff E
              (fun a b => Classical.propDecidable (a = b))).mp heR' |>.1
            obtain ⟨r, hr, heq⟩ : ∃ r ∈ T, source r i = e := by
              simpa [repeatedSeedSupport] using Finset.mem_image.mp heS
            have hfiber_pos : 0 < (T.filter (fun h => source h i = e)).card :=
              Finset.card_pos.mpr ⟨r, by simp [hr, heq]⟩
            have hfiber_ge : (1 : ℝ) ≤
                ((T.filter (fun h => source h i = e)).card : ℝ) := by
              exact_mod_cast (Nat.succ_le_iff.mpr hfiber_pos)
            have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
            have hqle : (q : ℝ) ≤
                ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) := by
              calc
                (q : ℝ) = 1 * (q : ℝ) := by ring
                _ ≤ ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) :=
                  mul_le_mul_of_nonneg_right hfiber_ge (le_of_lt hqreal)
            have hTlt : (T.card : ℝ) < (q : ℝ) := by simpa using hT
            have hcontra := hshrink e he
            exact (False.elim (by linarith))
          · intro he
            simp at he
        have hchild_lt : ∀ e ∈ s.matching,
            ((T.filter (fun h => source h i = e)).card : ℝ) <
              (q : ℝ) ^ ((l - 1) + 1) := by
          intro e he
          by_cases hlzero : l = 0
          · have hempty := hmatching_empty_of_zero hlzero
            rw [hempty] at he
            simp at he
          · have hshrink' := hshrink e he
            have hT' := hT
            rw [show l + 1 = ((l - 1) + 1) + 1 by omega, pow_succ] at hT'
            have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
            have hmul :
                ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) <
                  (q : ℝ) ^ ((l - 1) + 1) * (q : ℝ) :=
              lt_of_le_of_lt hshrink' hT'
            exact lt_of_mul_lt_mul_right hmul (le_of_lt hqreal)
        have hTAcard : (TA.card : ℝ) < (q : ℝ) ^ (l + 1) := by
          exact lt_of_le_of_lt (by
            exact_mod_cast Finset.card_le_card hTA_sub) hT
        have hA := ih (start + 1) (by omega) TA l hTAcard
        have hpair : (↑s.matching : Set E).PairwiseDisjoint
            (fun e => T.filter (fun h => source h i = e)) := by
          intro e he e' he' hne
          apply Finset.disjoint_left.mpr
          intro h hh hh'
          apply hne
          have heq : source h i = e := (Finset.mem_filter.mp hh).2
          have heq' : source h i = e' := (Finset.mem_filter.mp hh').2
          calc
            e = source h i := heq.symm
            _ = e' := heq'
        have hTMcardNat : TM.card =
            ∑ e ∈ s.matching, (T.filter (fun h => source h i = e)).card := by
          have hunion : s.matching.biUnion
              (fun e => T.filter (fun h => source h i = e)) = TM := by
            ext h
            simp [TM, repeatedSeedMatchingCarrier, and_comm, eq_comm]
          rw [← hunion, Finset.card_biUnion hpair]
        have hTMcard : (TM.card : ℝ) =
            ∑ e ∈ s.matching,
              ((T.filter (fun h => source h i = e)).card : ℝ) := by
          exact_mod_cast hTMcardNat
        have hMsum : (bM.card : ℝ) ≤
            (n : ℝ) * δ * (TM.card : ℝ) := by
          have hbiUnionNat : bM.card ≤
              ∑ e ∈ s.matching,
                (repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega)
                  (T.filter (fun h => source h i = e)) (l - 1)).card := by
            dsimp [bM]
            exact Finset.card_biUnion_le
          have hbiUnion : (bM.card : ℝ) ≤
              ∑ e ∈ s.matching,
                ((repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega)
                  (T.filter (fun h => source h i = e)) (l - 1)).card : ℝ) := by
            exact_mod_cast hbiUnionNat
          have hsum := Finset.sum_le_sum (fun e he =>
            ih (start + 1) (by omega) (T.filter (fun h => source h i = e)) (l - 1)
              (hchild_lt e he))
          calc
            (bM.card : ℝ) ≤
                ∑ e ∈ s.matching,
                  ((repeatedSeedSmallBorderFrom source step small (start + 1) n (by omega)
                    (T.filter (fun h => source h i = e)) (l - 1)).card : ℝ) := hbiUnion
            _ ≤ ∑ e ∈ s.matching,
                (n : ℝ) * δ * ((T.filter (fun h => source h i = e)).card : ℝ) := hsum
            _ = (n : ℝ) * δ * (TM.card : ℝ) := by
              rw [hTMcard]
              rw [Finset.mul_sum]
        have hb0 : (b0.card : ℝ) ≤ δ * (T.card : ℝ) := by
          by_cases hsml : small T i
          · dsimp [b0]
            rw [ite_eq_left hsml]
            exact le_of_lt (hsmallCase hsml).1
          · simp [b0, hsml]
            exact mul_nonneg hδ (Nat.cast_nonneg _)
        have hchildren : (bA.card : ℝ) + (bM.card : ℝ) ≤
            (n : ℝ) * δ * ((TA.card : ℝ) + (TM.card : ℝ)) := by
          have hA' := hA
          calc
            (bA.card : ℝ) + (bM.card : ℝ) ≤
                (n : ℝ) * δ * (TA.card : ℝ) +
                  (n : ℝ) * δ * (TM.card : ℝ) :=
              add_le_add hA' hMsum
            _ = (n : ℝ) * δ * ((TA.card : ℝ) + (TM.card : ℝ)) := by ring
        have hunionNat : (b0 ∪ bA ∪ bM).card ≤ b0.card + bA.card + bM.card := by
          calc
            (b0 ∪ bA ∪ bM).card ≤ (b0 ∪ bA).card + bM.card :=
              Finset.card_union_le _ _
            _ ≤ b0.card + bA.card + bM.card := by
              exact Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hunion : ((b0 ∪ bA ∪ bM).card : ℝ) ≤
            (b0.card : ℝ) + (bA.card : ℝ) + (bM.card : ℝ) := by
          exact_mod_cast hunionNat
        have hchildren' : (TA.card : ℝ) + (TM.card : ℝ) ≤ (T.card : ℝ) := by
          exact_mod_cast hcardChildren
        have hnδ : 0 ≤ (n : ℝ) * δ := mul_nonneg (by positivity) hδ
        change ((b0 ∪ bA ∪ bM).card : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * δ * (T.card : ℝ)
        calc
          ((b0 ∪ bA ∪ bM).card : ℝ) ≤
              (b0.card : ℝ) + (bA.card : ℝ) + (bM.card : ℝ) := hunion
          _ ≤ δ * (T.card : ℝ) +
              (n : ℝ) * δ * ((TA.card : ℝ) + (TM.card : ℝ)) := by
                linarith [hb0, hchildren]
          _ ≤ δ * (T.card : ℝ) + (n : ℝ) * δ * (T.card : ℝ) := by
                gcongr
          _ = ((n + 1 : ℕ) : ℝ) * δ * (T.card : ℝ) := by
                push_cast
                ring
      · have hTempty' : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTempty
        subst T
        rw [repeatedSeedSmallBorderFrom_empty source step small start (n + 1) hstart l]
        simp

/-- The one-round cleaned recurrence used by the Lemma 10 tree. -/
theorem repeatedSeedLemma10_clean_step_card_le
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (small : Finset E' → Fin k → Prop)
    {q d : ℕ} {η α δ : ℝ} (hd : 0 < d) (halpha : 1 < α)
    (hspec : repeatedSeedLemma10StepSpec G T source i q d η α δ (small T i) (step T i)) :
    (T.card : ℝ) -
          (if small T i then
            (repeatedSeedSmallBorderCarrier T source i (step T i)).card
          else 0 : ℝ) ≤
      (repeatedSeedCoreCarrier T source i (step T i)).card +
        (d : ℝ) * α * (repeatedSeedMatchingCarrier T source i (step T i)).card := by
  classical
  let s := step T i
  let TA := repeatedSeedCoreCarrier T source i s
  let TM := repeatedSeedMatchingCarrier T source i s
  let TF := repeatedSeedFirstTransitionCarrier T source i s
  let B0 := repeatedSeedSmallBorderCarrier T source i s
  let C0 := repeatedSeedRemainderCarrier T source i s
  rcases hspec with ⟨hcore, hborder, hrem, hmatch, hmatching, hwins, hsoft,
    hsmallCase, hratioCase, hshrink⟩
  have hborder' : s.border = EdgeGame.edgeBoundary G
      (repeatedSeedSupport T (fun h => source h i)) s.core := by
    simpa [s] using hborder
  have hrem' : s.remainder = EdgeGame.edgeRemainder G
      (repeatedSeedSupport T (fun h => source h i)) s.core := by
    simpa [s] using hrem
  have hmatching_core : ∀ e ∈ s.matching, e ∉ s.core := by
    intro e heM heA
    have heR := hmatch heM
    rw [hrem] at heR
    have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
        (fun a b => Classical.propDecidable (a = b)))
        (repeatedSeedSupport T (fun h => source h i))
        (@Max.max (Finset E) (@Finset.instMax E
          (fun a b => Classical.propDecidable (a = b))) s.core
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
      simpa only [EdgeGame.edgeRemainder] using heR
    have heR'' := (@Finset.mem_sdiff E
      (fun a b => Classical.propDecidable (a = b))).mp heR'
    exact heR''.2 ((@Finset.mem_union E
      (fun a b => Classical.propDecidable (a = b))).mpr (Or.inl heA))
  have hTA_sub : TA ⊆ T := by
    intro h hh
    exact (Finset.mem_filter.mp hh).1
  have hTM_sub : TM ⊆ T := by
    intro h hh
    exact (Finset.mem_filter.mp hh).1
  have hdisj : Disjoint TA TM := by
    apply Finset.disjoint_left.mpr
    intro h hhA hhM
    have heA : source h i ∈ s.core := (Finset.mem_filter.mp hhA).2
    have heM : source h i ∈ s.matching := (Finset.mem_filter.mp hhM).2
    exact hmatching_core (source h i) heM heA
  have hTF_sub : TF ⊆ T := by
    intro h hh
    change h ∈ repeatedSeedBadCarrier T source i s ∪ TM at hh
    rcases Finset.mem_union.mp hh with hhbad | hhM
    · exact (Finset.mem_sdiff.mp hhbad).1
    · exact hTM_sub hhM
  have hpartition : TA ∪ TF = T := by
    ext h
    constructor
    · intro hh
      rcases Finset.mem_union.mp hh with hhA | hhF
      · exact hTA_sub hhA
      · exact hTF_sub hhF
    · intro hhT
      by_cases hhA : h ∈ TA
      · exact Finset.mem_union.mpr (Or.inl hhA)
      · apply Finset.mem_union.mpr
        right
        change h ∈ repeatedSeedBadCarrier T source i s ∪ TM
        by_cases hhM : h ∈ TM
        · exact Finset.mem_union.mpr (Or.inr hhM)
        · apply Finset.mem_union.mpr
          left
          exact Finset.mem_sdiff.mpr ⟨hhT, by
            intro hhU
            rcases Finset.mem_union.mp hhU with hhA' | hhM'
            · exact hhA hhA'
            · exact hhM hhM'⟩
  have hcardPartition : T.card = TA.card + TF.card := by
    rw [← hpartition]
    exact Finset.card_union_of_disjoint (by
      apply Finset.disjoint_left.mpr
      intro h hhA hhF
      change h ∈ repeatedSeedBadCarrier T source i s ∪ TM at hhF
      rcases Finset.mem_union.mp hhF with hhbad | hhM
      · exact (Finset.mem_sdiff.mp hhbad).2
          (Finset.mem_union.mpr (Or.inl hhA))
      · exact hmatching_core (source h i) (Finset.mem_filter.mp hhM).2
          (Finset.mem_filter.mp hhA).2)
  have hBsub : B0 ⊆ TF := by
    intro h hhB
    have hhT : h ∈ T := (Finset.mem_filter.mp hhB).1
    have heB : source h i ∈ s.border := (Finset.mem_filter.mp hhB).2
    have heS : source h i ∈ repeatedSeedSupport T (fun h => source h i) := by
      exact Finset.mem_image.mpr ⟨h, hhT, rfl⟩
    have heNotA : source h i ∉ s.core := by
      intro heA
      have heB' : source h i ∈ EdgeGame.edgeBoundary G
          (repeatedSeedSupport T (fun h => source h i)) s.core := by
        rw [← hborder']
        exact heB
      have heB'' := EdgeGame.edgeBoundary_subset_sdiff G
        (repeatedSeedSupport T (fun h => source h i)) s.core heB'
      have heB''_parts :
          source h i ∈ repeatedSeedSupport T (fun h => source h i) ∧
            source h i ∉ s.core := by
        simpa only [Finset.mem_sdiff] using heB''
      exact heB''_parts.2 heA
    have hnotCore : h ∉ TA := by
      intro hhA
      exact heNotA (Finset.mem_filter.mp hhA).2
    have hnotM : h ∉ TM := by
      intro hhM
      have heM : source h i ∈ s.matching := (Finset.mem_filter.mp hhM).2
      have heR := hmatch heM
      rw [hrem] at heR
      have heR' : source h i ∈
          @sdiff (Finset E) (@Finset.instSDiff E
            (fun a b => Classical.propDecidable (a = b)))
            (repeatedSeedSupport T (fun h => source h i))
            (@Max.max (Finset E) (@Finset.instMax E
              (fun a b => Classical.propDecidable (a = b))) s.core
              (EdgeGame.edgeBoundary G
                (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
        simpa only [EdgeGame.edgeRemainder] using heR
      exact (@Finset.mem_sdiff E
        (fun a b => Classical.propDecidable (a = b))).mp heR' |>.2
        ((@Finset.mem_union E
          (fun a b => Classical.propDecidable (a = b)) s.core
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) s.core)).mpr
          (Or.inr (by
            rw [← hborder']
            exact heB)))
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_sdiff.mpr ⟨hhT, by
      intro hh
      rcases Finset.mem_union.mp hh with hhA | hhM
      · exact hnotCore hhA
      · exact hnotM hhM⟩
  have hCeq : TF \ B0 = C0 := by
    ext h
    constructor
    · intro hh
      have hhTF := (Finset.mem_sdiff.mp hh).1
      have hhnotB := (Finset.mem_sdiff.mp hh).2
      have hhT : h ∈ T := hTF_sub hhTF
      have heS : source h i ∈ repeatedSeedSupport T (fun h => source h i) := by
        exact Finset.mem_image.mpr ⟨h, hhT, rfl⟩
      have heNotB : source h i ∉ s.border := by
        intro heB
        have hhB : h ∈ B0 := by
          exact Finset.mem_filter.mpr ⟨hhT, heB⟩
        exact hhnotB hhB
      have heC : source h i ∈ s.remainder := by
        change h ∈ repeatedSeedBadCarrier T source i s ∪ TM at hhTF
        rcases Finset.mem_union.mp hhTF with hhbad | hhM
        · have hhnotA : h ∉ TA := by
            intro hhA
            exact (Finset.mem_sdiff.mp hhbad).2 (Finset.mem_union.mpr (Or.inl hhA))
          have heNotA : source h i ∉ s.core := by
            intro heA
            exact hhnotA (Finset.mem_filter.mpr ⟨hhT, heA⟩)
          have heR' : source h i ∈
              @sdiff (Finset E) (@Finset.instSDiff E
                (fun a b => Classical.propDecidable (a = b)))
              (repeatedSeedSupport T (fun h => source h i))
              (@Max.max (Finset E) (@Finset.instMax E
                (fun a b => Classical.propDecidable (a = b))) s.core
                (EdgeGame.edgeBoundary G
                  (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
            refine (@Finset.mem_sdiff E
              (fun a b => Classical.propDecidable (a = b))).mpr ⟨heS, ?_⟩
            intro heU
            rcases (@Finset.mem_union E
              (fun a b => Classical.propDecidable (a = b)) s.core
              (EdgeGame.edgeBoundary G
                (repeatedSeedSupport T (fun h => source h i)) s.core)).mp heU with
              heA | heB
            · exact heNotA heA
            · apply heNotB
              have heB' : source h i ∈ s.border := by
                rw [hborder']
                exact heB
              exact heB'
          have heR : source h i ∈ EdgeGame.edgeRemainder G
              (repeatedSeedSupport T (fun h => source h i)) s.core := heR'
          rw [← hrem'] at heR
          exact heR
        · have heM : source h i ∈ s.matching := (Finset.mem_filter.mp hhM).2
          exact hmatch heM
      exact Finset.mem_filter.mpr ⟨hhT, heC⟩
    · intro hh
      have hhC := Finset.mem_filter.mp hh
      have hhT := hhC.1
      have heC := hhC.2
      have heS : source h i ∈ repeatedSeedSupport T (fun h => source h i) := by
        exact Finset.mem_image.mpr ⟨h, hhT, rfl⟩
      have heR' : source h i ∈
          @sdiff (Finset E) (@Finset.instSDiff E
            (fun a b => Classical.propDecidable (a = b)))
            (repeatedSeedSupport T (fun h => source h i))
            (@Max.max (Finset E) (@Finset.instMax E
              (fun a b => Classical.propDecidable (a = b))) s.core
              (EdgeGame.edgeBoundary G
                (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
        have heR : source h i ∈ s.remainder := heC
        rw [hrem'] at heR
        simpa only [EdgeGame.edgeRemainder] using heR
      have heNotA := (@Finset.mem_sdiff E
        (fun a b => Classical.propDecidable (a = b))).mp heR' |>.2
      have heNotB : source h i ∉ s.border := by
        intro heB
        have heB' : source h i ∈ EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) s.core := by
          rw [← hborder']
          exact heB
        exact (@Finset.mem_sdiff E
          (fun a b => Classical.propDecidable (a = b))).mp heR' |>.2
          ((@Finset.mem_union E
            (fun a b => Classical.propDecidable (a = b)) s.core
            (EdgeGame.edgeBoundary G
              (repeatedSeedSupport T (fun h => source h i)) s.core)).mpr
            (Or.inr heB'))
      have hnotA : h ∉ TA := by
        intro hhA
        exact heNotA ((@Finset.mem_union E
          (fun a b => Classical.propDecidable (a = b)) s.core
          (EdgeGame.edgeBoundary G
            (repeatedSeedSupport T (fun h => source h i)) s.core)).mpr
          (Or.inl (Finset.mem_filter.mp hhA).2))
      by_cases heM : source h i ∈ s.matching
      · have hhM : h ∈ TM := Finset.mem_filter.mpr ⟨hhT, heM⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hhM),
          fun hhB => by
            exact heNotB (Finset.mem_filter.mp hhB).2⟩
      · have hhbad : h ∈ repeatedSeedBadCarrier T source i s := by
          exact Finset.mem_sdiff.mpr ⟨hhT, by
            intro hhU
            rcases Finset.mem_union.mp hhU with hhA | hhM
            · exact hnotA hhA
            · exact heM (Finset.mem_filter.mp hhM).2⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hhbad),
          fun hhB => by
            have heB := (@Finset.mem_sdiff E
              (fun a b => Classical.propDecidable (a = b))).mp heR' |>.2
            have heB' : source h i ∈
                EdgeGame.edgeBoundary G
                  (repeatedSeedSupport T (fun h => source h i)) s.core := by
              rw [← hborder']
              exact (Finset.mem_filter.mp hhB).2
            exact heB ((@Finset.mem_union E
              (fun a b => Classical.propDecidable (a = b)) s.core
              (EdgeGame.edgeBoundary G
                (repeatedSeedSupport T (fun h => source h i)) s.core)).mpr
              (Or.inr heB'))⟩
  have hcardClean : (T.card : ℝ) - (B0.card : ℝ) ≤
      (TA.card : ℝ) + (C0.card : ℝ) := by
    have hdisjB : Disjoint B0 (TF \ B0) := by
      apply Finset.disjoint_left.mpr
      intro h hhB hhdiff
      exact (Finset.mem_sdiff.mp hhdiff).2 hhB
    have hunionB : B0 ∪ (TF \ B0) = TF := by
      ext h
      constructor
      · intro hh
        rcases Finset.mem_union.mp hh with hhB | hhdiff
        · exact hBsub hhB
        · exact (Finset.mem_sdiff.mp hhdiff).1
      · intro hhTF
        by_cases hhB : h ∈ B0
        · exact Finset.mem_union.mpr (Or.inl hhB)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hhTF, hhB⟩))
    have hcardTF : TF.card = B0.card + (TF \ B0).card := by
      calc
        TF.card = (B0 ∪ (TF \ B0)).card := by rw [hunionB]
        _ = B0.card + (TF \ B0).card :=
          Finset.card_union_of_disjoint hdisjB
    have hcardC : (TF \ B0).card = C0.card := by rw [hCeq]
    have hpart : T.card = TA.card + B0.card + C0.card := by
      rw [hcardPartition, hcardTF, hcardC]
      omega
    have hpartR : (T.card : ℝ) = (TA.card : ℝ) + B0.card + C0.card := by
      exact_mod_cast hpart
    linarith
  by_cases hsml : small T i
  · have hCbound := (hsmallCase hsml).2
    have hCbound' : (C0.card : ℝ) ≤ (d : ℝ) * (TM.card : ℝ) := by
      simpa [C0, TM, s] using hCbound
    have hclean : (T.card : ℝ) - (B0.card : ℝ) ≤
        (TA.card : ℝ) + (d : ℝ) * (TM.card : ℝ) := by
      linarith [hcardClean, hCbound']
    have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
    have hdalphage : (d : ℝ) ≤ (d : ℝ) * α := by
      nlinarith
    have hright : (TA.card : ℝ) + (d : ℝ) * (TM.card : ℝ) ≤
        (TA.card : ℝ) + (d : ℝ) * α * (TM.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hdalphage
        (Nat.cast_nonneg (TM.card))
      linarith
    simpa [hsml, TA, TM, s] using hclean.trans hright
  · have hratio := hratioCase hsml
    have hratio' : (TF.card : ℝ) ≤
        (d : ℝ) * α * (TM.card : ℝ) := by
      simpa [TF, TM, s] using hratio
    have hpart' : (T.card : ℝ) = (TA.card : ℝ) + (TF.card : ℝ) := by
      exact_mod_cast hcardPartition
    have hclean : (T.card : ℝ) ≤
        (TA.card : ℝ) + (d : ℝ) * α * (TM.card : ℝ) := by
      linarith [hpart', hratio']
    simpa [hsml, TA, TM, s] using hclean

/-- The Lemma 10 tree pays a round loss for a small border and a matching loss only when it
takes a matching transition. -/
theorem repeatedSeedLemma10GoodTailFrom_card_lower
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] [Nonempty A] [Nonempty B] {k : ℕ}
    (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (small : Finset E' → Fin k → Prop)
    {q d : ℕ} {η α δ : ℝ} (hq : 0 < q) (hd : 0 < d) (halpha : 1 < α)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      repeatedSeedLemma10StepSpec G T source i q d η α δ (small T i) (step T i)) :
    ∀ (start n : ℕ) (hstart : start + n ≤ k) (T : Finset E') (l : ℕ),
      (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ l * (T.card : ℝ) ≤
        (repeatedSeedGoodTailFrom source step start n hstart T l).card := by
  classical
  intro start n
  induction n generalizing start with
  | zero =>
      intro hstart T l hT
      have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
      have hdα : (0 : ℝ) < (d : ℝ) * α :=
        mul_pos hdreal (lt_trans zero_lt_one halpha)
      have hunit : (1 : ℝ) ≤ (d : ℝ) * α := by
        have hdone : (1 : ℝ) ≤ d := by
          exact_mod_cast (Nat.succ_le_iff.mpr hd)
        nlinarith [mul_le_mul_of_nonneg_right hdone
          (le_of_lt (lt_trans zero_lt_one halpha))]
      have hcoefle : (1 / ((d : ℝ) * α)) ^ l ≤ 1 := by
        exact pow_le_one₀ (le_of_lt (one_div_pos.mpr hdα))
          ((div_le_iff₀ hdα).2 (by nlinarith [hunit]))
      have hbase := mul_le_mul_of_nonneg_right hcoefle (Nat.cast_nonneg T.card)
      simpa [repeatedSeedGoodTailFrom] using hbase
  | succ n ih =>
      intro hstart T l hT
      by_cases hTempty : T.Nonempty
      · have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
        have hdα : (0 : ℝ) < (d : ℝ) * α :=
          mul_pos hdreal (lt_trans zero_lt_one halpha)
        have hγ : 0 ≤ 1 - δ := le_of_lt (sub_pos.mpr hδ1)
        let i : Fin k := ⟨start, by omega⟩
        let s := step T i
        let TA := repeatedSeedCoreCarrier T source i s
        let TM := repeatedSeedMatchingCarrier T source i s
        let gA := repeatedSeedGoodTailFrom source step (start + 1) n (by omega) TA l
        let gM := s.matching.biUnion (fun e =>
          repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
            (T.filter (fun h => source h i = e)) (l - 1))
        have hspec := hstep T i l hTempty hT
        have hlocal := repeatedSeedLemma10_clean_step_card_le G T source i step small
          hd halpha hspec
        rcases hspec with ⟨hcore', hborder', hrem', hmatch', hmatching, hwins, hsmall,
          hsmallCase, hratioCase, hshrink⟩
        have hcore : s.core ⊆ repeatedSeedSupport T (fun h => source h i) := by
          simpa [s] using hcore'
        have hmatch : s.matching ⊆ s.remainder := by
          simpa [s] using hmatch'
        have hrem : s.remainder = EdgeGame.edgeRemainder G
            (repeatedSeedSupport T (fun h => source h i)) s.core := by
          simpa [s] using hrem'
        have hmatching_core : ∀ e ∈ s.matching, e ∉ s.core := by
          intro e heM heA
          have heR := hmatch heM
          rw [hrem] at heR
          have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
              (fun a b => Classical.propDecidable (a = b)))
              (repeatedSeedSupport T (fun h => source h i))
              (@Max.max (Finset E) (@Finset.instMax E
                (fun a b => Classical.propDecidable (a = b))) s.core
                (EdgeGame.edgeBoundary G
                  (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
            simpa only [EdgeGame.edgeRemainder] using heR
          have heR'' := (@Finset.mem_sdiff E
            (fun a b => Classical.propDecidable (a = b))).mp heR'
          have hecore' : e ∈ @Max.max (Finset E) (@Finset.instMax E
              (fun a b => Classical.propDecidable (a = b))) s.core
              (EdgeGame.edgeBoundary G
                (repeatedSeedSupport T (fun h => source h i)) s.core) := by
            apply (@Finset.mem_union E
              (fun a b => Classical.propDecidable (a = b))).mpr
            exact Or.inl heA
          exact heR''.2 hecore'
        have hTA_sub : TA ⊆ T := by
          intro h hh
          exact (Finset.mem_filter.mp hh).1
        have hTM_sub : TM ⊆ T := by
          intro h hh
          exact (Finset.mem_filter.mp hh).1
        have hdisj : Disjoint TA TM := by
          apply Finset.disjoint_left.mpr
          intro h hhA hhM
          have heA : source h i ∈ s.core := (Finset.mem_filter.mp hhA).2
          have heM : source h i ∈ s.matching := (Finset.mem_filter.mp hhM).2
          exact hmatching_core (source h i) heM heA
        have hclean : (1 - δ) * (T.card : ℝ) ≤
            (TA.card : ℝ) + (d : ℝ) * α * (TM.card : ℝ) := by
          by_cases hsml : small T i
          · have hlocal' : (T.card : ℝ) -
                (repeatedSeedSmallBorderCarrier T source i (step T i)).card ≤
                (TA.card : ℝ) + (d : ℝ) * α * (TM.card : ℝ) := by
              simpa only [TA, TM, s, ite_eq_left hsml] using hlocal
            have hBsmall' :
                (repeatedSeedSmallBorderCarrier T source i (step T i)).card <
                  δ * (T.card : ℝ) := by
              simpa [s] using (hsmallCase hsml).1
            linarith
          · have hlocal' : (T.card : ℝ) ≤
                (TA.card : ℝ) + (d : ℝ) * α * (TM.card : ℝ) := by
              simpa only [TA, TM, s, ite_eq_right hsml, sub_zero] using hlocal
            have hγle : 1 - δ ≤ (1 : ℝ) := by linarith
            have hγT : (1 - δ) * (T.card : ℝ) ≤ (T.card : ℝ) := by
              simpa using mul_le_mul_of_nonneg_right hγle (Nat.cast_nonneg T.card)
            exact hγT.trans hlocal'
        have hTAcard : (TA.card : ℝ) < (q : ℝ) ^ (l + 1) := by
          exact lt_of_le_of_lt (by
            exact_mod_cast Finset.card_le_card hTA_sub) hT
        have hAih := ih (start + 1) (by omega) TA l hTAcard
        have hpair : (↑s.matching : Set E).PairwiseDisjoint
            (fun e => T.filter (fun h => source h i = e)) := by
          intro e he e' he' hne
          apply Finset.disjoint_left.mpr
          intro h hh hh'
          apply hne
          have heq : source h i = e := (Finset.mem_filter.mp hh).2
          have heq' : source h i = e' := (Finset.mem_filter.mp hh').2
          calc
            e = source h i := heq.symm
            _ = e' := heq'
        have hTMcardNat : TM.card =
            ∑ e ∈ s.matching, (T.filter (fun h => source h i = e)).card := by
          have hunion : s.matching.biUnion
              (fun e => T.filter (fun h => source h i = e)) = TM := by
            ext h
            simp [TM, repeatedSeedMatchingCarrier, and_comm, eq_comm]
          rw [← hunion, Finset.card_biUnion hpair]
        have hTMcard : (TM.card : ℝ) =
            ∑ e ∈ s.matching,
              ((T.filter (fun h => source h i = e)).card : ℝ) := by
          exact_mod_cast hTMcardNat
        have hmatching_empty_of_zero : l = 0 → s.matching = ∅ := by
          intro hlzero
          subst l
          ext e
          constructor
          · intro he
            have heR := hmatch he
            rw [hrem] at heR
            have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
                (fun a b => Classical.propDecidable (a = b)))
                (repeatedSeedSupport T (fun h => source h i))
                (@Max.max (Finset E) (@Finset.instMax E
                  (fun a b => Classical.propDecidable (a = b))) s.core
                  (EdgeGame.edgeBoundary G
                    (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
              simpa only [EdgeGame.edgeRemainder] using heR
            have heS := (@Finset.mem_sdiff E
              (fun a b => Classical.propDecidable (a = b))).mp heR' |>.1
            obtain ⟨r, hr, heq⟩ : ∃ r ∈ T, source r i = e := by
              simpa [repeatedSeedSupport] using Finset.mem_image.mp heS
            have hfiber_pos : 0 < (T.filter (fun h => source h i = e)).card :=
              Finset.card_pos.mpr ⟨r, by simp [hr, heq]⟩
            have hfiber_ge : (1 : ℝ) ≤
                ((T.filter (fun h => source h i = e)).card : ℝ) := by
              exact_mod_cast (Nat.succ_le_iff.mpr hfiber_pos)
            have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
            have hqle : (q : ℝ) ≤
                ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) := by
              calc
                (q : ℝ) = 1 * (q : ℝ) := by ring
                _ ≤ ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) :=
                  mul_le_mul_of_nonneg_right hfiber_ge (le_of_lt hqreal)
            have hTlt : (T.card : ℝ) < (q : ℝ) := by simpa using hT
            have hcontra := hshrink e he
            exact False.elim (by linarith)
          · intro he
            simp at he
        have hchild_lt : ∀ e ∈ s.matching,
            ((T.filter (fun h => source h i = e)).card : ℝ) <
              (q : ℝ) ^ ((l - 1) + 1) := by
          intro e he
          by_cases hlzero : l = 0
          · have hempty := hmatching_empty_of_zero hlzero
            rw [hempty] at he
            simp at he
          · have hshrink' := hshrink e he
            have hT' := hT
            rw [show l + 1 = ((l - 1) + 1) + 1 by omega, pow_succ] at hT'
            have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
            have hmul :
                ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) <
                  (q : ℝ) ^ ((l - 1) + 1) * (q : ℝ) :=
              lt_of_le_of_lt hshrink' hT'
            exact lt_of_mul_lt_mul_right hmul (le_of_lt hqreal)
        have hgMcardNat : gM.card =
            ∑ e ∈ s.matching,
              (repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
                (T.filter (fun h => source h i = e)) (l - 1)).card := by
          have hgoodpair : (↑s.matching : Set E).PairwiseDisjoint
              (fun e => repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
                (T.filter (fun h => source h i = e)) (l - 1)) := by
            intro e he e' he' hne
            apply Finset.disjoint_left.mpr
            intro h hh hh'
            have hh0 := repeatedSeedGoodTailFrom_subset source step (start + 1) n (by omega)
              (T.filter (fun h => source h i = e)) (l - 1) hh
            have hh0' := repeatedSeedGoodTailFrom_subset source step (start + 1) n (by omega)
              (T.filter (fun h => source h i = e')) (l - 1) hh'
            apply hne
            have heq : source h i = e := (Finset.mem_filter.mp hh0).2
            have heq' : source h i = e' := (Finset.mem_filter.mp hh0').2
            calc
              e = source h i := heq.symm
              _ = e' := heq'
          dsimp [gM]
          rw [Finset.card_biUnion hgoodpair]
        have hgMcard : (gM.card : ℝ) =
            ∑ e ∈ s.matching,
              ((repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
                (T.filter (fun h => source h i = e)) (l - 1)).card : ℝ) := by
          exact_mod_cast hgMcardNat
        have hMlower :
            (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ (l - 1) * (TM.card : ℝ) ≤ gM.card := by
          calc
            (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ (l - 1) * (TM.card : ℝ) =
                ∑ e ∈ s.matching,
                  (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ (l - 1) *
                    ((T.filter (fun h => source h i = e)).card : ℝ) := by
              rw [hTMcard, Finset.mul_sum]
            _ ≤ ∑ e ∈ s.matching,
                ((repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
                  (T.filter (fun h => source h i = e)) (l - 1)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro e he
              exact ih (start + 1) (by omega) (T.filter (fun h => source h i = e))
                (l - 1) (hchild_lt e he)
            _ = gM.card := hgMcard.symm
        have hgood_card :
            (repeatedSeedGoodTailFrom source step start (n + 1) hstart T l).card =
              gA.card + gM.card := by
          have hgood_disj : Disjoint gA gM := by
            apply Finset.disjoint_left.mpr
            intro h hhA hhM
            have hhA' := repeatedSeedGoodTailFrom_subset source step (start + 1) n (by omega)
              TA l hhA
            obtain ⟨e, he, hhchild⟩ := Finset.mem_biUnion.mp hhM
            have hhM' := repeatedSeedGoodTailFrom_subset source step (start + 1) n (by omega)
              (T.filter (fun h => source h i = e)) (l - 1) hhchild
            have heA : source h i ∈ s.core := (Finset.mem_filter.mp hhA').2
            have heM : source h i ∈ s.matching := by
              simpa [(Finset.mem_filter.mp hhM').2] using he
            exact hmatching_core (source h i) heM heA
          simpa [repeatedSeedGoodTailFrom, i, s, TA, gA, gM,
            repeatedSeedCoreCarrier] using
            (Finset.card_union_of_disjoint hgood_disj)
        have hcombine :
            (1 - δ) ^ (n + 1) * (1 / ((d : ℝ) * α)) ^ l * (T.card : ℝ) ≤
              (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ) +
                (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ (l - 1) * (TM.card : ℝ) := by
          by_cases hlzero : l = 0
          · have hmatchingEmpty := hmatching_empty_of_zero hlzero
            have hTMempty : TM = ∅ := by
              change repeatedSeedMatchingCarrier T source i s = ∅
              unfold repeatedSeedMatchingCarrier
              simp [hmatchingEmpty]
            have hclean0 : (1 - δ) * (T.card : ℝ) ≤ (TA.card : ℝ) := by
              simpa only [hTMempty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
                using hclean
            rw [hlzero, hTMempty]
            simp only [pow_zero, mul_one, Finset.card_empty, Nat.cast_zero,
              mul_zero, add_zero]
            calc
              (1 - δ) ^ (n + 1) * (T.card : ℝ) =
                  (1 - δ) ^ n * ((1 - δ) * (T.card : ℝ)) := by
                rw [pow_succ]
                ring
              _ ≤ (1 - δ) ^ n * (TA.card : ℝ) :=
                mul_le_mul_of_nonneg_left hclean0 (pow_nonneg hγ n)
          · have hl : l = (l - 1) + 1 := by omega
            have htrans :
                (1 / ((d : ℝ) * α)) ^ l * ((d : ℝ) * α) =
                  (1 / ((d : ℝ) * α)) ^ (l - 1) := by
              have hl' : l - 1 + 1 - 1 = l - 1 := by omega
              rw [hl, pow_succ]
              rw [hl']
              field_simp
            have hscaled := mul_le_mul_of_nonneg_left hclean
              (mul_nonneg (pow_nonneg hγ n)
                (pow_nonneg (one_div_nonneg.mpr (le_of_lt hdα)) l))
            calc
              (1 - δ) ^ (n + 1) * (1 / ((d : ℝ) * α)) ^ l * (T.card : ℝ) =
                  (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ l *
                    ((1 - δ) * (T.card : ℝ)) := by
                rw [pow_succ]
                ring
              _ ≤ (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ l *
                    ((TA.card : ℝ) + (d : ℝ) * α * (TM.card : ℝ)) := hscaled
              _ = (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ) +
                    (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ (l - 1) *
                      (TM.card : ℝ) := by
                calc
                  _ = (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ) +
                      (1 - δ) ^ n *
                        ((1 / ((d : ℝ) * α)) ^ l * ((d : ℝ) * α)) *
                          (TM.card : ℝ) := by ring
                  _ = (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ) +
                      (1 - δ) ^ n * (1 / ((d : ℝ) * α)) ^ (l - 1) *
                        (TM.card : ℝ) := by rw [htrans]
        rw [hgood_card, Nat.cast_add]
        exact hcombine.trans (add_le_add hAih hMlower)
      · have hTempty' : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTempty
        subst T
        simp [repeatedSeedGoodTailFrom]

/-- The common-seed tree retains one factor `1/(d*alpha)` only at a matching transition. -/
theorem repeatedSeedGoodTailFrom_card_lower
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] [Nonempty A] [Nonempty B] {k : ℕ}
    (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    {q d : ℕ} {η α : ℝ} (hq : 0 < q) (hd : 0 < d) (halpha : 1 < α)
    (hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      repeatedSeedStepSpec G T source i q d η α (step T i)) :
    ∀ (start n : ℕ) (hstart : start + n ≤ k) (T : Finset E') (l : ℕ),
      (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      (1 / ((d : ℝ) * α)) ^ l * (T.card : ℝ) ≤
        (repeatedSeedGoodTailFrom source step start n hstart T l).card := by
  intro start n
  induction n generalizing start with
  | zero =>
      intro hstart T l hT
      have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
      have hdα : (0 : ℝ) < (d : ℝ) * α :=
        mul_pos hdreal (lt_trans zero_lt_one halpha)
      have hunit : (1 : ℝ) ≤ (d : ℝ) * α := by
        have hdone : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_iff.mpr hd)
        nlinarith [mul_le_mul_of_nonneg_right hdone
          (le_of_lt (lt_trans zero_lt_one halpha))]
      have hcoefle : (1 / ((d : ℝ) * α)) ^ l ≤ 1 := by
        exact pow_le_one₀ (le_of_lt (one_div_pos.mpr hdα))
          ((div_le_iff₀ hdα).2 (by nlinarith [hunit]))
      simp only [repeatedSeedGoodTailFrom]
      exact (mul_le_mul_of_nonneg_right hcoefle (by positivity)).trans_eq (by ring)
  | succ n ih =>
      intro hstart T l hT
      by_cases hTempty : T.Nonempty
      ·
        have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
        have hdα : (0 : ℝ) < (d : ℝ) * α :=
          mul_pos hdreal (lt_trans zero_lt_one halpha)
        let i : Fin k := ⟨start, by omega⟩
        let s := step T i
        let TA := repeatedSeedCoreCarrier T source i s
        let TM := repeatedSeedMatchingCarrier T source i s
        let TF := repeatedSeedFirstTransitionCarrier T source i s
        let gA := repeatedSeedGoodTailFrom source step (start + 1) n (by omega) TA l
        let gM := s.matching.biUnion (fun e =>
          repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
            (T.filter (fun h => source h i = e)) (l - 1))
        have hs := hstep T i l hTempty hT
        rcases hs with ⟨hcore', hborder', hrem', hmatch', hmatching, hwins, hsmall,
          htransition, hshrink⟩
        have hcore : s.core ⊆ repeatedSeedSupport T (fun h => source h i) := by
          simpa [s] using hcore'
        have hmatch : s.matching ⊆ s.remainder := by
          simpa [s] using hmatch'
        have hrem : s.remainder = EdgeGame.edgeRemainder G
            (repeatedSeedSupport T (fun h => source h i)) s.core := by
          simpa [s] using hrem'
        have hmatching_core : ∀ e ∈ s.matching, e ∉ s.core := by
          intro e heM heA
          have heR := hmatch heM
          rw [hrem] at heR
          have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
              (fun a b => Classical.propDecidable (a = b)))
              (repeatedSeedSupport T (fun h => source h i))
              (@Max.max (Finset E) (@Finset.instMax E
                (fun a b => Classical.propDecidable (a = b))) s.core
                (EdgeGame.edgeBoundary G
                  (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
            simpa only [EdgeGame.edgeRemainder] using heR
          have heR'' := (@Finset.mem_sdiff E
            (fun a b => Classical.propDecidable (a = b))).mp heR'
          have hecore' : e ∈ @Max.max (Finset E) (@Finset.instMax E
              (fun a b => Classical.propDecidable (a = b))) s.core
              (EdgeGame.edgeBoundary G
                (repeatedSeedSupport T (fun h => source h i)) s.core) := by
            apply (@Finset.mem_union E
              (fun a b => Classical.propDecidable (a = b))).mpr
            exact Or.inl heA
          exact heR''.2 hecore'
        have hTA_sub : TA ⊆ T := by
          intro h hh
          exact (Finset.mem_filter.mp hh).1
        have hTM_sub : TM ⊆ T := by
          intro h hh
          exact (Finset.mem_filter.mp hh).1
        have hTF_sub : TF ⊆ T := by
          intro h hh
          change h ∈ repeatedSeedBadCarrier T source i s ∪
            repeatedSeedMatchingCarrier T source i s at hh
          rcases Finset.mem_union.mp hh with hhbad | hhM
          · exact (Finset.mem_sdiff.mp hhbad).1
          · exact (Finset.mem_filter.mp hhM).1
        have hdisj : Disjoint TA TF := by
          apply Finset.disjoint_left.mpr
          intro h hhA hhF
          have heA : source h i ∈ s.core := (Finset.mem_filter.mp hhA).2
          change h ∈ repeatedSeedBadCarrier T source i s ∪
            repeatedSeedMatchingCarrier T source i s at hhF
          rcases Finset.mem_union.mp hhF with hhbad | hhM
          · exact (Finset.mem_sdiff.mp hhbad).2
              (Finset.mem_union.mpr (Or.inl hhA))
          · exact hmatching_core (source h i) (Finset.mem_filter.mp hhM).2 heA
        have hpartition : TA ∪ TF = T := by
          ext h
          constructor
          · intro hh
            rcases Finset.mem_union.mp hh with hhA | hhF
            · exact hTA_sub hhA
            · exact hTF_sub hhF
          · intro hhT
            by_cases hhA : h ∈ TA
            · exact Finset.mem_union.mpr (Or.inl hhA)
            · apply Finset.mem_union.mpr
              right
              change h ∈ repeatedSeedBadCarrier T source i s ∪
                repeatedSeedMatchingCarrier T source i s
              by_cases hhM : h ∈ TM
              · exact Finset.mem_union.mpr (Or.inr hhM)
              · apply Finset.mem_union.mpr (Or.inl ?_)
                exact Finset.mem_sdiff.mpr ⟨hhT, by
                  intro hhU
                  rcases Finset.mem_union.mp hhU with hhA' | hhM'
                  · exact hhA hhA'
                  · exact hhM hhM'⟩
        have hcardNat : T.card = TA.card + TF.card := by
          rw [← hpartition]
          exact Finset.card_union_of_disjoint hdisj
        have hcard : (T.card : ℝ) = (TA.card : ℝ) + TF.card := by
          exact_mod_cast hcardNat
        have hTAcard : (TA.card : ℝ) < (q : ℝ) ^ (l + 1) := by
          exact lt_of_le_of_lt (by
            exact_mod_cast Finset.card_le_card hTA_sub) hT
        have hAih := ih (start + 1) (by omega) TA l hTAcard
        have hpair : (↑s.matching : Set E).PairwiseDisjoint
            (fun e => T.filter (fun h => source h i = e)) := by
          intro e he e' he' hne
          apply Finset.disjoint_left.mpr
          intro h hh hh'
          apply hne
          have heq : source h i = e := (Finset.mem_filter.mp hh).2
          have heq' : source h i = e' := (Finset.mem_filter.mp hh').2
          calc
            e = source h i := heq.symm
            _ = e' := heq'
        have hTMcardNat : TM.card =
            ∑ e ∈ s.matching, (T.filter (fun h => source h i = e)).card := by
          have hunion : s.matching.biUnion
              (fun e => T.filter (fun h => source h i = e)) = TM := by
            ext h
            simp [TM, repeatedSeedMatchingCarrier, and_comm, eq_comm]
          rw [← hunion, Finset.card_biUnion hpair]
        have hTMcard : (TM.card : ℝ) =
            ∑ e ∈ s.matching,
              ((T.filter (fun h => source h i = e)).card : ℝ) := by
          exact_mod_cast hTMcardNat
        have hmatching_empty_of_zero : l = 0 → s.matching = ∅ := by
          intro hlzero
          subst l
          ext e
          constructor
          · intro he
            have heR := hmatch he
            rw [hrem] at heR
            have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
                (fun a b => Classical.propDecidable (a = b)))
                (repeatedSeedSupport T (fun h => source h i))
                (@Max.max (Finset E) (@Finset.instMax E
                  (fun a b => Classical.propDecidable (a = b))) s.core
                  (EdgeGame.edgeBoundary G
                    (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
              simpa only [EdgeGame.edgeRemainder] using heR
            have heS : e ∈ repeatedSeedSupport T (fun h => source h i) :=
              (@Finset.mem_sdiff E
                (fun a b => Classical.propDecidable (a = b))).mp heR' |>.1
            obtain ⟨h, hhT, heq⟩ : ∃ h ∈ T, source h i = e := by
              simpa [repeatedSeedSupport] using Finset.mem_image.mp heS
            have hfiber : h ∈ T.filter (fun h' => source h' i = e) := by
              simp [hhT, heq]
            have hfiber_pos : 0 < (T.filter (fun h' => source h' i = e)).card :=
              Finset.card_pos.mpr ⟨h, hfiber⟩
            have hfiber_ge : (1 : ℝ) ≤
                (T.filter (fun h' => source h' i = e)).card := by
              exact_mod_cast (Nat.succ_le_iff.mpr hfiber_pos)
            have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
            have hqle : (q : ℝ) ≤
                ((T.filter (fun h' => source h' i = e)).card : ℝ) * (q : ℝ) := by
              calc
                (q : ℝ) = 1 * (q : ℝ) := by ring
                _ ≤ ((T.filter (fun h' => source h' i = e)).card : ℝ) * (q : ℝ) :=
                  mul_le_mul_of_nonneg_right hfiber_ge (le_of_lt hqreal)
            have hTlt : (T.card : ℝ) < (q : ℝ) := by simpa using hT
            have hcontra := hshrink e he
            exact (False.elim (by linarith))
          · intro he
            simp at he
        have hchild_lt : ∀ e ∈ s.matching,
            ((T.filter (fun h => source h i = e)).card : ℝ) <
              (q : ℝ) ^ ((l - 1) + 1) := by
          intro e he
          by_cases hlzero : l = 0
          · have hempty := hmatching_empty_of_zero hlzero
            rw [hempty] at he
            simp at he
          · have hshrink := hshrink e he
            have hT' := hT
            rw [show l + 1 = ((l - 1) + 1) + 1 by omega, pow_succ] at hT'
            have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
            have hmul :
                ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) <
                  (q : ℝ) ^ ((l - 1) + 1) * (q : ℝ) :=
              lt_of_le_of_lt hshrink hT'
            exact (lt_of_mul_lt_mul_right hmul (le_of_lt hqreal))
        have hgMcardNat : gM.card =
            ∑ e ∈ s.matching,
              (repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
                (T.filter (fun h => source h i = e)) (l - 1)).card := by
          have hgoodpair : (↑s.matching : Set E).PairwiseDisjoint
              (fun e => repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
                (T.filter (fun h => source h i = e)) (l - 1)) := by
            intro e he e' he' hne
            apply Finset.disjoint_left.mpr
            intro h hh hh'
            have hh0 := repeatedSeedGoodTailFrom_subset source step (start + 1) n (by omega)
              (T.filter (fun h => source h i = e)) (l - 1) hh
            have hh0' := repeatedSeedGoodTailFrom_subset source step (start + 1) n (by omega)
              (T.filter (fun h => source h i = e')) (l - 1) hh'
            apply hne
            have heq : source h i = e := (Finset.mem_filter.mp hh0).2
            have heq' : source h i = e' := (Finset.mem_filter.mp hh0').2
            calc
              e = source h i := heq.symm
              _ = e' := heq'
          dsimp [gM]
          rw [Finset.card_biUnion hgoodpair]
        have hgMcard : (gM.card : ℝ) =
            ∑ e ∈ s.matching,
              ((repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
                (T.filter (fun h => source h i = e)) (l - 1)).card : ℝ) := by
          exact_mod_cast hgMcardNat
        have hMlower :
            (1 / ((d : ℝ) * α)) ^ (l - 1) * (TM.card : ℝ) ≤ gM.card := by
          calc
            (1 / ((d : ℝ) * α)) ^ (l - 1) * (TM.card : ℝ) =
                ∑ e ∈ s.matching,
                  (1 / ((d : ℝ) * α)) ^ (l - 1) *
                    ((T.filter (fun h => source h i = e)).card : ℝ) := by
              rw [hTMcard, Finset.mul_sum]
            _ ≤ ∑ e ∈ s.matching,
                ((repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
                  (T.filter (fun h => source h i = e)) (l - 1)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro e he
              exact ih (start + 1) (by omega) (T.filter (fun h => source h i = e))
                (l - 1) (hchild_lt e he)
            _ = gM.card := hgMcard.symm
        have hgood_card :
            (repeatedSeedGoodTailFrom source step start (n + 1) hstart T l).card =
              gA.card + gM.card := by
          have hgood_disj : Disjoint gA gM := by
            apply Finset.disjoint_left.mpr
            intro h hhA hhM
            have hhA' := repeatedSeedGoodTailFrom_subset source step (start + 1) n (by omega)
              TA l hhA
            obtain ⟨e, he, hhchild⟩ := Finset.mem_biUnion.mp hhM
            have hhM' := repeatedSeedGoodTailFrom_subset source step (start + 1) n (by omega)
              (T.filter (fun h => source h i = e)) (l - 1) hhchild
            have heA : source h i ∈ s.core := (Finset.mem_filter.mp hhA').2
            have heM : source h i ∈ s.matching := by
              simpa [(Finset.mem_filter.mp hhM').2] using he
            exact hmatching_core (source h i) heM heA
          simpa [repeatedSeedGoodTailFrom, i, s, TA, gA, gM,
            repeatedSeedCoreCarrier] using
            (Finset.card_union_of_disjoint hgood_disj)
        have hpowTF :
            (1 / ((d : ℝ) * α)) ^ l * (TF.card : ℝ) =
              (1 / ((d : ℝ) * α)) ^ (l - 1) *
                ((1 / ((d : ℝ) * α)) * (TF.card : ℝ)) := by
          by_cases hlzero : l = 0
          · have hempty := hmatching_empty_of_zero hlzero
            have hTMempty : TM = ∅ := by
              change repeatedSeedMatchingCarrier T source i s = ∅
              unfold repeatedSeedMatchingCarrier
              simp [hempty]
            have htransition_card :
                (TF.card : ℝ) ≤ ((d : ℝ) * α) * (TM.card : ℝ) := by
              simpa [TF, TM] using htransition
            have hTFle : (TF.card : ℝ) ≤ 0 := by
              simpa [hTMempty] using htransition_card
            have hTFcard : TF.card = 0 := by
              have hTFzero : (TF.card : ℝ) = 0 :=
                le_antisymm hTFle (by positivity)
              exact_mod_cast hTFzero
            simp [hlzero, hTFcard]
          · have hl : l = (l - 1) + 1 := by omega
            calc
              (1 / ((d : ℝ) * α)) ^ l * (TF.card : ℝ) =
                  (1 / ((d : ℝ) * α)) ^ ((l - 1) + 1) * (TF.card : ℝ) := by
                exact congrArg (fun m : ℕ =>
                  (1 / ((d : ℝ) * α)) ^ m * (TF.card : ℝ)) hl
              _ = ((1 / ((d : ℝ) * α)) ^ (l - 1) *
                    (1 / ((d : ℝ) * α))) * (TF.card : ℝ) := by
                rw [pow_succ]
              _ = (1 / ((d : ℝ) * α)) ^ (l - 1) *
                  ((1 / ((d : ℝ) * α)) * (TF.card : ℝ)) := by ring
        have hcoef : 0 < (1 / ((d : ℝ) * α)) := one_div_pos.mpr hdα
        have hcombine :
            (1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ) +
                (1 / ((d : ℝ) * α)) ^ (l - 1) * (TM.card : ℝ) ≥
              (1 / ((d : ℝ) * α)) ^ l * (T.card : ℝ) := by
          have htransition_card :
              (TF.card : ℝ) ≤ ((d : ℝ) * α) * (TM.card : ℝ) := by
            simpa [TF, TM] using htransition
          have hratio :
              (1 / ((d : ℝ) * α)) * (TF.card : ℝ) ≤ (TM.card : ℝ) := by
            calc
              (1 / ((d : ℝ) * α)) * (TF.card : ℝ) ≤
                  (1 / ((d : ℝ) * α)) *
                    (((d : ℝ) * α) * (TM.card : ℝ)) := by
                exact mul_le_mul_of_nonneg_left htransition_card (le_of_lt hcoef)
              _ = (TM.card : ℝ) := by field_simp
          have hscaled := mul_le_mul_of_nonneg_left hratio
            (pow_nonneg (le_of_lt hcoef) (l - 1))
          calc
            (1 / ((d : ℝ) * α)) ^ l * (T.card : ℝ) =
                (1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ) +
                  (1 / ((d : ℝ) * α)) ^ l * (TF.card : ℝ) := by
              rw [hcard]
              ring
            _ = (1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ) +
                (1 / ((d : ℝ) * α)) ^ (l - 1) *
                  ((1 / ((d : ℝ) * α)) * (TF.card : ℝ)) := by
              rw [hpowTF]
            _ ≤ (1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ) +
                (1 / ((d : ℝ) * α)) ^ (l - 1) * (TM.card : ℝ) := by
              simpa [add_comm, add_left_comm, add_assoc] using
                (add_le_add_left hscaled
                  ((1 / ((d : ℝ) * α)) ^ l * (TA.card : ℝ)))
        rw [hgood_card]
        rw [Nat.cast_add]
        exact le_trans hcombine (add_le_add hAih hMlower)
      · have hTempty' : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTempty
        subst T
        simp [repeatedSeedGoodTailFrom]

/-- Continue an endpoint-local carrier from a current common carrier through a forward history. -/
noncomputable def repeatedSeedLeftContinuation
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) (start : ℕ) :
    (n : ℕ) → start + n ≤ k → Finset E' → (Fin k → X) → Finset E'
  | 0, _, T, _ => T
  | n + 1, hsn, T, xs =>
      let i : Fin k := ⟨start, by omega⟩
      let T' := repeatedSeedLeftBranchUpdate G T source i (step T i) (xs i)
      repeatedSeedLeftContinuation G source step (start + 1) n (by omega) T' xs

/-- The right-prover counterpart of `repeatedSeedLeftContinuation`. -/
noncomputable def repeatedSeedRightContinuation
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E]
    {k : ℕ} (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) (start : ℕ) :
    (n : ℕ) → start + n ≤ k → Finset E' → (Fin k → Y) → Finset E'
  | 0, _, T, _ => T
  | n + 1, hsn, T, ys =>
      let i : Fin k := ⟨start, by omega⟩
      let T' := repeatedSeedRightBranchUpdate G T source i (step T i) (ys i)
      repeatedSeedRightContinuation G source step (start + 1) n (by omega) T' ys

/-- Endpoint-local continuations depend only on the questions in the processed coordinate range. -/
theorem repeatedSeedLeftContinuation_congr_of_prefix
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) :
    ∀ (start n : ℕ) (hstart : start + n ≤ k) (T : Finset E')
      (xs ys : Fin k → X),
      (∀ m : Fin k, start ≤ m.val → m.val < start + n → xs m = ys m) →
      repeatedSeedLeftContinuation G source step start n hstart T xs =
        repeatedSeedLeftContinuation G source step start n hstart T ys := by
  intro start n
  induction n generalizing start with
  | zero =>
      intro hstart T xs ys hxy
      rfl
  | succ n ih =>
      intro hstart T xs ys hxy
      let i : Fin k := ⟨start, by omega⟩
      have hxi : xs i = ys i := hxy i (by simp [i]) (by simp [i])
      have hupdate :
          repeatedSeedLeftBranchUpdate G T source i (step T i) (xs i) =
            repeatedSeedLeftBranchUpdate G T source i (step T i) (ys i) := by
        rw [hxi]
      rw [show repeatedSeedLeftContinuation G source step start (n + 1) hstart T xs =
          repeatedSeedLeftContinuation G source step (start + 1) n (by omega)
            (repeatedSeedLeftBranchUpdate G T source i (step T i) (xs i)) xs by
              rfl]
      rw [hupdate]
      apply ih (start + 1) (by omega)
        (repeatedSeedLeftBranchUpdate G T source i (step T i) (ys i)) xs ys
      intro m hmstart hmend
      exact hxy m (by omega) (by omega)

/-- The right endpoint-local continuation has the same prefix congruence property. -/
theorem repeatedSeedRightContinuation_congr_of_prefix
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E) :
    ∀ (start n : ℕ) (hstart : start + n ≤ k) (T : Finset E')
      (xs ys : Fin k → Y),
      (∀ m : Fin k, start ≤ m.val → m.val < start + n → xs m = ys m) →
      repeatedSeedRightContinuation G source step start n hstart T xs =
        repeatedSeedRightContinuation G source step start n hstart T ys := by
  intro start n
  induction n generalizing start with
  | zero =>
      intro hstart T xs ys hxy
      rfl
  | succ n ih =>
      intro hstart T xs ys hxy
      let i : Fin k := ⟨start, by omega⟩
      have hxi : xs i = ys i := hxy i (by simp [i]) (by simp [i])
      have hupdate :
          repeatedSeedRightBranchUpdate G T source i (step T i) (xs i) =
            repeatedSeedRightBranchUpdate G T source i (step T i) (ys i) := by
        rw [hxi]
      rw [show repeatedSeedRightContinuation G source step start (n + 1) hstart T xs =
          repeatedSeedRightContinuation G source step (start + 1) n (by omega)
            (repeatedSeedRightBranchUpdate G T source i (step T i) (xs i)) xs by
              rfl]
      rw [hupdate]
      apply ih (start + 1) (by omega)
        (repeatedSeedRightBranchUpdate G T source i (step T i) (ys i)) xs ys
      intro m hmstart hmend
      exact hxy m (by omega) (by omega)

/-- A core edge makes either endpoint-local update equal the core carrier. -/
theorem repeatedSeedCoreLeftUpdate_eq
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E)
    {e : E} (he : e ∈ s.core) :
    repeatedSeedLeftBranchUpdate G T source i s (G.left e) =
      T.filter (fun h => source h i ∈ s.core) := by
  classical
  unfold repeatedSeedLeftBranchUpdate
  have hleftcore : ∃ e' ∈ s.core, G.left e' = G.left e := ⟨e, he, rfl⟩
  rw [dite_eq_left hleftcore]

theorem repeatedSeedCoreRightUpdate_eq
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E)
    {e : E} (he : e ∈ s.core) :
    repeatedSeedRightBranchUpdate G T source i s (G.right e) =
      T.filter (fun h => source h i ∈ s.core) := by
  classical
  unfold repeatedSeedRightBranchUpdate
  have hrightcore : ∃ e' ∈ s.core, G.right e' = G.right e := ⟨e, he, rfl⟩
  rw [dite_eq_left hrightcore]

/-- Matching disjointness makes the endpoint-local matching update equal one explicit fiber. -/
theorem repeatedSeedMatchingLeftUpdate_eq
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E)
    (hmatching : G.IsEdgeMatching s.matching)
    (hcoreLeft : ∀ e ∈ s.matching, ∀ e' ∈ s.core, G.left e' ≠ G.left e)
    {e : E} (he : e ∈ s.matching) :
    repeatedSeedLeftBranchUpdate G T source i s (G.left e) =
      T.filter (fun h => source h i = e) := by
  classical
  have hnotcore : ¬ ∃ e' ∈ s.core, G.left e' = G.left e := by
    rintro ⟨e', he', heq⟩
    exact hcoreLeft e he e' he' heq
  simp only [repeatedSeedLeftBranchUpdate, dite_eq_right hnotcore]
  have hmatchview : ∃ e' ∈ s.matching, G.left e' = G.left e := ⟨e, he, rfl⟩
  rw [dite_eq_left hmatchview]
  ext h
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hT, hem, hleft⟩
    have heq : source h i = e := by
      by_contra hne
      exact (hmatching hem he hne).1 hleft
    exact ⟨hT, heq⟩
  · rintro ⟨hT, heq⟩
    exact ⟨hT, by simpa [heq] using he, by simp [heq]⟩

theorem repeatedSeedMatchingRightUpdate_eq
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E)
    (i : Fin k) (s : RepeatedSeedStepData X Y A B E)
    (hmatching : G.IsEdgeMatching s.matching)
    (hcoreRight : ∀ e ∈ s.matching, ∀ e' ∈ s.core, G.right e' ≠ G.right e)
    {e : E} (he : e ∈ s.matching) :
    repeatedSeedRightBranchUpdate G T source i s (G.right e) =
      T.filter (fun h => source h i = e) := by
  classical
  have hnotcore : ¬ ∃ e' ∈ s.core, G.right e' = G.right e := by
    rintro ⟨e', he', heq⟩
    exact hcoreRight e he e' he' heq
  simp only [repeatedSeedRightBranchUpdate, dite_eq_right hnotcore]
  have hmatchview : ∃ e' ∈ s.matching, G.right e' = G.right e := ⟨e, he, rfl⟩
  rw [dite_eq_left hmatchview]
  ext h
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hT, hem, hright⟩
    have heq : source h i = e := by
      by_contra hne
      exact (hmatching hem he hne).2 hright
    exact ⟨hT, heq⟩
  · rintro ⟨hT, heq⟩
    exact ⟨hT, by simpa [heq] using he, by simp [heq]⟩

/-- The remainder condition separates every matching edge from the core at the left endpoint. -/
theorem repeatedSeedStep_core_left_disjoint
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (s : RepeatedSeedStepData X Y A B E)
    (hmatch : s.matching ⊆ s.remainder)
    (hrem : s.remainder = EdgeGame.edgeRemainder G
      (repeatedSeedSupport T (fun h => source h i)) s.core) :
    ∀ e ∈ s.matching, ∀ e' ∈ s.core, G.left e' ≠ G.left e := by
  intro e heM e' heA heeq
  have heR := hmatch heM
  rw [hrem] at heR
  have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
      (fun a b => Classical.propDecidable (a = b)))
      (repeatedSeedSupport T (fun h => source h i))
      (@Max.max (Finset E) (@Finset.instMax E
        (fun a b => Classical.propDecidable (a = b))) s.core
        (EdgeGame.edgeBoundary G
          (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
    simpa only [EdgeGame.edgeRemainder] using heR
  have heR'' := (@Finset.mem_sdiff E
    (fun a b => Classical.propDecidable (a = b))).mp heR'
  have heboundary : e ∈ EdgeGame.edgeBoundary G
      (repeatedSeedSupport T (fun h => source h i)) s.core := by
    apply Finset.mem_filter.mpr
    refine ⟨(@Finset.mem_sdiff E
      (fun a b => Classical.propDecidable (a = b))).mpr ⟨heR''.1, ?_⟩, ?_⟩
    · intro hecore
      exact heR''.2 ((@Finset.mem_union E
        (fun a b => Classical.propDecidable (a = b))).mpr (Or.inl hecore))
    · exact Or.inl ⟨e', heA, heeq.symm⟩
  exact heR''.2 ((@Finset.mem_union E
    (fun a b => Classical.propDecidable (a = b))).mpr (Or.inr heboundary))

/-- The right-endpoint counterpart of `repeatedSeedStep_core_left_disjoint`. -/
theorem repeatedSeedStep_core_right_disjoint
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (T : Finset E') (source : E' → Fin k → E) (i : Fin k)
    (s : RepeatedSeedStepData X Y A B E)
    (hmatch : s.matching ⊆ s.remainder)
    (hrem : s.remainder = EdgeGame.edgeRemainder G
      (repeatedSeedSupport T (fun h => source h i)) s.core) :
    ∀ e ∈ s.matching, ∀ e' ∈ s.core, G.right e' ≠ G.right e := by
  intro e heM e' heA heeq
  have heR := hmatch heM
  rw [hrem] at heR
  have heR' : e ∈ @sdiff (Finset E) (@Finset.instSDiff E
      (fun a b => Classical.propDecidable (a = b)))
      (repeatedSeedSupport T (fun h => source h i))
      (@Max.max (Finset E) (@Finset.instMax E
        (fun a b => Classical.propDecidable (a = b))) s.core
        (EdgeGame.edgeBoundary G
          (repeatedSeedSupport T (fun h => source h i)) s.core)) := by
    simpa only [EdgeGame.edgeRemainder] using heR
  have heR'' := (@Finset.mem_sdiff E
    (fun a b => Classical.propDecidable (a = b))).mp heR'
  have heboundary : e ∈ EdgeGame.edgeBoundary G
      (repeatedSeedSupport T (fun h => source h i)) s.core := by
    apply Finset.mem_filter.mpr
    refine ⟨(@Finset.mem_sdiff E
      (fun a b => Classical.propDecidable (a = b))).mpr ⟨heR''.1, ?_⟩, ?_⟩
    · intro hecore
      exact heR''.2 ((@Finset.mem_union E
        (fun a b => Classical.propDecidable (a = b))).mpr (Or.inl hecore))
    · exact Or.inr ⟨e', heA, heeq.symm⟩
  exact heR''.2 ((@Finset.mem_union E
    (fun a b => Classical.propDecidable (a = b))).mpr (Or.inr heboundary))

/-- The forward good-tail carrier feeds the endpoint-local history rules on every retained seed. -/
theorem repeatedSeedGoodTail_history_accepts
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [DecidableEq E] {k : ℕ}
    (G : EdgeGame X Y A B E) (source : E' → Fin k → E)
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    {q : ℕ} (hq : 0 < q)
    (hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      (step T i).remainder = EdgeGame.edgeRemainder G
          (repeatedSeedSupport T (fun h => source h i)) (step T i).core ∧
        (step T i).matching ⊆ (step T i).remainder ∧
        G.IsEdgeMatching (step T i).matching ∧
        (∀ e ∈ (step T i).core ∪ (step T i).matching,
          G.wins e ((step T i).strategy.1 (G.left e))
            ((step T i).strategy.2 (G.right e))) ∧
        (∀ e ∈ (step T i).matching,
          ((T.filter (fun h => source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card)) :
    ∀ (start n : ℕ) (hstart : start + n ≤ k) (T : Finset E') (l : ℕ)
      (_hT : (T.card : ℝ) < (q : ℝ) ^ (l + 1)) (h : E'),
      h ∈ repeatedSeedGoodTailFrom source step start n hstart T l →
      ∀ (j : ℕ) (hj : j < n),
        G.accept (source h ⟨start + j, by omega⟩)
          ((step (repeatedSeedLeftContinuation G source step start j (by omega) T
              (fun m => G.left (source h m)))
              ⟨start + j, by omega⟩).strategy.1
            (G.left (source h ⟨start + j, by omega⟩)))
          ((step (repeatedSeedRightContinuation G source step start j (by omega) T
              (fun m => G.right (source h m)))
              ⟨start + j, by omega⟩).strategy.2
            (G.right (source h ⟨start + j, by omega⟩))) := by
  intro start n
  induction n generalizing start with
  | zero =>
      intro hstart T l hT h hgood j hj
      omega
  | succ n ih =>
      intro hstart T l hT h hgood j hj
      have hgoodT : h ∈ T :=
        repeatedSeedGoodTailFrom_subset source step start (n + 1) hstart T l hgood
      have hTnonempty : T.Nonempty := ⟨h, hgoodT⟩
      let i : Fin k := ⟨start, by omega⟩
      let s := step T i
      let TA := T.filter (fun h' => source h' i ∈ s.core)
      let gA := repeatedSeedGoodTailFrom source step (start + 1) n (by omega) TA l
      let gM := s.matching.biUnion (fun e =>
        repeatedSeedGoodTailFrom source step (start + 1) n (by omega)
          (T.filter (fun h' => source h' i = e)) (l - 1))
      have hs := hstep T i l hTnonempty hT
      rcases hs with ⟨hrem, hmatch, hmatching, hwins, hshrink⟩
      have hleftDisj := repeatedSeedStep_core_left_disjoint G T source i s hmatch hrem
      have hrightDisj := repeatedSeedStep_core_right_disjoint G T source i s hmatch hrem
      have hh : h ∈ gA ∪ gM := by
        simpa [repeatedSeedGoodTailFrom, i, s, TA, gA, gM] using hgood
      rcases Finset.mem_union.mp hh with hhA | hhM
      · have hhA' := repeatedSeedGoodTailFrom_subset source step
          (start + 1) n (by omega) TA l hhA
        have hecore : source h i ∈ s.core := (Finset.mem_filter.mp hhA').2
        have hleftUpdate := repeatedSeedCoreLeftUpdate_eq G T source i s hecore
        have hrightUpdate := repeatedSeedCoreRightUpdate_eq G T source i s hecore
        cases j with
        | zero =>
            have hwin := hwins (source h i) (Finset.mem_union.mpr (Or.inl hecore))
            change G.accept (source h i)
              ((step T i).strategy.1 (G.left (source h i)))
              ((step T i).strategy.2 (G.right (source h i))) at hwin
            simpa [repeatedSeedLeftContinuation, repeatedSeedRightContinuation, i, s]
              using hwin
        | succ j =>
            have hj' : j < n := by omega
            have hTAcard : (TA.card : ℝ) < (q : ℝ) ^ (l + 1) := by
              exact lt_of_le_of_lt (by
                exact_mod_cast Finset.card_le_card (by
                  intro h' hh'
                  exact (Finset.mem_filter.mp hh').1)) hT
            have hchild := ih (start + 1) (by omega) TA l hTAcard h hhA j hj'
            have hleftsucc :
                repeatedSeedLeftContinuation G source step start (j + 1) (by omega) T
                    (fun m => G.left (source h m)) =
                  repeatedSeedLeftContinuation G source step (start + 1) j (by omega)
                    (repeatedSeedLeftBranchUpdate G T source i (step T i)
                      (G.left (source h i))) (fun m => G.left (source h m)) := by
              simp [repeatedSeedLeftContinuation, i]
            have hrightsucc :
                repeatedSeedRightContinuation G source step start (j + 1) (by omega) T
                    (fun m => G.right (source h m)) =
                  repeatedSeedRightContinuation G source step (start + 1) j (by omega)
                    (repeatedSeedRightBranchUpdate G T source i (step T i)
                      (G.right (source h i))) (fun m => G.right (source h m)) := by
              simp [repeatedSeedRightContinuation, i]
            have hleftUpdate0 :
                repeatedSeedLeftBranchUpdate G T source ⟨start, by omega⟩
                    (step T ⟨start, by omega⟩)
                    (G.left (source h ⟨start, by omega⟩)) = TA := by
              simpa [i, s] using hleftUpdate
            have hrightUpdate0 :
                repeatedSeedRightBranchUpdate G T source ⟨start, by omega⟩
                    (step T ⟨start, by omega⟩)
                    (G.right (source h ⟨start, by omega⟩)) = TA := by
              simpa [i, s] using hrightUpdate
            rw [hleftsucc, hrightsucc, hleftUpdate0, hrightUpdate0]
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchild
      · obtain ⟨e, he, hhchild⟩ := Finset.mem_biUnion.mp hhM
        have hhchild' := repeatedSeedGoodTailFrom_subset source step
          (start + 1) n (by omega)
          (T.filter (fun h' => source h' i = e)) (l - 1) hhchild
        have heq : source h i = e := (Finset.mem_filter.mp hhchild').2
        have heM : source h i ∈ s.matching := by simpa [heq] using he
        have hleftUpdate := repeatedSeedMatchingLeftUpdate_eq G T source i s hmatching
          hleftDisj heM
        have hrightUpdate := repeatedSeedMatchingRightUpdate_eq G T source i s hmatching
          hrightDisj heM
        by_cases hlzero : l = 0
        · subst l
          have hfiber_pos :
              0 < (T.filter (fun h' => source h' i = e)).card :=
            Finset.card_pos.mpr ⟨h, hhchild'⟩
          have hfiber_ge : (1 : ℝ) ≤
              (T.filter (fun h' => source h' i = e)).card := by
            exact_mod_cast (Nat.succ_le_iff.mpr hfiber_pos)
          have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
          have hqle : (q : ℝ) ≤
              ((T.filter (fun h' => source h' i = e)).card : ℝ) * (q : ℝ) := by
            calc
              (q : ℝ) = 1 * (q : ℝ) := by ring
              _ ≤ ((T.filter (fun h' => source h' i = e)).card : ℝ) * (q : ℝ) :=
                mul_le_mul_of_nonneg_right hfiber_ge (le_of_lt hqreal)
          have hTlt : (T.card : ℝ) < (q : ℝ) := by simpa using hT
          have hcontra := hshrink e he
          exact (False.elim (by linarith))
        · have hT' := hT
          rw [show l + 1 = ((l - 1) + 1) + 1 by omega, pow_succ] at hT'
          have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
          have hmul :
              ((T.filter (fun h' => source h' i = e)).card : ℝ) * (q : ℝ) <
                (q : ℝ) ^ ((l - 1) + 1) * (q : ℝ) :=
            lt_of_le_of_lt (hshrink e he) hT'
          have hchild_lt :
              ((T.filter (fun h' => source h' i = e)).card : ℝ) <
                (q : ℝ) ^ ((l - 1) + 1) :=
            lt_of_mul_lt_mul_right hmul (le_of_lt hqreal)
          have hleftUpdate' :
              repeatedSeedLeftBranchUpdate G T source i s (G.left (source h i)) =
                T.filter (fun h' => source h' i = e) := by
            simpa [heq] using hleftUpdate
          have hrightUpdate' :
              repeatedSeedRightBranchUpdate G T source i s (G.right (source h i)) =
                T.filter (fun h' => source h' i = e) := by
            simpa [heq] using hrightUpdate
          cases j with
          | zero =>
              have hwin := hwins (source h i) (Finset.mem_union.mpr (Or.inr heM))
              change G.accept (source h i)
                ((step T i).strategy.1 (G.left (source h i)))
                ((step T i).strategy.2 (G.right (source h i))) at hwin
              simpa [repeatedSeedLeftContinuation, repeatedSeedRightContinuation, i, s]
                using hwin
          | succ j =>
              have hj' : j < n := by omega
              have hchild := ih (start + 1) (by omega)
                (T.filter (fun h' => source h' i = e)) (l - 1) hchild_lt h hhchild j hj'
              have hleftsucc :
                  repeatedSeedLeftContinuation G source step start (j + 1) (by omega) T
                      (fun m => G.left (source h m)) =
                    repeatedSeedLeftContinuation G source step (start + 1) j (by omega)
                      (repeatedSeedLeftBranchUpdate G T source i (step T i)
                        (G.left (source h i))) (fun m => G.left (source h m)) := by
                simp [repeatedSeedLeftContinuation, i]
              have hrightsucc :
                  repeatedSeedRightContinuation G source step start (j + 1) (by omega) T
                      (fun m => G.right (source h m)) =
                    repeatedSeedRightContinuation G source step (start + 1) j (by omega)
                      (repeatedSeedRightBranchUpdate G T source i (step T i)
                        (G.right (source h i))) (fun m => G.right (source h m)) := by
                simp [repeatedSeedRightContinuation, i]
              have hleftUpdate0 :
                  repeatedSeedLeftBranchUpdate G T source ⟨start, by omega⟩
                      (step T ⟨start, by omega⟩)
                      (G.left (source h ⟨start, by omega⟩)) =
                    T.filter (fun h' => source h' i = e) := by
                simpa [i, s] using hleftUpdate'
              have hrightUpdate0 :
                  repeatedSeedRightBranchUpdate G T source ⟨start, by omega⟩
                      (step T ⟨start, by omega⟩)
                      (G.right (source h ⟨start, by omega⟩)) =
                    T.filter (fun h' => source h' i = e) := by
                simpa [i, s] using hrightUpdate'
              rw [hleftsucc, hrightsucc, hleftUpdate0, hrightUpdate0]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchild

/-- A finite good-tail carrier gives a repeated-game value ratio once its endpoint-local history
rules accept every retained seed.  Both the Theorem 1 ratio tree and the Lemma 10 small-border
tree are converted into value bounds through this lemma. -/
theorem repeatedSeed_value_ge_card_ratio_of_history
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [Nonempty E'] [DecidableEq E] [Nonempty A] [Nonempty B] {k : ℕ}
    (G : EdgeGame X Y A B E) (R : EdgeGame.RepeatedEdgeGame G k E')
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    {q : ℕ} (hq : 0 < q) (Good : Finset E') (L : ℕ)
    (hroot : (Fintype.card E' : ℝ) < (q : ℝ) ^ (L + 1))
    (hGood : ∀ h ∈ Good,
      h ∈ repeatedSeedGoodTailFrom R.source step 0 k (by omega)
        (Finset.univ : Finset E') L)
    (hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      (step T i).remainder = EdgeGame.edgeRemainder G
          (repeatedSeedSupport T (fun h => R.source h i)) (step T i).core ∧
        (step T i).matching ⊆ (step T i).remainder ∧
        G.IsEdgeMatching (step T i).matching ∧
        (∀ e ∈ (step T i).core ∪ (step T i).matching,
          G.wins e ((step T i).strategy.1 (G.left e))
            ((step T i).strategy.2 (G.right e))) ∧
        (∀ e ∈ (step T i).matching,
          ((T.filter (fun h => R.source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card))
    {c : ℝ} (hGoodCard : c * (Fintype.card E' : ℝ) ≤ Good.card) :
    c ≤ R.H.value := by
  let leftRule : ∀ i : Fin k, (Fin i.val → X) → X → A := fun i xs x =>
    (step
      (repeatedSeedLeftContinuation G R.source step 0 i.val (by omega)
        (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then xs ⟨m.val, hm⟩ else x)) i).strategy.1 x
  let rightRule : ∀ i : Fin k, (Fin i.val → Y) → Y → B := fun i ys y =>
    (step
      (repeatedSeedRightContinuation G R.source step 0 i.val (by omega)
        (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then ys ⟨m.val, hm⟩ else y)) i).strategy.2 y
  have hcoord : ∀ h ∈ Good, ∀ i,
      G.accept (R.source h i)
        (leftRule i (EdgeGame.historyPrefix i (R.H.left h)) (R.H.left h i))
        (rightRule i (EdgeGame.historyPrefix i (R.H.right h)) (R.H.right h i)) := by
    intro h hh i
    have hhist := repeatedSeedGoodTail_history_accepts G R.source step hq hstep
      0 k (by omega) (Finset.univ : Finset E') L hroot h (hGood h hh) i.val (by omega)
    have hleftcongr :
        repeatedSeedLeftContinuation G R.source step 0 i.val (by omega)
            (Finset.univ : Finset E')
            (fun m => if hm : m.val < i.val then
              (EdgeGame.historyPrefix i (R.H.left h)) ⟨m.val, hm⟩
              else R.H.left h i) =
          repeatedSeedLeftContinuation G R.source step 0 i.val (by omega)
            (Finset.univ : Finset E') (fun m => G.left (R.source h m)) := by
      apply repeatedSeedLeftContinuation_congr_of_prefix G R.source step 0 i.val
        (by omega) (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then
          (EdgeGame.historyPrefix i (R.H.left h)) ⟨m.val, hm⟩
          else R.H.left h i)
        (fun m => G.left (R.source h m))
      intro m _ hm
      have hm' : m.val < i.val := by omega
      rw [dite_eq_left hm']
      simpa [EdgeGame.historyPrefix, Fin.ext_iff] using
        R.left_eq h ⟨m.val, m.isLt⟩
    have hrightcongr :
        repeatedSeedRightContinuation G R.source step 0 i.val (by omega)
            (Finset.univ : Finset E')
            (fun m => if hm : m.val < i.val then
              (EdgeGame.historyPrefix i (R.H.right h)) ⟨m.val, hm⟩
              else R.H.right h i) =
          repeatedSeedRightContinuation G R.source step 0 i.val (by omega)
            (Finset.univ : Finset E') (fun m => G.right (R.source h m)) := by
      apply repeatedSeedRightContinuation_congr_of_prefix G R.source step 0 i.val
        (by omega) (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then
          (EdgeGame.historyPrefix i (R.H.right h)) ⟨m.val, hm⟩
          else R.H.right h i)
        (fun m => G.right (R.source h m))
      intro m _ hm
      have hm' : m.val < i.val := by omega
      rw [dite_eq_left hm']
      simpa [EdgeGame.historyPrefix, Fin.ext_iff] using
        R.right_eq h ⟨m.val, m.isLt⟩
    change G.accept (R.source h i)
      ((step (repeatedSeedLeftContinuation G R.source step 0 i.val (by omega)
        (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then
          (EdgeGame.historyPrefix i (R.H.left h)) ⟨m.val, hm⟩
          else R.H.left h i)) i).strategy.1 (R.H.left h i))
      ((step (repeatedSeedRightContinuation G R.source step 0 i.val (by omega)
        (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then
          (EdgeGame.historyPrefix i (R.H.right h)) ⟨m.val, hm⟩
          else R.H.right h i)) i).strategy.2 (R.H.right h i))
    rw [hleftcongr, hrightcongr, R.left_eq, R.right_eq]
    simpa [Fin.ext_iff] using hhist
  have hratio := EdgeGame.value_ge_card_ratio_of_history_rules R Good leftRule rightRule hcoord
  have hcardpos : (0 : ℝ) < Fintype.card E' := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty E')
  have hlower : c ≤ (Good.card : ℝ) / (Fintype.card E' : ℝ) := by
    apply (le_div_iff₀ hcardpos).2
    nlinarith [hGoodCard]
  exact hlower.trans hratio

/-- The history lift: a valid finite step rule and the forward common-seed tree give
the corresponding repeated-game value ratio.  The rest of the Feige–Kilian argument builds
the finite step rule and verifies its numerical parameters. -/
theorem repeatedSeed_value_ge_integer_tree_ratio
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [Nonempty E'] [DecidableEq E] [Nonempty A] [Nonempty B] {k : ℕ}
    (G : EdgeGame X Y A B E) (R : EdgeGame.RepeatedEdgeGame G k E')
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    {q d : ℕ} {η α : ℝ} (hq : 0 < q) (hd : 0 < d) (halpha : 1 < α)
    (hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      repeatedSeedStepSpec G T R.source i q d η α (step T i))
    {L : ℕ} (hroot : (Fintype.card E' : ℝ) < (q : ℝ) ^ (L + 1)) :
    (1 / ((d : ℝ) * α)) ^ L ≤ R.H.value := by
  let Good : Finset E' := repeatedSeedGood R.source step L
  let leftRule : ∀ i : Fin k, (Fin i.val → X) → X → A := fun i xs x =>
    (step
      (repeatedSeedLeftContinuation G R.source step 0 i.val (by omega)
        (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then xs ⟨m.val, hm⟩ else x)) i).strategy.1 x
  let rightRule : ∀ i : Fin k, (Fin i.val → Y) → Y → B := fun i ys y =>
    (step
      (repeatedSeedRightContinuation G R.source step 0 i.val (by omega)
        (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then ys ⟨m.val, hm⟩ else y)) i).strategy.2 y
  have hGoodCard :
      (1 / ((d : ℝ) * α)) ^ L * (Fintype.card E' : ℝ) ≤ Good.card := by
    have htree := repeatedSeedGoodTailFrom_card_lower G R.source step hq hd halpha hstep
      0 k (by omega) (Finset.univ : Finset E') L (by simpa [Good] using hroot)
    simpa [Good, repeatedSeedGood] using htree
  have hhistoryStep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      (step T i).remainder = EdgeGame.edgeRemainder G
          (repeatedSeedSupport T (fun h => R.source h i)) (step T i).core ∧
        (step T i).matching ⊆ (step T i).remainder ∧
        G.IsEdgeMatching (step T i).matching ∧
        (∀ e ∈ (step T i).core ∪ (step T i).matching,
          G.wins e ((step T i).strategy.1 (G.left e))
            ((step T i).strategy.2 (G.right e))) ∧
        (∀ e ∈ (step T i).matching,
          ((T.filter (fun h => R.source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card) := by
    intro T i l hT hTl
    have hs := hstep T i l hT hTl
    rcases hs with ⟨_hcore, _hborder, hrem, hmatch, hmatching, hwins, _hsoft,
      _htransition, hshrink⟩
    exact ⟨hrem, hmatch, hmatching, hwins, hshrink⟩
  have hcoord : ∀ h ∈ Good, ∀ i,
      G.accept (R.source h i)
        (leftRule i (EdgeGame.historyPrefix i (R.H.left h)) (R.H.left h i))
        (rightRule i (EdgeGame.historyPrefix i (R.H.right h)) (R.H.right h i)) := by
    intro h hh i
    have hhist := repeatedSeedGoodTail_history_accepts G R.source step hq hhistoryStep
      0 k (by omega) (Finset.univ : Finset E') L
      (by simpa [Good, repeatedSeedGood] using hroot) h
      (by simpa [Good, repeatedSeedGood] using hh) i.val (by omega)
    have hleftcongr :
        repeatedSeedLeftContinuation G R.source step 0 i.val (by omega)
            (Finset.univ : Finset E')
            (fun m => if hm : m.val < i.val then
              (EdgeGame.historyPrefix i (R.H.left h)) ⟨m.val, hm⟩
              else R.H.left h i) =
          repeatedSeedLeftContinuation G R.source step 0 i.val (by omega)
            (Finset.univ : Finset E') (fun m => G.left (R.source h m)) := by
      apply repeatedSeedLeftContinuation_congr_of_prefix G R.source step 0 i.val
        (by omega) (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then
          (EdgeGame.historyPrefix i (R.H.left h)) ⟨m.val, hm⟩
          else R.H.left h i)
        (fun m => G.left (R.source h m))
      intro m _ hm
      have hm' : m.val < i.val := by omega
      rw [dite_eq_left hm']
      simpa [EdgeGame.historyPrefix, Fin.ext_iff] using
        R.left_eq h ⟨m.val, m.isLt⟩
    have hrightcongr :
        repeatedSeedRightContinuation G R.source step 0 i.val (by omega)
            (Finset.univ : Finset E')
            (fun m => if hm : m.val < i.val then
              (EdgeGame.historyPrefix i (R.H.right h)) ⟨m.val, hm⟩
              else R.H.right h i) =
          repeatedSeedRightContinuation G R.source step 0 i.val (by omega)
            (Finset.univ : Finset E') (fun m => G.right (R.source h m)) := by
      apply repeatedSeedRightContinuation_congr_of_prefix G R.source step 0 i.val
        (by omega) (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then
          (EdgeGame.historyPrefix i (R.H.right h)) ⟨m.val, hm⟩
          else R.H.right h i)
        (fun m => G.right (R.source h m))
      intro m _ hm
      have hm' : m.val < i.val := by omega
      rw [dite_eq_left hm']
      simpa [EdgeGame.historyPrefix, Fin.ext_iff] using
        R.right_eq h ⟨m.val, m.isLt⟩
    change G.accept (R.source h i)
      ((step (repeatedSeedLeftContinuation G R.source step 0 i.val (by omega)
        (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then
          (EdgeGame.historyPrefix i (R.H.left h)) ⟨m.val, hm⟩
          else R.H.left h i)) i).strategy.1 (R.H.left h i))
      ((step (repeatedSeedRightContinuation G R.source step 0 i.val (by omega)
        (Finset.univ : Finset E')
        (fun m => if hm : m.val < i.val then
          (EdgeGame.historyPrefix i (R.H.right h)) ⟨m.val, hm⟩
          else R.H.right h i)) i).strategy.2 (R.H.right h i))
    rw [hleftcongr, hrightcongr, R.left_eq, R.right_eq]
    simpa [Fin.ext_iff] using hhist
  have hratio := EdgeGame.value_ge_card_ratio_of_history_rules R Good leftRule rightRule hcoord
  have hcardpos : (0 : ℝ) < Fintype.card E' := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty E')
  have hlower : (1 / ((d : ℝ) * α)) ^ L ≤
      (Good.card : ℝ) / (Fintype.card E' : ℝ) := by
    apply (le_div_iff₀ hcardpos).2
    nlinarith [hGoodCard]
  exact hlower.trans hratio

/-- The Lemma 10 small-border tree lifts to the corresponding sequential repeated-game value
ratio.  The round-loss factor is kept explicit until the finite parameter calculation below. -/
theorem repeatedSeed_value_ge_integer_tree_ratio_lemma10
    {X Y A B E E' : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
    [Fintype E'] [Nonempty E'] [DecidableEq E] [Nonempty A] [Nonempty B] {k : ℕ}
    (G : EdgeGame X Y A B E) (R : EdgeGame.RepeatedEdgeGame G k E')
    (step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E)
    (small : Finset E' → Fin k → Prop)
    {q d : ℕ} {η α δ : ℝ} (hq : 0 < q) (hd : 0 < d) (halpha : 1 < α)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      repeatedSeedLemma10StepSpec G T R.source i q d η α δ (small T i) (step T i))
    {L : ℕ} (hroot : (Fintype.card E' : ℝ) < (q : ℝ) ^ (L + 1)) :
    (1 - δ) ^ k * (1 / ((d : ℝ) * α)) ^ L ≤ R.H.value := by
  let Good : Finset E' := repeatedSeedGood R.source step L
  have hGoodCard :
      (1 - δ) ^ k * (1 / ((d : ℝ) * α)) ^ L * (Fintype.card E' : ℝ) ≤ Good.card := by
    have htree := repeatedSeedLemma10GoodTailFrom_card_lower G R.source step small hq hd halpha
      hδ hδ1 hstep 0 k (by omega) (Finset.univ : Finset E') L
      (by simpa [Good] using hroot)
    simpa [Good, repeatedSeedGood] using htree
  have hhistoryStep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      (step T i).remainder = EdgeGame.edgeRemainder G
          (repeatedSeedSupport T (fun h => R.source h i)) (step T i).core ∧
        (step T i).matching ⊆ (step T i).remainder ∧
        G.IsEdgeMatching (step T i).matching ∧
        (∀ e ∈ (step T i).core ∪ (step T i).matching,
          G.wins e ((step T i).strategy.1 (G.left e))
            ((step T i).strategy.2 (G.right e))) ∧
        (∀ e ∈ (step T i).matching,
          ((T.filter (fun h => R.source h i = e)).card : ℝ) * (q : ℝ) ≤ T.card) := by
    intro T i l hT hTl
    have hs := hstep T i l hT hTl
    rcases hs with ⟨_hcore, _hborder, hrem, hmatch, hmatching, hwins, _hsoft,
      _hsmall, _hratio, hshrink⟩
    exact ⟨hrem, hmatch, hmatching, hwins, hshrink⟩
  have hGood : ∀ h ∈ Good,
      h ∈ repeatedSeedGoodTailFrom R.source step 0 k (by omega)
        (Finset.univ : Finset E') L := by
    intro h hh
    simpa [Good, repeatedSeedGood] using hh
  exact repeatedSeed_value_ge_card_ratio_of_history G R step hq Good L hroot hGood
    hhistoryStep hGoodCard

/-- Finite form of Feige–Kilian's Lemma 10.  The selector is chosen independently at every
nonempty conditioned carrier; the only numerical obligations exposed here are the top-support
cardinality bound and the finite border budget. -/
theorem feigeKilian_value_lower_bound_lemma10_of_integer_parameters
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {η : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hcardη : 1 < (Fintype.card E : ℝ) ^ η)
    (hsoft : edgeGameSoft G η)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    {q K L : ℕ} {α δ : ℝ}
    (hq : 0 < q) (halpha : 1 < α) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * δ)
    (hroot : (Fintype.card E' : ℝ) < (q : ℝ) ^ (L + 1))
    (hcard : (q : ℝ) * (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ η) :
    (1 - δ) ^ k * (1 / ((d : ℝ) * α)) ^ L ≤ R.H.value := by
  have hlocalAll : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b :=
    edgeGameSoft.edgeLocallySatisfiable G hsoft hcardη
  have hqreal : (q : ℝ) < (Fintype.card E : ℝ) ^ η := by
    have hd' : (1 : ℝ) ≤ d := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
    have hfactor : (1 : ℝ) ≤ (2 * (d : ℝ)) ^ K := by
      exact one_le_pow₀ (by nlinarith)
    have hqnonneg : (0 : ℝ) ≤ q := by exact_mod_cast (Nat.zero_le q)
    have hqmul : (q : ℝ) ≤ (q : ℝ) * (2 * (d : ℝ)) ^ K := by
      calc
        (q : ℝ) = (q : ℝ) * 1 := by ring
        _ ≤ (q : ℝ) * (2 * (d : ℝ)) ^ K :=
          mul_le_mul_of_nonneg_left hfactor hqnonneg
    exact lt_of_le_of_lt hqmul hcard
  have hsmallSoft : ∀ S : Finset E, S.card < q →
      (S.card : ℝ) < (Fintype.card E : ℝ) ^ η := by
    intro S hS
    have hSreal : (S.card : ℝ) < (q : ℝ) := by exact_mod_cast hS
    exact hSreal.trans hqreal
  have hleft : ∀ (T : Finset E') (i : Fin k) (x : X),
      G.leftDegreeOn (repeatedSeedSupport T (fun h => R.source h i)) x ≤ d := by
    intro T i x
    have hx := hdegree.1 x
    unfold edgeLeftQuestionDegree at hx
    apply (Finset.card_le_card ?_).trans hx
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  have hright : ∀ (T : Finset E') (i : Fin k) (y : Y),
      G.rightDegreeOn (repeatedSeedSupport T (fun h => R.source h i)) y ≤ d := by
    intro T i y
    have hy := hdegree.2 y
    unfold edgeRightQuestionDegree at hy
    apply (Finset.card_le_card ?_).trans hy
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  let a₀ : A := Classical.choice (inferInstance : Nonempty A)
  let b₀ : B := Classical.choice (inferInstance : Nonempty B)
  let defaultStep : RepeatedSeedStepData X Y A B E :=
    ⟨∅, ∅, ∅, ∅, (fun _ => a₀, fun _ => b₀)⟩
  have hex : ∀ (T : Finset E') (i : Fin k), T.Nonempty →
      ∃ (small : Prop) (s : RepeatedSeedStepData X Y A B E),
        repeatedSeedLemma10StepSpec G T R.source i q d η α δ small s := by
    intro T i hT
    let S := repeatedSeedSupport T (fun h => R.source h i)
    by_cases hsmall : S.card < q
    · let σ := Classical.choose (hsoft S (hsmallSoft S hsmall))
      have hσ := Classical.choose_spec (hsoft S (hsmallSoft S hsmall))
      have hboundary : EdgeGame.edgeBoundary G S S = ∅ := by
        ext e
        constructor
        · intro he
          have heS : e ∈ S :=
            (Finset.mem_sdiff.mp (EdgeGame.edgeBoundary_subset_sdiff G S S he)).1
          exact ((Finset.mem_sdiff.mp
            (EdgeGame.edgeBoundary_subset_sdiff G S S he)).2 heS).elim
        · intro he
          simp at he
      have hrem : EdgeGame.edgeRemainder G S S = ∅ := by
        ext e
        constructor
        · intro he
          have heS : e ∈ S :=
            (Finset.mem_sdiff.mp (EdgeGame.edgeRemainder_subset_sdiff G S S he)).1
          exact ((Finset.mem_sdiff.mp
            (EdgeGame.edgeRemainder_subset_sdiff G S S he)).2 heS).elim
        · intro he
          simp at he
      let s : RepeatedSeedStepData X Y A B E := ⟨S, ∅, ∅, ∅, σ⟩
      refine ⟨False, s, ?_⟩
      unfold repeatedSeedLemma10StepSpec
      dsimp [s]
      have hSsub : S ⊆ repeatedSeedSupport T (fun h => R.source h i) := subset_rfl
      have hSsoft : (S.card : ℝ) < (Fintype.card E : ℝ) ^ η :=
        hsmallSoft S hsmall
      refine ⟨hSsub, hboundary.symm, hrem.symm, ?_, ?_, ?_, hSsoft, ?_, ?_, ?_⟩
      · simp
      · simp [EdgeGame.IsEdgeMatching]
      · intro e he
        exact hσ e (by simpa using he)
      · intro _hfalse
        exact False.elim _hfalse
      · intro _hnotfalse
        simp [repeatedSeedFirstTransitionCarrier, repeatedSeedBadCarrier,
          repeatedSeedMatchingCarrier]
        intro h hh
        change h ∈ T.filter (fun h => R.source h i ∈ S)
        exact Finset.mem_filter.mpr
          ⟨hh, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩
      · simp
    · have hqS : q ≤ S.card := Nat.le_of_not_gt hsmall
      obtain ⟨small, s, hs⟩ := exists_repeatedSeed_lemma10_step G T R.source i hT hq hqS
        hd halpha hδ hK (hleft T i) (hright T i) hsoft hlocalAll hcard
      exact ⟨small, s, hs⟩
  let small : Finset E' → Fin k → Prop := fun T i =>
    if hT : T.Nonempty then Classical.choose (hex T i hT) else False
  let step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E := fun T i =>
    if hT : T.Nonempty then
      Classical.choose (Classical.choose_spec (hex T i hT))
    else defaultStep
  have hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      repeatedSeedLemma10StepSpec G T R.source i q d η α δ (small T i) (step T i) := by
    intro T i l hT _hTl
    simpa [small, step, hT] using Classical.choose_spec (Classical.choose_spec (hex T i hT))
  exact repeatedSeed_value_ge_integer_tree_ratio_lemma10 G R step small hq hd halpha (le_of_lt hδ)
    hδ1
    hstep hroot

/-- The finite Lemma 10 value bound implies the paper's explicit bound with slack `rho`.  The two
asymptotic estimates that the paper leaves implicit are kept as hypotheses: one controls the
small-border round loss and the other controls `alpha = 1 + o(1)`. -/
theorem feigeKilian_value_lower_bound_lemma10_endpoint
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {eta : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hcardeta : 1 < (Fintype.card E : ℝ) ^ eta)
    (hsoft : edgeGameSoft G eta)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    {q K L : ℕ} {alpha delta : ℝ}
    (hq : 0 < q) (halpha : 1 < alpha) (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * delta)
    (hroot : (Fintype.card E' : ℝ) < (q : ℝ) ^ (L + 1))
    (hcard : (q : ℝ) * (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ eta)
    {s rho : ℝ} (hrho : 0 ≤ rho)
    (hL : (L : ℝ) ≤ s)
    (halphaupper : alpha ≤ (d : ℝ) ^ (rho / 2))
    (hround : (d : ℝ) ^ (-(rho / 2) * s) ≤ (1 - delta) ^ k) :
    (d : ℝ) ^ (-((1 + rho) * s)) ≤ R.H.value := by
  have hfinite := feigeKilian_value_lower_bound_lemma10_of_integer_parameters
    (G := G) hd hcardeta hsoft hdegree R hq halpha hdelta hdelta1 hK hroot hcard
  have hdreal : (1 : ℝ) ≤ d := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hdreal
  have hdnonneg : (0 : ℝ) ≤ d := hdpos.le
  have halphapos : 0 < alpha := lt_trans zero_lt_one halpha
  have hdenupper : (d : ℝ) * alpha ≤ (d : ℝ) ^ (1 + rho / 2) := by
    calc
      (d : ℝ) * alpha ≤ (d : ℝ) * (d : ℝ) ^ (rho / 2) :=
        mul_le_mul_of_nonneg_left halphaupper hdnonneg
      _ = (d : ℝ) ^ (1 + rho / 2) := by
        rw [Real.rpow_add hdpos]
        simp
  have hdenpos : 0 < (d : ℝ) * alpha := mul_pos hdpos halphapos
  have hbase : (d : ℝ) ^ (-(1 + rho / 2)) ≤ 1 / ((d : ℝ) * alpha) := by
    rw [Real.rpow_neg hdpos.le]
    simpa [one_div] using (one_div_le_one_div_of_le hdenpos hdenupper)
  have hbasepow :
      ((d : ℝ) ^ (-(1 + rho / 2))) ^ L ≤
        (1 / ((d : ℝ) * alpha)) ^ L :=
    pow_le_pow_left₀ (by positivity) hbase L
  have hpowL :
      ((d : ℝ) ^ (-(1 + rho / 2))) ^ L =
        (d : ℝ) ^ (-(1 + rho / 2) * (L : ℝ)) := by
    calc
      ((d : ℝ) ^ (-(1 + rho / 2))) ^ L =
          ((d : ℝ) ^ (-(1 + rho / 2))) ^ (L : ℝ) := by
            rw [Real.rpow_natCast]
      _ = (d : ℝ) ^ (-(1 + rho / 2) * (L : ℝ)) :=
        (Real.rpow_mul hdpos.le _ _).symm
  have hmatch :
      (d : ℝ) ^ (-(1 + rho / 2) * s) ≤
        (1 / ((d : ℝ) * alpha)) ^ L := by
    have hcoef : 0 ≤ 1 + rho / 2 := by linarith
    have hLs : (1 + rho / 2) * (L : ℝ) ≤ (1 + rho / 2) * s :=
      mul_le_mul_of_nonneg_left hL hcoef
    have hexp : -(1 + rho / 2) * s ≤ -(1 + rho / 2) * (L : ℝ) := by
      linarith
    have hpowexp :
        (d : ℝ) ^ (-(1 + rho / 2) * s) ≤
          (d : ℝ) ^ (-(1 + rho / 2) * (L : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hdreal hexp
    have hmatch' :
        (d : ℝ) ^ (-(1 + rho / 2) * (L : ℝ)) ≤
          (1 / ((d : ℝ) * alpha)) ^ L := by
      rw [← hpowL]
      exact hbasepow
    exact hpowexp.trans hmatch'
  have hroundnonneg : 0 ≤ (1 - delta) ^ k :=
    pow_nonneg (by linarith) _
  have hmatchnonneg : 0 ≤ (d : ℝ) ^ (-(1 + rho / 2) * s) :=
    Real.rpow_nonneg hdnonneg _
  have hproduct :
      (d : ℝ) ^ (-(rho / 2) * s) *
          (d : ℝ) ^ (-(1 + rho / 2) * s) ≤
        (1 - delta) ^ k * (1 / ((d : ℝ) * alpha)) ^ L :=
    mul_le_mul hround hmatch hmatchnonneg hroundnonneg
  calc
    (d : ℝ) ^ (-((1 + rho) * s)) =
        (d : ℝ) ^ (-(rho / 2) * s) *
          (d : ℝ) ^ (-(1 + rho / 2) * s) := by
      rw [← Real.rpow_add hdpos]
      congr 1
      ring
    _ ≤ (1 - delta) ^ k * (1 / ((d : ℝ) * alpha)) ^ L := hproduct
    _ ≤ R.H.value := hfinite

/-- The small-border alternative of Lemma 10 loses a constant fraction of the seeds.  This form of
the bound keeps that constant explicit rather than treating it as an `o(1)` term in the exponent. -/
theorem feigeKilian_value_lower_bound_lemma10_endpoint_of_small_border_union
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {eta : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hcardeta : 1 < (Fintype.card E : ℝ) ^ eta)
    (hsoft : edgeGameSoft G eta)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    {q K L : ℕ} {alpha delta : ℝ}
    (hq : 0 < q) (halpha : 1 < alpha) (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * delta)
    (hroot : (Fintype.card E' : ℝ) < (q : ℝ) ^ (L + 1))
    (hcard : (q : ℝ) * (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ eta)
    {ell : ℕ} (hell : 0 < ell) (hkell : k ≤ ell)
    (hdeltaell : delta = 1 / (2 * (ell : ℝ)))
    {s rho : ℝ} (hrho : 0 ≤ rho)
    (hL : (L : ℝ) ≤ s)
    (halphaupper : alpha ≤ (d : ℝ) ^ (rho / 2)) :
    (1 / 2 : ℝ) * (d : ℝ) ^ (-((1 + rho / 2) * s)) ≤ R.H.value := by
  have hfinite := feigeKilian_value_lower_bound_lemma10_of_integer_parameters
    (G := G) hd hcardeta hsoft hdegree R hq halpha hdelta hdelta1 hK hroot hcard
  have hellR : 0 < (ell : ℝ) := by exact_mod_cast hell
  have hellone : (1 : ℝ) ≤ (ell : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hell)
  have hdenell : 0 < 2 * (ell : ℝ) := by positivity
  have hηone : 1 / (2 * (ell : ℝ)) ≤ (1 : ℝ) := by
    apply (div_le_iff₀ hdenell).2
    nlinarith
  have hbern := one_add_mul_le_pow
    (a := -(1 / (2 * (ell : ℝ)))) (by linarith [hηone]) k
  have hbern' :
      1 - (k : ℝ) * (1 / (2 * (ell : ℝ))) ≤
        (1 - 1 / (2 * (ell : ℝ))) ^ k := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_neg] using hbern
  have hkellR : (k : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hkell
  have hfrac : (k : ℝ) / (2 * (ell : ℝ)) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hdenell).2
    nlinarith
  have hlinear :
      (1 / 2 : ℝ) ≤ 1 - (k : ℝ) * (1 / (2 * (ell : ℝ))) := by
    calc
      (1 / 2 : ℝ) ≤ 1 - (k : ℝ) / (2 * (ell : ℝ)) := by linarith
      _ = 1 - (k : ℝ) * (1 / (2 * (ell : ℝ))) := by ring
  have hroundloss : (1 / 2 : ℝ) ≤ (1 - delta) ^ k := by
    rw [hdeltaell]
    exact hlinear.trans hbern'
  have hdreal : (1 : ℝ) ≤ d := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hdreal
  have hdnonneg : (0 : ℝ) ≤ d := hdpos.le
  have halphapos : 0 < alpha := lt_trans zero_lt_one halpha
  have hdenupper : (d : ℝ) * alpha ≤ (d : ℝ) ^ (1 + rho / 2) := by
    calc
      (d : ℝ) * alpha ≤ (d : ℝ) * (d : ℝ) ^ (rho / 2) :=
        mul_le_mul_of_nonneg_left halphaupper hdnonneg
      _ = (d : ℝ) ^ (1 + rho / 2) := by
        rw [Real.rpow_add hdpos]
        simp
  have hdenpos : 0 < (d : ℝ) * alpha := mul_pos hdpos halphapos
  have hbase : (d : ℝ) ^ (-(1 + rho / 2)) ≤ 1 / ((d : ℝ) * alpha) := by
    rw [Real.rpow_neg hdpos.le]
    simpa [one_div] using (one_div_le_one_div_of_le hdenpos hdenupper)
  have hbasepow :
      ((d : ℝ) ^ (-(1 + rho / 2))) ^ L ≤
        (1 / ((d : ℝ) * alpha)) ^ L :=
    pow_le_pow_left₀ (by positivity) hbase L
  have hpowL :
      ((d : ℝ) ^ (-(1 + rho / 2))) ^ L =
        (d : ℝ) ^ (-(1 + rho / 2) * (L : ℝ)) := by
    calc
      ((d : ℝ) ^ (-(1 + rho / 2))) ^ L =
          ((d : ℝ) ^ (-(1 + rho / 2))) ^ (L : ℝ) := by
            rw [Real.rpow_natCast]
      _ = (d : ℝ) ^ (-(1 + rho / 2) * (L : ℝ)) :=
        (Real.rpow_mul hdpos.le _ _).symm
  have hmatch :
      (d : ℝ) ^ (-(1 + rho / 2) * s) ≤
        (1 / ((d : ℝ) * alpha)) ^ L := by
    have hcoef : 0 ≤ 1 + rho / 2 := by linarith
    have hLs : (1 + rho / 2) * (L : ℝ) ≤ (1 + rho / 2) * s :=
      mul_le_mul_of_nonneg_left hL hcoef
    have hexp : -(1 + rho / 2) * s ≤ -(1 + rho / 2) * (L : ℝ) := by
      linarith
    have hpowexp :
        (d : ℝ) ^ (-(1 + rho / 2) * s) ≤
          (d : ℝ) ^ (-(1 + rho / 2) * (L : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hdreal hexp
    have hmatch' :
        (d : ℝ) ^ (-(1 + rho / 2) * (L : ℝ)) ≤
          (1 / ((d : ℝ) * alpha)) ^ L := by
      rw [← hpowL]
      exact hbasepow
    exact hpowexp.trans hmatch'
  have hroundnonneg : 0 ≤ (1 - delta) ^ k :=
    pow_nonneg (by linarith) _
  have hmatchnonneg : 0 ≤ (d : ℝ) ^ (-(1 + rho / 2) * s) :=
    Real.rpow_nonneg hdnonneg _
  have hproduct :
      (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 + rho / 2) * s) ≤
        (1 - delta) ^ k * (1 / ((d : ℝ) * alpha)) ^ L :=
    mul_le_mul hroundloss hmatch hmatchnonneg hroundnonneg
  calc
    (1 / 2 : ℝ) * (d : ℝ) ^ (-((1 + rho / 2) * s)) =
        (1 / 2 : ℝ) * (d : ℝ) ^ (-(1 + rho / 2) * s) := by
      congr 2
      ring
    _ ≤ (1 - delta) ^ k * (1 / ((d : ℝ) * alpha)) ^ L := hproduct
    _ ≤ R.H.value := hfinite

/-- The constant loss from the small-border union is absorbed into the paper's exponent slack
under the explicit finite condition that the slack power is at least two. -/
theorem feigeKilian_value_lower_bound_lemma10_endpoint_of_small_border_union_absorbed
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {eta : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hcardeta : 1 < (Fintype.card E : ℝ) ^ eta)
    (hsoft : edgeGameSoft G eta)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    {q K L : ℕ} {alpha delta : ℝ}
    (hq : 0 < q) (halpha : 1 < alpha) (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * delta)
    (hroot : (Fintype.card E' : ℝ) < (q : ℝ) ^ (L + 1))
    (hcard : (q : ℝ) * (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ eta)
    {ell : ℕ} (hell : 0 < ell) (hkell : k ≤ ell)
    (hdeltaell : delta = 1 / (2 * (ell : ℝ)))
    {s rho : ℝ} (hrho : 0 ≤ rho)
    (hL : (L : ℝ) ≤ s)
    (halphaupper : alpha ≤ (d : ℝ) ^ (rho / 2))
    (habsorb : 2 ≤ (d : ℝ) ^ (rho * s / 2)) :
    (d : ℝ) ^ (-((1 + rho) * s)) ≤ R.H.value := by
  have hhalf := feigeKilian_value_lower_bound_lemma10_endpoint_of_small_border_union
    (G := G) hd hcardeta hsoft hdegree R hq halpha hdelta hdelta1 hK hroot hcard hell hkell
    hdeltaell hrho hL halphaupper
  have hdreal : (1 : ℝ) ≤ d := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hdreal
  have hdenpos : 0 < (2 : ℝ) := by norm_num
  have hreciprocal :
      1 / ((d : ℝ) ^ (rho * s / 2)) ≤ (1 / 2 : ℝ) := by
    exact one_div_le_one_div_of_le hdenpos habsorb
  have hpower :
      (d : ℝ) ^ (-(rho / 2) * s) ≤ (1 / 2 : ℝ) := by
    rw [show -(rho / 2) * s = -(rho * s / 2) by ring, Real.rpow_neg hdpos.le]
    simpa [one_div] using hreciprocal
  have hbase_nonneg :
      0 ≤ (d : ℝ) ^ (-((1 + rho / 2) * s)) :=
    Real.rpow_nonneg hdpos.le _
  have hproduct :
      (d : ℝ) ^ (-(rho / 2) * s) * (d : ℝ) ^ (-((1 + rho / 2) * s)) ≤
        (1 / 2 : ℝ) * (d : ℝ) ^ (-((1 + rho / 2) * s)) :=
    mul_le_mul_of_nonneg_right hpower hbase_nonneg
  calc
    (d : ℝ) ^ (-((1 + rho) * s)) =
        (d : ℝ) ^ (-(rho / 2) * s) * (d : ℝ) ^ (-((1 + rho / 2) * s)) := by
      rw [← Real.rpow_add hdpos]
      congr 1
      ring
    _ ≤ (1 / 2 : ℝ) * (d : ℝ) ^ (-((1 + rho / 2) * s)) := hproduct
    _ ≤ R.H.value := hhalf

/-- The paper's top-support size is a real root rounded up to an integer.  This lemma states the
resulting finite inequalities with the rounding slack explicit, in the form used by
`feigeKilian_value_lower_bound_lemma10_endpoint`. -/
theorem exists_feigeKilian_lemma10_top_support_of_rounding
    {N N' b eta : ℝ} {K L : ℕ}
    (hN' : 1 < N') (hb : 0 < b)
    (hround :
      2 * N' ^ (1 / ((L : ℝ) + 1)) * b ^ K < N ^ eta) :
    ∃ q : ℕ,
      0 < q ∧
        N' < (q : ℝ) ^ (L + 1) ∧
        (q : ℝ) * b ^ K < N ^ eta := by
  let m : ℝ := (L : ℝ) + 1
  let root : ℝ := N' ^ (1 / m)
  let q : ℕ := Nat.floor root + 1
  have hN'pos : 0 < N' := lt_trans zero_lt_one hN'
  have hmpos : 0 < m := by
    dsimp [m]
    positivity
  have hrootpos : 0 < root := by
    dsimp [root]
    exact Real.rpow_pos_of_pos hN'pos _
  have hqroot : root < q := by
    dsimp [q]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one root
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have hrootpow : root ^ m = N' := by
    dsimp [root]
    rw [← Real.rpow_mul hN'pos.le]
    have hm : (1 / m : ℝ) * m = 1 := by
      field_simp
    rw [hm, Real.rpow_one]
  have hrootineq : N' < (q : ℝ) ^ (L + 1) := by
    have hqroot' : root ^ m < (q : ℝ) ^ m := by
      exact Real.rpow_lt_rpow hrootpos.le hqroot (by positivity)
    have hqpow : (q : ℝ) ^ m = (q : ℝ) ^ (L + 1) := by
      dsimp [m]
      rw [show (L : ℝ) + 1 = ((L + 1 : ℕ) : ℝ) by norm_num]
      rw [Real.rpow_natCast]
    rw [hrootpow] at hqroot'
    rw [hqpow] at hqroot'
    exact hqroot'
  have hqbound : (q : ℝ) < 2 * root := by
    have hrootgt : 1 < root := by
      dsimp [root]
      exact Real.one_lt_rpow hN' (one_div_pos.mpr hmpos)
    have hfloor : (Nat.floor root : ℝ) ≤ root := Nat.floor_le hrootpos.le
    dsimp [q]
    norm_num [Nat.cast_add, Nat.cast_one]
    linarith
  have hqcard : (q : ℝ) * b ^ K < (2 * root) * b ^ K := by
    exact mul_lt_mul_of_pos_right hqbound (pow_pos hb K)
  have hrootcard : (2 * root) * b ^ K < N ^ eta := by
    simpa [root, m] using hround
  exact ⟨q, hqpos, hrootineq, hqcard.trans hrootcard⟩

/-- `feigeKilian_value_lower_bound_lemma10_endpoint` with the top-support size chosen as in
`exists_feigeKilian_lemma10_top_support_of_rounding`.  The non-small carrier condition, the root
slack and the two asymptotic estimates remain hypotheses. -/
theorem feigeKilian_value_lower_bound_lemma10_endpoint_of_rounding
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {eta : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hcardeta : 1 < (Fintype.card E : ℝ) ^ eta)
    (hsoft : edgeGameSoft G eta)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    {K L : ℕ} {alpha delta : ℝ}
    (hcarrier : 1 < (Fintype.card E' : ℝ))
    (halpha : 1 < alpha) (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * delta)
    (hround :
      2 * (Fintype.card E' : ℝ) ^ (1 / ((L : ℝ) + 1)) *
          (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ eta)
    {s rho : ℝ} (hrho : 0 ≤ rho)
    (hL : (L : ℝ) ≤ s)
    (halphaupper : alpha ≤ (d : ℝ) ^ (rho / 2))
    (hroundloss : (d : ℝ) ^ (-(rho / 2) * s) ≤ (1 - delta) ^ k) :
    (d : ℝ) ^ (-((1 + rho) * s)) ≤ R.H.value := by
  obtain ⟨q, hq, hroot, hcard⟩ :=
    exists_feigeKilian_lemma10_top_support_of_rounding
      (N := (Fintype.card E : ℝ)) (N' := (Fintype.card E' : ℝ))
      (b := 2 * (d : ℝ)) (eta := eta) (K := K) (L := L)
      hcarrier (by positivity) hround
  exact feigeKilian_value_lower_bound_lemma10_endpoint
    (G := G) (R := R) (K := K) (L := L) (alpha := alpha) (delta := delta)
    hd hcardeta hsoft hdegree hq halpha hdelta hdelta1 hK hroot hcard hrho hL
      halphaupper hroundloss

/-- Under the random-bit budget `|E'| ≤ |E|^c`, the rate condition
`2 |E|^{c/(L+1)} (2d)^K < |E|^η` on the base game implies the root-slack condition
`2 |E'|^{1/(L+1)} (2d)^K < |E|^η` used in the paper's numerical choice.  The rate condition is
the asymptotic estimate that the paper leaves implicit; here it is a hypothesis. -/
theorem feigeKilian_lemma10_root_slack_of_seed_bound
    [Nonempty E]
    {G : EdgeGame X Y A B E}
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E') {c : ℝ}
    (hbits : EdgeGame.RepeatedEdgeGame.randomBitsAtMost R c)
    {K L : ℕ} {d : ℕ} {η : ℝ}
    (hseedslack :
      2 * (Fintype.card E : ℝ) ^ (c / ((L : ℝ) + 1)) *
          (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ η) :
    2 * (Fintype.card E' : ℝ) ^ (1 / ((L : ℝ) + 1)) *
        (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ η := by
  have hseed := repeatedEdge_seedCard_le_pow R hbits
  have hEpos : (0 : ℝ) < Fintype.card E := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty E)
  have hE'nonneg : (0 : ℝ) ≤ Fintype.card E' := by
    exact_mod_cast Nat.zero_le (Fintype.card E')
  have hexpnonneg : (0 : ℝ) ≤ 1 / ((L : ℝ) + 1) := by
    positivity
  have hroot :
      (Fintype.card E' : ℝ) ^ (1 / ((L : ℝ) + 1)) ≤
        ((Fintype.card E : ℝ) ^ c) ^ (1 / ((L : ℝ) + 1)) := by
    exact Real.rpow_le_rpow hE'nonneg hseed hexpnonneg
  have hrootpow :
      ((Fintype.card E : ℝ) ^ c) ^ (1 / ((L : ℝ) + 1)) =
        (Fintype.card E : ℝ) ^ (c / ((L : ℝ) + 1)) := by
    calc
      ((Fintype.card E : ℝ) ^ c) ^ (1 / ((L : ℝ) + 1)) =
          (Fintype.card E : ℝ) ^ (c * (1 / ((L : ℝ) + 1))) := by
        rw [Real.rpow_mul hEpos.le]
      _ = (Fintype.card E : ℝ) ^ (c / ((L : ℝ) + 1)) := by
        congr 1
        ring
  have hrootscaled :
      2 * (Fintype.card E' : ℝ) ^ (1 / ((L : ℝ) + 1)) *
          (2 * (d : ℝ)) ^ K ≤
        2 * (Fintype.card E : ℝ) ^ (c / ((L : ℝ) + 1)) *
          (2 * (d : ℝ)) ^ K := by
    calc
      2 * (Fintype.card E' : ℝ) ^ (1 / ((L : ℝ) + 1)) *
          (2 * (d : ℝ)) ^ K =
          (2 * (Fintype.card E' : ℝ) ^ (1 / ((L : ℝ) + 1))) *
            (2 * (d : ℝ)) ^ K := by ring
      _ ≤ (2 * ((Fintype.card E : ℝ) ^ c) ^ (1 / ((L : ℝ) + 1))) *
            (2 * (d : ℝ)) ^ K := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hroot (by norm_num))
          (pow_nonneg (by positivity) K)
      _ = 2 * (Fintype.card E : ℝ) ^ (c / ((L : ℝ) + 1)) *
            (2 * (d : ℝ)) ^ K := by rw [hrootpow]
  exact hrootscaled.trans_lt hseedslack

theorem feigeKilian_value_lower_bound_lemma10_of_seed_bound
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {eta : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hcardeta : 1 < (Fintype.card E : ℝ) ^ eta)
    (hsoft : edgeGameSoft G eta)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    {c : ℝ} (hbits : EdgeGame.RepeatedEdgeGame.randomBitsAtMost R c)
    {K L : ℕ} {alpha delta : ℝ}
    (hcarrier : 1 < (Fintype.card E' : ℝ))
    (halpha : 1 < alpha) (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * delta)
    (hseedslack :
      2 * (Fintype.card E : ℝ) ^ (c / ((L : ℝ) + 1)) *
          (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ eta)
    {s rho : ℝ} (hrho : 0 ≤ rho)
    (hL : (L : ℝ) ≤ s)
    (halphaupper : alpha ≤ (d : ℝ) ^ (rho / 2))
    (hroundloss : (d : ℝ) ^ (-(rho / 2) * s) ≤ (1 - delta) ^ k) :
    (d : ℝ) ^ (-((1 + rho) * s)) ≤ R.H.value := by
  have hround := feigeKilian_lemma10_root_slack_of_seed_bound
    (R := R) hbits (K := K) (L := L) (d := d) (η := eta) hseedslack
  exact feigeKilian_value_lower_bound_lemma10_endpoint_of_rounding
    (G := G) (R := R) (K := K) (L := L) (alpha := alpha) (delta := delta)
    hd hcardeta hsoft hdegree hcarrier halpha hdelta hdelta1 hK hround hrho hL
      halphaupper hroundloss

/-- The Lemma 10 small-border case under the seed budget.  It keeps the
root slack, border union loss, and exponent absorption as separate hypotheses. -/
theorem feigeKilian_value_lower_bound_lemma10_of_seed_bound_small_border_union
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {eta : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hcardeta : 1 < (Fintype.card E : ℝ) ^ eta)
    (hsoft : edgeGameSoft G eta)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    {c : ℝ} (hbits : EdgeGame.RepeatedEdgeGame.randomBitsAtMost R c)
    {K L : ℕ} {alpha delta : ℝ}
    (hcarrier : 1 < (Fintype.card E' : ℝ))
    (halpha : 1 < alpha) (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hK : 1 < ((K + 1 : ℕ) : ℝ) * delta)
    (hseedslack :
      2 * (Fintype.card E : ℝ) ^ (c / ((L : ℝ) + 1)) *
          (2 * (d : ℝ)) ^ K < (Fintype.card E : ℝ) ^ eta)
    {ell : ℕ} (hell : 0 < ell) (hkell : k ≤ ell)
    (hdeltaell : delta = 1 / (2 * (ell : ℝ)))
    {s rho : ℝ} (hrho : 0 ≤ rho)
    (hL : (L : ℝ) ≤ s)
    (halphaupper : alpha ≤ (d : ℝ) ^ (rho / 2))
    (habsorb : 2 ≤ (d : ℝ) ^ (rho * s / 2)) :
    (d : ℝ) ^ (-((1 + rho) * s)) ≤ R.H.value := by
  have hround := feigeKilian_lemma10_root_slack_of_seed_bound
    (R := R) hbits (K := K) (L := L) (d := d) (η := eta) hseedslack
  obtain ⟨q, hq, hroot, hcard⟩ :=
    exists_feigeKilian_lemma10_top_support_of_rounding
      (N := (Fintype.card E : ℝ)) (N' := (Fintype.card E' : ℝ))
      (b := 2 * (d : ℝ)) (eta := eta) (K := K) (L := L)
      hcarrier (by positivity) hround
  exact feigeKilian_value_lower_bound_lemma10_endpoint_of_small_border_union_absorbed
    (G := G) (R := R) (K := K) (L := L) (alpha := alpha) (delta := delta)
    hd hcardeta hsoft hdegree hq halpha hdelta hdelta1 hK hroot hcard hell hkell
      hdeltaell hrho hL halphaupper habsorb

/-- **Feige–Kilian small-carrier case.**  If the set of repeated seeds is smaller than the softness
threshold, then the base edges queried in each coordinate are simultaneously satisfiable, the
resulting history strategies win every seed, and the repeated game has value one.  In this case
the numerical Lemma 7 selection is not needed. -/
theorem repeatedEdge_value_eq_one_of_card_lt_soft
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {η : ℝ}
    (hsoft : edgeGameSoft G η)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    (hcard : (Fintype.card E' : ℝ) < (Fintype.card E : ℝ) ^ η) :
    R.H.value = 1 := by
  classical
  let support : Fin k → Finset E := fun i =>
    Finset.univ.image (fun h : E' => R.source h i)
  have hsupport : ∀ i, (support i).card < (Fintype.card E : ℝ) ^ η := by
    intro i
    have himage : (support i).card ≤ Fintype.card E' := by
      dsimp [support]
      calc
        (Finset.univ.image (fun h : E' => R.source h i)).card ≤
            (Finset.univ : Finset E').card := Finset.card_image_le
        _ = Fintype.card E' := Finset.card_univ
    have himage_real_le : (support i).card ≤ (Fintype.card E' : ℝ) := by
      exact_mod_cast himage
    exact himage_real_le.trans_lt hcard
  choose σ hsigma using fun i => hsoft (support i) (hsupport i)
  let leftRule : ∀ i : Fin k, (Fin i.val → X) → X → A := fun i _ x =>
    (σ i).1 x
  let rightRule : ∀ i : Fin k, (Fin i.val → Y) → Y → B := fun i _ y =>
    (σ i).2 y
  have hcoord : ∀ h i,
      G.accept (R.source h i)
        (leftRule i (EdgeGame.historyPrefix i (R.H.left h)) (R.H.left h i))
        (rightRule i (EdgeGame.historyPrefix i (R.H.right h)) (R.H.right h i)) := by
    intro h i
    have hsource : R.source h i ∈ support i := by
      exact Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩
    have hσ := hsigma i (R.source h i) hsource
    rw [R.left_eq h i, R.right_eq h i]
    simpa [EdgeGame.wins, leftRule, rightRule] using hσ
  obtain ⟨σ', hσ'⟩ := EdgeGame.exists_history_strategy_wins R leftRule rightRule hcoord
  have hwin : R.H.winProb σ' = 1 := by
    unfold EdgeGame.winProb
    rw [R.uniform]
    calc
      (FDist.uniform E').prob
          (fun h => R.H.wins h (σ'.1 (R.H.left h)) (σ'.2 (R.H.right h))) =
          (FDist.uniform E').prob (fun _ => True) := by
            apply FDist.prob_congr
            intro h
            exact ⟨fun _ => trivial, fun _ => hσ' h⟩
      _ = 1 := FDist.prob_true _
  have hval : (1 : ℝ) ≤ R.H.value := by
    calc
      1 = R.H.winProb σ' := hwin.symm
      _ ≤ R.H.value := R.H.strategyValue_le_value σ'
  exact le_antisymm R.H.value_le_one hval

/-- **Feige–Kilian numerical selector.**  The paper chooses the number of matching events and
the top-support size by real powers and suppresses the rounding slack because it works with an
infinite family of games.  This theorem exposes that slack explicitly and converts it into the
natural parameters used by `feigeKilian_value_lower_bound_of_integer_parameters`.

The hypotheses are `N' < N^(2c/η)` and the strict rounding condition; the conclusions are the
three finite cardinality inequalities and `L ≤ s`, where `s` plays the role of `2c/η`. -/
theorem exists_feigeKilian_integer_parameters_of_rounding
    {N N' s η b : ℝ}
    (hN' : 1 < N') (hs : 0 < s) (hb : 1 < b)
    (hrel : N' ^ (2 / s) ≤ N ^ η)
    (hround : 2 * b <
      N' ^ (((Nat.floor s : ℝ) + 1 - s) /
        (s * ((Nat.floor s : ℝ) + 1)))) :
    ∃ (q r L : ℕ),
      0 < q ∧ 1 < b ^ s ∧
        (N' < (q : ℝ) ^ (L + 1)) ∧
        (N' < (b ^ s) ^ r) ∧
        (q : ℝ) * b ^ r < N ^ η ∧
        (L : ℝ) ≤ s := by
  let L : ℕ := Nat.floor s
  let m : ℝ := (L : ℝ) + 1
  let root : ℝ := N' ^ (1 / m)
  let q : ℕ := Nat.floor root + 1
  let t : ℝ := Real.log N' / (s * Real.log b)
  let r : ℕ := Nat.floor t + 1
  let alpha : ℝ := b ^ s
  have hN'pos : 0 < N' := lt_trans zero_lt_one hN'
  have hLpos : 0 < m := by
    dsimp [m]
    positivity
  have hrootpos : 0 < root := by
    dsimp [root]
    exact Real.rpow_pos_of_pos hN'pos _
  have hqroot : root < q := by
    dsimp [q]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one root
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have halpha : 1 < alpha := by
    dsimp [alpha]
    exact Real.one_lt_rpow hb hs
  have hrootpow : root ^ m = N' := by
    dsimp [root]
    rw [← Real.rpow_mul hN'pos.le]
    have hm : (1 / m : ℝ) * m = 1 := by
      field_simp
    rw [hm, Real.rpow_one]
  have hrootineq : N' < (q : ℝ) ^ (L + 1) := by
    have hqroot' : root ^ m < (q : ℝ) ^ m := by
      exact Real.rpow_lt_rpow hrootpos.le hqroot (by positivity)
    have hqpow : (q : ℝ) ^ m = (q : ℝ) ^ (L + 1) := by
      dsimp [m]
      rw [show (L : ℝ) + 1 = ((L + 1 : ℕ) : ℝ) by norm_num]
      rw [Real.rpow_natCast]
    rw [hrootpow] at hqroot'
    rw [hqpow] at hqroot'
    exact hqroot'
  have hlogN' : 0 < Real.log N' := Real.log_pos hN'
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have htr : t < r := by
    dsimp [r]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  have hbudget : N' < alpha ^ r := by
    have htr' : Real.log N' / (s * Real.log b) < (r : ℝ) := by
      simpa [t] using htr
    have hloglt : Real.log N' < (r : ℝ) * (s * Real.log b) :=
      (div_lt_iff₀ (mul_pos hs hlogb)).mp htr'
    have hlogexp : Real.log N' / Real.log b < s * (r : ℝ) := by
      apply (div_lt_iff₀ hlogb).2
      calc
        Real.log N' < (r : ℝ) * (s * Real.log b) := hloglt
        _ = (s * (r : ℝ)) * Real.log b := by ring
    have hpowlog : b ^ (Real.log N' / Real.log b) = N' := by
      rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hb)]
      have hmul : Real.log b * (Real.log N' / Real.log b) = Real.log N' := by
        field_simp
      rw [hmul, Real.exp_log hN'pos]
    have hpowlt : b ^ (Real.log N' / Real.log b) < b ^ (s * (r : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hb hlogexp
    calc
      N' = b ^ (Real.log N' / Real.log b) := hpowlog.symm
      _ < b ^ (s * (r : ℝ)) := hpowlt
      _ = (b ^ s) ^ (r : ℝ) := by
        rw [Real.rpow_mul (le_of_lt (lt_trans zero_lt_one hb))]
      _ = (b ^ s) ^ r := by rw [Real.rpow_natCast]
      _ = alpha ^ r := by rfl
  have hqbound : (q : ℝ) < 2 * root := by
    have hrootgt : 1 < root := by
      dsimp [root]
      exact Real.one_lt_rpow hN' (one_div_pos.mpr hLpos)
    have hfloor : (Nat.floor root : ℝ) ≤ root := Nat.floor_le hrootpos.le
    dsimp [q]
    norm_num [Nat.cast_add, Nat.cast_one]
    linarith
  have hrbound : b ^ r ≤ b * N' ^ (1 / s) := by
    have hfloor : (Nat.floor t : ℝ) ≤ t := Nat.floor_le htpos.le
    have htr_le : (r : ℝ) ≤ t + 1 := by
      dsimp [r]
      norm_num [Nat.cast_add, Nat.cast_one]
      exact hfloor
    have hpowr : b ^ r = b ^ (r : ℝ) := by
      rw [Real.rpow_natCast]
    have hpowle : b ^ (r : ℝ) ≤ b ^ (t + 1) :=
      Real.rpow_le_rpow_of_exponent_le hb.le htr_le
    have hbt : b ^ t = N' ^ (1 / s) := by
      rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hb)]
      rw [Real.rpow_def_of_pos hN'pos]
      congr 1
      dsimp [t]
      field_simp
    calc
      b ^ r = b ^ (r : ℝ) := hpowr
      _ ≤ b ^ (t + 1) := hpowle
      _ = b ^ t * b ^ (1 : ℝ) := by rw [Real.rpow_add (lt_trans zero_lt_one hb)]
      _ = b * N' ^ (1 / s) := by rw [hbt]; norm_num; ring
  have hcard : (q : ℝ) * b ^ r < N ^ η := by
    let delta : ℝ := (m - s) / (s * m)
    have hdelta : 0 < delta := by
      dsimp [delta]
      have hfloor_lt : s < m := by
        dsimp [m, L]
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one s
      positivity
    have hround' : 2 * b < N' ^ delta := by
      simpa [delta, m, L] using hround
    have hmul : (q : ℝ) * b ^ r <
        (2 * root) * (b * N' ^ (1 / s)) := by
      calc
        (q : ℝ) * b ^ r < (2 * root) * b ^ r := by
          exact mul_lt_mul_of_pos_right hqbound (by positivity)
        _ ≤ (2 * root) * (b * N' ^ (1 / s)) := by
          exact mul_le_mul_of_nonneg_left hrbound (by positivity)
    have hcombine :
        (2 * root) * (b * N' ^ (1 / s)) =
          (2 * b) * N' ^ (1 / m + 1 / s) := by
      dsimp [root]
      calc
        (2 * N' ^ (1 / m)) * (b * N' ^ (1 / s)) =
            (2 * b) * (N' ^ (1 / m) * N' ^ (1 / s)) := by ring
        _ = (2 * b) * N' ^ (1 / m + 1 / s) := by
          rw [Real.rpow_add hN'pos]
    have hexponents : 1 / m + 1 / s + delta = 2 / s := by
      dsimp [delta]
      field_simp
      ring
    have hpowercombine :
        N' ^ (1 / m + 1 / s) * N' ^ delta = N' ^ (2 / s) := by
      calc
        N' ^ (1 / m + 1 / s) * N' ^ delta =
            N' ^ (1 / m + 1 / s + delta) :=
          (Real.rpow_add hN'pos (1 / m + 1 / s) delta).symm
        _ = N' ^ (2 / s) := by rw [hexponents]
    have hupper : (2 * b) * N' ^ (1 / m + 1 / s) < N' ^ (2 / s) := by
      have hpowpos : 0 < N' ^ (1 / m + 1 / s) :=
        Real.rpow_pos_of_pos hN'pos _
      have hmulround :
          N' ^ (1 / m + 1 / s) * (2 * b) <
            N' ^ (1 / m + 1 / s) * N' ^ delta :=
        mul_lt_mul_of_pos_left hround' hpowpos
      calc
        (2 * b) * N' ^ (1 / m + 1 / s) =
            N' ^ (1 / m + 1 / s) * (2 * b) := by ring
        _ < N' ^ (1 / m + 1 / s) * N' ^ delta := hmulround
        _ = N' ^ (2 / s) := hpowercombine
    exact lt_of_lt_of_le (hmul.trans (hcombine ▸ hupper)) hrel
  have hLle : (L : ℝ) ≤ s := by
    dsimp [L]
    exact Nat.floor_le hs.le
  exact ⟨q, r, L, hqpos, halpha, hrootineq, hbudget, hcard, hLle⟩

/-- **Feige–Kilian [23], finite parameter form.**  Under the paper's explicit finite choices of
the top-support size, partition budget, and matching-event budget, the common-seed strategy has
the displayed value ratio.  The three inequalities are kept as ordinary theorem hypotheses so
that the asymptotic rounding argument stays visible in the statement. -/
theorem feigeKilian_value_lower_bound_of_integer_parameters
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {η : ℝ} {d : ℕ}
    (hd : 0 < d)
    (hcardη : 1 < (Fintype.card E : ℝ) ^ η)
    (hsoft : edgeGameSoft G η)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E')
    {q r L : ℕ} {α : ℝ}
    (hq : 0 < q) (halpha : 1 < α)
    (hroot : (Fintype.card E' : ℝ) < (q : ℝ) ^ (L + 1))
    (hbudget : (Fintype.card E' : ℝ) < α ^ r)
    (hcard : (q : ℝ) * (2 * (d : ℝ)) ^ r < (Fintype.card E : ℝ) ^ η) :
    (1 / ((d : ℝ) * α)) ^ L ≤ R.H.value := by
  have hlocalAll : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b :=
    edgeGameSoft.edgeLocallySatisfiable G hsoft hcardη
  have hqreal : (q : ℝ) < (Fintype.card E : ℝ) ^ η := by
    have htwo : (1 : ℝ) ≤ 2 * (d : ℝ) := by
      have hd' : (1 : ℝ) ≤ d := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
      nlinarith
    have hpow : (1 : ℝ) ≤ (2 * (d : ℝ)) ^ r := by
      exact one_le_pow₀ htwo
    have hqnonneg : (0 : ℝ) ≤ q := by exact_mod_cast (Nat.zero_le q)
    have hqmul : (q : ℝ) ≤ (q : ℝ) * (2 * (d : ℝ)) ^ r := by
      calc
        (q : ℝ) = (q : ℝ) * 1 := by ring
        _ ≤ (q : ℝ) * (2 * (d : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_left hpow hqnonneg
    exact lt_of_le_of_lt hqmul hcard
  have hsmallSoft : ∀ S : Finset E, S.card < q →
      (S.card : ℝ) < (Fintype.card E : ℝ) ^ η := by
    intro S hS
    have hSreal : (S.card : ℝ) < (q : ℝ) := by exact_mod_cast hS
    exact hSreal.trans hqreal
  let a₀ : A := Classical.choice (inferInstance : Nonempty A)
  let b₀ : B := Classical.choice (inferInstance : Nonempty B)
  let defaultStep : RepeatedSeedStepData X Y A B E :=
    ⟨∅, ∅, ∅, ∅, (fun _ => a₀, fun _ => b₀)⟩
  let step : Finset E' → Fin k → RepeatedSeedStepData X Y A B E := fun T i =>
    if hT : T.Nonempty ∧ (T.card : ℝ) < α ^ r then
      let S := repeatedSeedSupport T (fun h => R.source h i)
      if hsmall : S.card < q then
        let σ := Classical.choose (hsoft S (hsmallSoft S hsmall))
        ⟨S, ∅, ∅, ∅, σ⟩
      else if hqS : q ≤ S.card then
        Classical.choose (exists_repeatedSeed_step G T R.source i hT.1 hq hqS hd halpha
          (by
            intro x
            have hx := hdegree.1 x
            unfold edgeLeftQuestionDegree at hx
            apply (Finset.card_le_card ?_).trans hx
            intro e he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          (by
            intro y
            have hy := hdegree.2 y
            unfold edgeRightQuestionDegree at hy
            apply (Finset.card_le_card ?_).trans hy
            intro e he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          hsoft hlocalAll hT.2 (by simpa using hcard))
      else defaultStep
    else defaultStep
  have hstep : ∀ (T : Finset E') (i : Fin k) (l : ℕ),
      T.Nonempty → (T.card : ℝ) < (q : ℝ) ^ (l + 1) →
      repeatedSeedStepSpec G T R.source i q d η α (step T i) := by
    intro T i l hT hTl
    have hTsub : T ⊆ (Finset.univ : Finset E') := Finset.subset_univ T
    have hTalpha : (T.card : ℝ) < α ^ r :=
      lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hTsub) hbudget
    have hbranch : T.Nonempty ∧ (T.card : ℝ) < α ^ r := ⟨hT, hTalpha⟩
    dsimp [step]
    rw [dite_eq_left hbranch]
    let S := repeatedSeedSupport T (fun h => R.source h i)
    by_cases hsmall : S.card < q
    · rw [dite_eq_left hsmall]
      let σ := Classical.choose (hsoft S (hsmallSoft S hsmall))
      have hσ := Classical.choose_spec (hsoft S (hsmallSoft S hsmall))
      unfold repeatedSeedStepSpec
      dsimp [S]
      have hSsub : S ⊆ repeatedSeedSupport T (fun h => R.source h i) := subset_rfl
      have hSsoft : (S.card : ℝ) < (Fintype.card E : ℝ) ^ η := by
        exact hsmallSoft S hsmall
      have hboundary : EdgeGame.edgeBoundary G S S = ∅ := by
        ext e
        constructor
        · intro he
          have heS : e ∈ S :=
            (Finset.mem_sdiff.mp (EdgeGame.edgeBoundary_subset_sdiff G S S he)).1
          exact ((Finset.mem_sdiff.mp
            (EdgeGame.edgeBoundary_subset_sdiff G S S he)).2 heS).elim
        · intro he
          simp at he
      have hrem : EdgeGame.edgeRemainder G S S = ∅ := by
        ext e
        constructor
        · intro he
          have heS : e ∈ S :=
            (Finset.mem_sdiff.mp (EdgeGame.edgeRemainder_subset_sdiff G S S he)).1
          exact ((Finset.mem_sdiff.mp
            (EdgeGame.edgeRemainder_subset_sdiff G S S he)).2 heS).elim
        · intro he
          simp at he
      refine ⟨hSsub, hboundary.symm, hrem.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp [EdgeGame.IsEdgeMatching]
      · intro e he
        exact hσ e (by simpa using he)
      · exact hSsoft
      · have hbad : repeatedSeedBadCarrier T R.source i
            ⟨S, ∅, ∅, ∅, σ⟩ = ∅ := by
          ext h
          constructor
          · intro hh
            have hhT : h ∈ T := (Finset.mem_sdiff.mp hh).1
            have hnotcore : h ∉ repeatedSeedCoreCarrier T R.source i
                ⟨S, ∅, ∅, ∅, σ⟩ := by
              intro hcore
              exact (Finset.mem_sdiff.mp hh).2
                (Finset.mem_union.mpr (Or.inl hcore))
            exact (hnotcore (by
              simp only [repeatedSeedCoreCarrier, Finset.mem_filter]
              exact ⟨hhT, Finset.mem_image.mpr ⟨h, hhT, rfl⟩⟩)).elim
          · intro hh
            simp at hh
        have hmatching : repeatedSeedMatchingCarrier T R.source i
            ⟨S, ∅, ∅, ∅, σ⟩ = ∅ := by
          simp [repeatedSeedMatchingCarrier]
        simp only [repeatedSeedFirstTransitionCarrier]
        rw [hbad, hmatching]
        simp
      · simp
    · have hqS : q ≤ S.card := Nat.le_of_not_gt hsmall
      rw [dite_eq_right hsmall, dite_eq_left hqS]
      exact Classical.choose_spec (exists_repeatedSeed_step G T R.source i hT hq hqS hd halpha
        (by
          intro x
          have hx := hdegree.1 x
          unfold edgeLeftQuestionDegree at hx
          apply (Finset.card_le_card ?_).trans hx
          intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (by
          intro y
          have hy := hdegree.2 y
          unfold edgeRightQuestionDegree at hy
          apply (Finset.card_le_card ?_).trans hy
          intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        hsoft hlocalAll hTalpha (by simpa using hcard))
  exact repeatedSeed_value_ge_integer_tree_ratio G R step hq hd halpha hstep hroot

/-- The finite bound of `feigeKilian_value_lower_bound_of_integer_parameters` is at least the
paper's real-exponent target once `L ≤ s` and `b = 2d`.  The comparison keeps the paper's order:
first replace `1/d` by the weaker `1/b`, then use that the natural matching-event count `L` is
no larger than `s`. -/
theorem feigeKilian_integer_endpoint_ge_paper
    {d : ℕ} {b s : ℝ} {L : ℕ}
    (hd : 0 < d) (hb : b = 2 * (d : ℝ)) (hs : 0 ≤ s)
    (hL : (L : ℝ) ≤ s) :
    b ^ (-((s + 1) * s)) ≤ (1 / ((d : ℝ) * b ^ s)) ^ L := by
  have hdreal : (1 : ℝ) ≤ d := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
  have hbpos : 0 < b := by
    rw [hb]
    positivity
  have hbone : (1 : ℝ) ≤ b := by
    rw [hb]
    nlinarith
  have hdle : (d : ℝ) ≤ b := by
    rw [hb]
    nlinarith
  have hdenpos : 0 < (d : ℝ) * b ^ s := by positivity
  have hden : (d : ℝ) * b ^ s ≤ b ^ (s + 1) := by
    rw [Real.rpow_add hbpos]
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hdle (Real.rpow_nonneg hbpos.le s))
  have hbase : b ^ (-(s + 1)) ≤ 1 / ((d : ℝ) * b ^ s) := by
    rw [Real.rpow_neg hbpos.le]
    have hdenpos' : 0 < b ^ (s + 1) := Real.rpow_pos_of_pos hbpos _
    simpa [one_div] using (one_div_le_one_div_of_le hdenpos hden)
  have hbasepow :
      (b ^ (-(s + 1))) ^ L ≤ (1 / ((d : ℝ) * b ^ s)) ^ L :=
    pow_le_pow_left₀ (by positivity) hbase L
  have hpowL : (b ^ (-(s + 1))) ^ L = b ^ (-(s + 1) * (L : ℝ)) := by
    calc
      (b ^ (-(s + 1))) ^ L = (b ^ (-(s + 1))) ^ (L : ℝ) := by
        rw [Real.rpow_natCast]
      _ = b ^ (-(s + 1) * (L : ℝ)) :=
        (Real.rpow_mul hbpos.le _ _).symm
  have hexp : -((s + 1) * s) ≤ -(s + 1) * (L : ℝ) := by
    have hsp : 0 ≤ s + 1 := by linarith
    nlinarith
  have hpowexp : b ^ (-((s + 1) * s)) ≤ b ^ (-(s + 1) * (L : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbone hexp
  exact hpowexp.trans (hpowL ▸ hbasepow)

/-- The exponent `(⌊s⌋ + 1 - s) / (s (⌊s⌋ + 1))` produced by rounding in the paper's choice of the
top-support size. -/
def feigeKilianRoundingExponent (s : ℝ) : ℝ :=
  ((Nat.floor s : ℝ) + 1 - s) /
    (s * ((Nat.floor s : ℝ) + 1))

/-- The rounding condition `2b < N'^ρ`, with `ρ = feigeKilianRoundingExponent s`, which the paper
leaves implicit in its large-size argument, follows from `N^η ≤ N'` (the repeated carrier is not
small) and the growth condition `2b < N^{η ρ}` on the base size. -/
theorem feigeKilian_rounding_condition_of_base_growth
    {N N' s eta b : ℝ}
    (hN : 0 < N) (hs : 0 < s)
    (hbase : N ^ eta ≤ N')
    (hgrowth : 2 * b < N ^ (eta * feigeKilianRoundingExponent s)) :
    2 * b < N' ^ feigeKilianRoundingExponent s := by
  have hfloor : (Nat.floor s : ℝ) ≤ s := Nat.floor_le hs.le
  have hfloor_succ : s < (Nat.floor s : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one s
  have hdenpos : 0 < s * ((Nat.floor s : ℝ) + 1) := by
    positivity
  have hdelta : 0 ≤ feigeKilianRoundingExponent s := by
    unfold feigeKilianRoundingExponent
    exact (div_nonneg (by linarith) hdenpos.le)
  have hpow :
      (N ^ eta) ^ feigeKilianRoundingExponent s ≤
        N' ^ feigeKilianRoundingExponent s := by
    exact Real.rpow_le_rpow (by positivity) hbase hdelta
  calc
    2 * b < N ^ (eta * feigeKilianRoundingExponent s) := hgrowth
    _ = (N ^ eta) ^ feigeKilianRoundingExponent s := by
      rw [Real.rpow_mul hN.le]
    _ ≤ N' ^ feigeKilianRoundingExponent s := hpow

/-- **Feige–Kilian [23], the impossibility theorem.**  If `G` is `η`-soft with `1 < |E|^η` and its
question graph has degree at most `d`, then every correlated repetition `R` of `G` using at most
`c log₂ |E|` random bits has value at least `(2d)^{-(2c/η + 1)(2c/η)}`.  The paper works with an
infinite family of games and leaves a rounding slack in its parameter choice implicit; this
finite statement assumes it as `hround`, which holds trivially when `c = 0`. -/
theorem feigeKilian_value_lower_bound
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {η : ℝ} {d : ℕ}
    (hη : 0 < η) (hd : 0 < d)
    (hcardη : 1 < (Fintype.card E : ℝ) ^ η)
    (hsoft : edgeGameSoft G η)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E') {c : ℝ} (hc : 0 ≤ c)
    (hbits : EdgeGame.RepeatedEdgeGame.randomBitsAtMost R c)
    (hround : c = 0 ∨
      2 * (2 * (d : ℝ)) <
        (Fintype.card E' : ℝ) ^
          (((Nat.floor (2 * c / η) : ℝ) + 1 - 2 * c / η) /
            ((2 * c / η) * ((Nat.floor (2 * c / η) : ℝ) + 1)))) :
    (2 * (d : ℝ)) ^ (-((2 * c / η + 1) * (2 * c / η))) ≤ R.H.value := by
  by_cases hc0 : c = 0
  · subst c
    have hseed := repeatedEdge_seedCard_le_pow R hbits
    have hseed_le : (Fintype.card E' : ℝ) ≤ 1 := by
      simpa using hseed
    have hseed_le_nat : Fintype.card E' ≤ 1 := by
      exact_mod_cast hseed_le
    have hseed_eq : Fintype.card E' = 1 := by
      have hseed_pos : 0 < Fintype.card E' :=
        Fintype.card_pos_iff.mpr (inferInstance : Nonempty E')
      omega
    have hlocal : ∀ e, ∃ a : A, ∃ b : B, G.accept e a b :=
      edgeGameSoft.edgeLocallySatisfiable G hsoft hcardη
    have hvalue := R.value_eq_one_of_card_eq_one hseed_eq hlocal
    have htarget :
        (2 * (d : ℝ)) ^ (-((2 * (0 : ℝ) / η + 1) * (2 * (0 : ℝ) / η))) = 1 := by
      simp
    rw [htarget, hvalue]
  · have hbase : (1 : ℝ) ≤ 2 * (d : ℝ) := by
      have hd' : (1 : ℝ) ≤ d := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
      nlinarith
    have hs : 0 ≤ 2 * c / η :=
      div_nonneg (mul_nonneg (by norm_num) hc) hη.le
    have hsum : 0 ≤ 2 * c / η + 1 := by linarith
    have hexponent : -((2 * c / η + 1) * (2 * c / η)) ≤ 0 := by
      have hprod : 0 ≤ (2 * c / η + 1) * (2 * c / η) :=
        mul_nonneg hsum hs
      linarith
    have htarget :
        (2 * (d : ℝ)) ^ (-((2 * c / η + 1) * (2 * c / η))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase hexponent
    by_cases hsmall : (Fintype.card E' : ℝ) < (Fintype.card E : ℝ) ^ η
    · have hvalue := repeatedEdge_value_eq_one_of_card_lt_soft G hsoft R hsmall
      rw [hvalue]
      exact htarget
    · rcases hround with hround_zero | hround_pos
      · exact (hc0 hround_zero).elim
      have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hNpos : (0 : ℝ) < Fintype.card E := by
        exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty E)
      have hseed := repeatedEdge_seedCard_le_pow R hbits
      have hrel :
          (Fintype.card E' : ℝ) ^ (2 / (2 * c / η)) ≤
            (Fintype.card E : ℝ) ^ η := by
        have hpow := Real.rpow_le_rpow (by positivity :
          (0 : ℝ) ≤ Fintype.card E') hseed (by positivity : 0 ≤ 2 / (2 * c / η))
        have hexp : c * (2 / (2 * c / η)) = η := by
          field_simp
        calc
          (Fintype.card E' : ℝ) ^ (2 / (2 * c / η)) ≤
              ((Fintype.card E : ℝ) ^ c) ^ (2 / (2 * c / η)) := hpow
          _ = (Fintype.card E : ℝ) ^ (c * (2 / (2 * c / η))) := by
            rw [Real.rpow_mul hNpos.le]
          _ = (Fintype.card E : ℝ) ^ η := by rw [hexp]
      have hN' : 1 < (Fintype.card E' : ℝ) := by
        exact lt_of_lt_of_le hcardη (le_of_not_gt hsmall)
      have hbase_strict : (1 : ℝ) < 2 * (d : ℝ) := by
        have hd' : (1 : ℝ) ≤ d := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
        nlinarith
      obtain ⟨q, r, L, hq, halpha, hroot, hbudget, hcard, hL⟩ :=
        exists_feigeKilian_integer_parameters_of_rounding
          (N := (Fintype.card E : ℝ)) (N' := (Fintype.card E' : ℝ))
          (s := 2 * c / η) (η := η) (b := 2 * (d : ℝ))
          hN' (by positivity) hbase_strict hrel hround_pos
      have hfinite := feigeKilian_value_lower_bound_of_integer_parameters
        (G := G) hd hcardη hsoft hdegree R hq halpha hroot hbudget hcard
      have hendpoint := feigeKilian_integer_endpoint_ge_paper
        (b := 2 * (d : ℝ)) (s := 2 * c / η) (L := L) hd rfl hs hL
      exact hendpoint.trans hfinite

/-- A finite form with the eventual rounding slack expressed at the base-game scale.
The growth premise is used only when the repeated carrier is not small; otherwise the bound
follows directly from softness. -/
theorem feigeKilian_value_lower_bound_of_base_growth
    [Nonempty A] [Nonempty B] [Nonempty E]
    (G : EdgeGame X Y A B E) {eta : ℝ} {d : ℕ}
    (heta : 0 < eta) (hd : 0 < d)
    (hcardeta : 1 < (Fintype.card E : ℝ) ^ eta)
    (hsoft : edgeGameSoft G eta)
    (hdegree : questionDegreeAtMost G d)
    {k : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame G k E') {c : ℝ} (hc : 0 ≤ c)
    (hbits : EdgeGame.RepeatedEdgeGame.randomBitsAtMost R c)
    (hgrowth : c = 0 ∨
      2 * (2 * (d : ℝ)) <
        (Fintype.card E : ℝ) ^
          (eta * feigeKilianRoundingExponent (2 * c / eta))) :
    (2 * (d : ℝ)) ^ (-((2 * c / eta + 1) * (2 * c / eta))) ≤ R.H.value := by
  by_cases hc0 : c = 0
  · exact feigeKilian_value_lower_bound
      (G := G) heta hd hcardeta hsoft hdegree R hc hbits (Or.inl hc0)
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hs : 0 < 2 * c / eta := by
      positivity
    rcases hgrowth with hgrowth_zero | hgrowth
    · exact (hc0 hgrowth_zero).elim
    by_cases hsmall : (Fintype.card E' : ℝ) < (Fintype.card E : ℝ) ^ eta
    · have hvalue := repeatedEdge_value_eq_one_of_card_lt_soft G hsoft R hsmall
      rw [hvalue]
      have hbase : (1 : ℝ) ≤ 2 * (d : ℝ) := by
        have hd' : (1 : ℝ) ≤ d := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))
        nlinarith
      have hexponent : -((2 * c / eta + 1) * (2 * c / eta)) ≤ 0 := by
        have hsnonneg : 0 ≤ 2 * c / eta := hs.le
        have hprod : 0 ≤ (2 * c / eta + 1) * (2 * c / eta) :=
          mul_nonneg (by linarith) hsnonneg
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hbase hexponent
    · have hNpos : (0 : ℝ) < Fintype.card E := by
        exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty E)
      have hbase : (Fintype.card E : ℝ) ^ eta ≤ (Fintype.card E' : ℝ) :=
        le_of_not_gt hsmall
      have hround :
          2 * (2 * (d : ℝ)) <
            (Fintype.card E' : ℝ) ^ feigeKilianRoundingExponent (2 * c / eta) := by
        exact feigeKilian_rounding_condition_of_base_growth hNpos hs hbase hgrowth
      exact feigeKilian_value_lower_bound
        (G := G) heta hd hcardeta hsoft hdegree R hc hbits
        (Or.inr (by simpa [feigeKilianRoundingExponent] using hround))

/-- The Feige–Kilian value bound specialized to the regular orientation game.  The only
graph-specific input beyond the softness transfer is the exact left/right dart-fiber
calculation. -/
theorem feigeKilian_orientationGame_value_lower_bound
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [LinearOrder V] [DecidableEq V] [Nonempty H.Dart]
    (η : ℝ) (n d k : ℕ) (hcard : Fintype.card V = n)
    (hreg : H.IsRegularOfDegree d) (hk : 0 < k) (hη : 0 < η) (hd : 0 < d)
    (hd4 : 4 ≤ d)
    (hthreshold : 1 < (Fintype.card H.Dart : ℝ) ^ η)
    (hdegree : d ^ 2 * Nat.floor ((Fintype.card H.Dart : ℝ) ^ η) < n)
    (hexpand : ∀ Q : Finset V, Q.card ≤ Fintype.card V / d →
      Games.FeigeKilian.edgeExpansionAtLeast H d k Q)
    {r : ℕ} {E' : Type*} [Fintype E'] [Nonempty E']
    (R : EdgeGame.RepeatedEdgeGame
      (Games.FeigeKilian.orientationGame H k) r E')
    {c : ℝ} (hc : 0 ≤ c)
    (hbits : EdgeGame.RepeatedEdgeGame.randomBitsAtMost R c)
    (hround : c = 0 ∨
      2 * (2 * (d : ℝ)) <
        (Fintype.card E' : ℝ) ^
          (((Nat.floor (2 * c / η) : ℝ) + 1 - 2 * c / η) /
            ((2 * c / η) * ((Nat.floor (2 * c / η) : ℝ) + 1)))) :
    (2 * (d : ℝ)) ^ (-((2 * c / η + 1) * (2 * c / η))) ≤ R.H.value := by
  have hfstCard : ∀ x : V,
      (Finset.univ.filter (fun e : H.Dart => e.fst = x)).card = d := by
    intro x
    rw [H.dart_fst_fiber_card_eq_degree x, hreg.degree_eq]
  have hsndCard : ∀ y : V,
      (Finset.univ.filter (fun e : H.Dart => e.snd = y)).card = d := by
    intro y
    let reversal : {e : H.Dart // e.snd = y} ≃ {e : H.Dart // e.fst = y} :=
      { toFun := fun e => ⟨e.1.symm, e.2⟩
        invFun := fun e => ⟨e.1.symm, e.2⟩
        left_inv := by
          intro e
          apply Subtype.ext
          simp
        right_inv := by
          intro e
          apply Subtype.ext
          simp }
    have hsubSnd : Fintype.card {e : H.Dart // e.snd = y} =
        (Finset.univ.filter (fun e : H.Dart => e.snd = y)).card := by
      apply Fintype.card_of_subtype
      intro e
      simp
    have hsubFst : Fintype.card {e : H.Dart // e.fst = y} =
        (Finset.univ.filter (fun e : H.Dart => e.fst = y)).card := by
      apply Fintype.card_of_subtype
      intro e
      simp
    calc
      (Finset.univ.filter (fun e : H.Dart => e.snd = y)).card =
          Fintype.card {e : H.Dart // e.snd = y} := hsubSnd.symm
      _ = Fintype.card {e : H.Dart // e.fst = y} := Fintype.card_congr reversal
      _ = (Finset.univ.filter (fun e : H.Dart => e.fst = y)).card := hsubFst
      _ = d := hfstCard y
  have hdegreeGraph :
      questionDegreeAtMost
        (Games.FeigeKilian.orientationGame H k) d := by
    unfold questionDegreeAtMost
    constructor
    · intro x
      unfold edgeLeftQuestionDegree EdgeGame.leftDegreeOn
      have hfilter :
          @Finset.filter H.Dart
              (fun e : H.Dart =>
                (Games.FeigeKilian.orientationGame H k).left e = x)
              (fun e => Classical.propDecidable
                ((Games.FeigeKilian.orientationGame H k).left e = x))
              (Finset.univ : Finset H.Dart) =
            Finset.univ.filter (fun e : H.Dart => e.fst = x) := by
        calc
          _ = Finset.univ.filter (fun e : H.Dart =>
              (Games.FeigeKilian.orientationGame H k).left e = x) :=
            Finset.filter_congr_decidable _ _ _
          _ = Finset.univ.filter (fun e : H.Dart => e.fst = x) := by
            apply Finset.filter_congr
            intro e _
            rfl
      rw [hfilter]
      exact (hfstCard x).le
    · intro y
      unfold edgeRightQuestionDegree EdgeGame.rightDegreeOn
      have hfilter :
          @Finset.filter H.Dart
              (fun e : H.Dart =>
                (Games.FeigeKilian.orientationGame H k).right e = y)
              (fun e => Classical.propDecidable
                ((Games.FeigeKilian.orientationGame H k).right e = y))
              (Finset.univ : Finset H.Dart) =
            Finset.univ.filter (fun e : H.Dart => e.snd = y) := by
        calc
          _ = Finset.univ.filter (fun e : H.Dart =>
              (Games.FeigeKilian.orientationGame H k).right e = y) :=
            Finset.filter_congr_decidable _ _ _
          _ = Finset.univ.filter (fun e : H.Dart => e.snd = y) := by
            apply Finset.filter_congr
            intro e _
            rfl
      rw [hfilter]
      exact (hsndCard y).le
  have hsoft := feigeKilian_orientationGame_edgeGameSoft_of_floor
    H η n d k hcard hreg hk hd4 hthreshold hdegree hexpand
  exact feigeKilian_value_lower_bound
    (G := Games.FeigeKilian.orientationGame H k)
    hη hd hthreshold hsoft hdegreeGraph R hc hbits hround

end FeigeKilian

end

end PCP.SlidingScale
