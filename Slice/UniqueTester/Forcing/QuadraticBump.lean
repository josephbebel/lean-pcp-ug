import Mathlib.Tactic
import Probability.Events.Card
import Slice.BlockBump.CoordinateBump
import Slice.BlockBump.FiberTail
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean
import Slice.BlockBump.AvgMinTail
import Slice.UniqueTester.Iteration.InfluenceBound
import Slice.UniqueTester.Forcing.Bridge
open Finset

/-!
# Quadratic bump identities for slice densities
-/

namespace Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

section Definitions

/-- A **quadratic bump** at mean `μ`: some coordinate satisfies `αᵢ ≥ μ + κ·μ²`. -/
def hasQuadraticBump (U : Finset (Slice n r)) (κ μ : ℝ) : Prop :=
  ∃ i : Fin n, conditionalMean (indicator U) i ≥ μ + κ * μ^2

end Definitions

section BasicLemmas

/--
**Linear bump ⇒ quadratic bump (bounded-mean conversion).**

This is the easy reduction used to discharge the “singleton bump branch” when the goal is only a
quadratic bump.

Proof idea:
1. From `hasSingletonBump U c₀ μ` pick `i` with `αᵢ > (1+c₀)μ = μ + c₀μ`.
2. Use `0 ≤ μ`, `0 ≤ c₀`, and `μ ≤ μ⋆` to bound `c₀μ ≥ (c₀/μ⋆)·μ²` (requires `0 < μ⋆`).
3. Conclude `αᵢ ≥ μ + (c₀/μ⋆)·μ²`.
-/
lemma hasSingletonBump_implies_hasQuadraticBump
    (U : Finset (Slice n r))
    (c₀ μ μStar : ℝ)
    (hμ_nonneg : 0 ≤ μ)
    (hc₀_nonneg : 0 ≤ c₀)
    (hμ_le : μ ≤ μStar)
    (hμStar_pos : 0 < μStar)
    (hB : hasSingletonBump U c₀ μ) :
    hasQuadraticBump (n:=n) (r:=r) U (c₀ / μStar) μ := by
  rcases hB with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  -- It suffices to lower bound `(1+c₀)μ` by `μ + (c₀/μStar)μ²`.
  have hi' : (1 + c₀) * μ ≤ conditionalMean (indicator U) i := le_of_lt hi
  refine le_trans ?_ hi'
  -- Reduce to an inequality on the `c₀μ` term.
  have hμ_div_le : μ / μStar ≤ (1 : ℝ) := by
    have hμStar_inv_nonneg : 0 ≤ (μStar)⁻¹ := by
      exact inv_nonneg.mpr (le_of_lt hμStar_pos)
    have h := mul_le_mul_of_nonneg_right hμ_le hμStar_inv_nonneg
    -- `μ * μStar⁻¹ ≤ μStar * μStar⁻¹ = 1`
    simpa [div_eq_mul_inv, hμStar_pos.ne'] using h
  have h_c0μ_nonneg : 0 ≤ c₀ * μ := mul_nonneg hc₀_nonneg hμ_nonneg
  have hmul :
      c₀ * μ * (μ / μStar) ≤ c₀ * μ := by
    -- multiply `μ/μStar ≤ 1` by the nonnegative factor `c₀μ`
    have := mul_le_mul_of_nonneg_left hμ_div_le h_c0μ_nonneg
    simpa [mul_assoc] using this
  -- Now rewrite both sides and finish by `linarith`.
  have hrewrite : (c₀ / μStar) * μ^2 = c₀ * μ * (μ / μStar) := by
    -- purely algebraic
    simp [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
  -- `(1+c₀)μ = μ + c₀μ`
  -- and `c₀μ ≥ (c₀/μStar)μ²` by the previous bound.
  have h_c0μ_ge : c₀ * μ ≥ (c₀ / μStar) * μ^2 := by
    -- use the `hmul` inequality and rewrite RHS
    have : c₀ * μ ≥ c₀ * μ * (μ / μStar) := by
      linarith [hmul]
    simpa [hrewrite] using this
  -- Assemble: `μ + (c₀/μStar)μ² ≤ μ + c₀μ = (1+c₀)μ`.
  linarith [h_c0μ_ge]

/--
**Energy bound from small boundary at scale `η·μ`.**

If `μ = mean(1_U) > 0` and `conductance(1_U) ≤ η·μ`, then
`energy(1_U) ≤ η·μ²`.

Proof idea:
Unfold `conductance = energy / mean`, rewrite with `hμ`, and multiply both sides by `μ > 0`.
You may want a small helper lemma `energy = conductance * mean` in the `μ > 0` case (compare the
proof inside `Slice/UniqueTester/Iteration/InfluenceBound.lean:971`).
-/
lemma energy_indicator_le_of_conductance_le_mul_mean
    (U : Finset (Slice n r))
    (μ η : ℝ)
    (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (hΦ : conductance (indicator U) ≤ η * μ) :
    energy (indicator U) ≤ η * μ^2 := by
  -- Unfold conductance and rewrite the mean as `μ`.
  have hΦ' : energy (indicator U) / μ ≤ η * μ := by
    simpa [conductance, hμ] using hΦ
  -- Clear the denominator `μ` (positive by hypothesis).
  have hE : energy (indicator U) ≤ (η * μ) * μ := by
    exact (div_le_iff₀ hμ_pos).1 hΦ'
  -- Reassociate and rewrite `μ^2 = μ * μ`.
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hE

/--
**Small boundary ⇒ fiber-threshold second-moment control.**

Combines:
* Step 1 (`energy_indicator_le_of_conductance_le_mul_mean`), and
* `energy_threshold_identity` (`UST/FiberThreshold.lean:587`)

to upper bound `E_F[T(F)(N-T(F))]`, where `T(F) := fiberCount hr U F` and `N := n-r+1`.

Proof idea:
1. Set `N := n - r + 1` and rewrite `energy(1_U)` using `energy_threshold_identity` with that `N`.
2. Apply the energy upper bound from SB and clear denominators (positivity of `N(N-1)` needs `r < n`).
-/
lemma avg_threshold_mul_sub_le_of_small_boundary
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (μ η : ℝ)
    (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (hΦ : conductance (indicator U) ≤ η * μ) :
    let N : ℕ := n - r + 1
    avg (fun F : Slice n (r - 1) =>
        let T := (fiberCount hr U F : ℝ)
        T * ((N : ℝ) - T))
      ≤ η * μ^2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
  classical
  intro N
  -- Energy bound from the SB hypothesis.
  have hEnergy_le : energy (indicator U) ≤ η * μ^2 :=
    energy_indicator_le_of_conductance_le_mul_mean (n:=n) (r:=r)
      U μ η hμ hμ_pos hΦ

  -- Rewrite energy using the threshold identity.
  have hId :
      energy (indicator U)
        =
        (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
          avg (fun F : Slice n (r - 1) =>
            let T := (fiberCount hr U F : ℝ)
            T * ((N : ℝ) - T)) := by
    simpa using
      (energy_threshold_identity (n:=n) (r:=r)
        (hr:=hr) (hrn:=hrn) (U:=U) (N:=N) (hN:=rfl))

  -- Positivity of the normalizing factor `↑N * (↑N - 1)`.
  have hN_pos : (0 : ℝ) < (N : ℝ) := N_pos_of_r_lt_n (n:=n) (r:=r) (N:=N) hrn rfl
  have hN_gt_one_nat : 1 < N := by
    have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
    have : Nat.succ 0 < Nat.succ (n - r) := Nat.succ_lt_succ hnr_pos
    -- `Nat.succ (n-r) = n-r+1 = N`
    simpa [N, Nat.succ_eq_add_one] using this
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN_gt_one_nat
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let denom : ℝ := (N : ℝ) * ((N : ℝ) - 1)
  have hden_pos : 0 < denom := by
    dsimp [denom]
    exact mul_pos hN_pos hNm1_pos
  have hden_ne : denom ≠ 0 := ne_of_gt hden_pos

  -- Solve for the average term using the identity.
  have hAvg_eq : avg (fun F : Slice n (r - 1) =>
        let T := (fiberCount hr U F : ℝ)
        T * ((N : ℝ) - T))
      = energy (indicator U) * denom := by
    -- Multiply the identity by `denom` and simplify.
    have : energy (indicator U) * denom
        =
        avg (fun F : Slice n (r - 1) =>
          let T := (fiberCount hr U F : ℝ)
          T * ((N : ℝ) - T)) := by
      -- `energy = (1/denom) * avg`
      have hId' : energy (indicator U) =
          (1 / denom) *
            avg (fun F : Slice n (r - 1) =>
              let T := (fiberCount hr U F : ℝ)
              T * ((N : ℝ) - T)) := by
        -- `denom` is definitional equal to `↑N * (↑N - 1)`.
        simpa [denom] using hId
      -- Clear the `1/denom` factor.
      calc
        energy (indicator U) * denom
            = ((1 / denom) *
                avg (fun F : Slice n (r - 1) =>
                  let T := (fiberCount hr U F : ℝ)
                  T * ((N : ℝ) - T))) * denom := by
                simp [hId', mul_assoc]
        _ = avg (fun F : Slice n (r - 1) =>
              let T := (fiberCount hr U F : ℝ)
              T * ((N : ℝ) - T)) := by
              simp [one_div, hden_ne, mul_comm]
    simpa [denom, mul_comm, mul_left_comm, mul_assoc] using this.symm

  -- Compare to the desired RHS, rewriting `↑(N-1)` as `↑N - 1`.
  have hN_ge_one : (1 : ℕ) ≤ N := by
    -- `N = (n-r)+1` so it is at least 1.
    have h0 : (0 : ℕ) ≤ n - r := Nat.zero_le _
    have h1 : Nat.succ 0 ≤ Nat.succ (n - r) := Nat.succ_le_succ h0
    simp [N]
  have hcast_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    simpa using (Nat.cast_sub (R:=ℝ) (m:=1) (n:=N) hN_ge_one)

  -- Finish by bounding `energy` and multiplying by the positive factor.
  calc
    avg (fun F : Slice n (r - 1) =>
          let T := (fiberCount hr U F : ℝ)
          T * ((N : ℝ) - T))
        = energy (indicator U) * denom := hAvg_eq
    _ ≤ (η * μ^2) * denom := by
          exact mul_le_mul_of_nonneg_right hEnergy_le (le_of_lt hden_pos)
    _ = η * μ^2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
          -- Expand `denom` and rewrite the `(N-1)` factor.
          simp [denom, hcast_sub, mul_assoc, mul_left_comm, mul_comm]

/--
**Lower bound on `E[T(F)^2]` from SB.**

This is a bookkeeping lemma to prepare a Paley–Zygmund tail estimate.

Proof idea:
Use the identity `T(N-T) = N·T - T^2`, average over fibers, and then substitute:
* `E[T] = μ·N` via `avg_fiberCount_eq_mean_times_N` (`Slice/BlockBump/AvgMinTail.lean:69`),
* the upper bound on `E[T(N-T)]` from `avg_threshold_mul_sub_le_of_small_boundary`.
-/
lemma avg_threshold_sq_ge_of_small_boundary
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (μ η : ℝ)
    (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (hΦ : conductance (indicator U) ≤ η * μ) :
    let N : ℕ := n - r + 1
    avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ)^2)
      ≥ μ * (N : ℝ)^2 - η * μ^2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
  classical
  intro N
  -- Nonempty fiber space (needed for `avg` bookkeeping).
  have : Nonempty (Slice n (r - 1)) := slice_r_minus_one_nonempty (le_of_lt hrn)
  -- Abbreviation for the threshold as a real-valued function on fibers.
  let Tfun : Slice n (r - 1) → ℝ := fun F => (fiberCount hr U F : ℝ)

  -- Bound on `E[T(N-T)]` from small boundary (previous lemma).
  have hTN :
      avg (fun F : Slice n (r - 1) =>
            let T := Tfun F
            T * ((N : ℝ) - T))
        ≤ η * μ^2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    -- `avg_threshold_mul_sub_le_of_small_boundary` has a `let N := n-r+1`; rewrite our goal with
    -- `simp [N]` so the two match.
    have h :=
      avg_threshold_mul_sub_le_of_small_boundary (n:=n) (r:=r)
        (hr:=hr) (hrn:=hrn) (U:=U)
        (μ:=μ) (η:=η) (hμ:=hμ) (hμ_pos:=hμ_pos) (hΦ:=hΦ)
    simpa [N, Tfun] using h

  -- First moment identity: `E[T] = μ·N`.
  have hT_avg : avg (fun F : Slice n (r - 1) => Tfun F) = μ * (N : ℝ) := by
    -- Avoid `avg_fiberCount_eq_mean_times_N` here; in this repo it can be expensive to
    -- elaborate at general parameters.  Instead derive it directly from `mean_threshold_identity`
    -- by multiplying by `N`.
    have hmt : mean (indicator U) =
        avg (fun F : Slice n (r - 1) => (Tfun F) / (N : ℝ)) := by
      -- `mean_threshold_identity` is the basic identity: μ = E[T/N].
      simpa [Tfun] using
        (mean_threshold_identity (n:=n) (r:=r)
          (hr:=hr) (hrn:=le_of_lt hrn) (U:=U) (N:=N) (hN:=rfl))
    have hμ' : μ = avg (fun F : Slice n (r - 1) => (Tfun F) / (N : ℝ)) := by
      simpa [hμ] using hmt
    have hN_ne : (N : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) := N_pos_of_r_lt_n (n:=n) (r:=r) (N:=N) hrn rfl
      exact ne_of_gt this
    have hdiv :
        avg (fun F : Slice n (r - 1) => (Tfun F) / (N : ℝ)) * (N : ℝ)
          = avg (fun F : Slice n (r - 1) => Tfun F) := by
      simpa using
        (avg_div_mul (f:=fun F : Slice n (r - 1) => Tfun F) (c:=(N : ℝ)) hN_ne)
    -- Multiply `μ = E[T/N]` by `N` and rewrite using `avg_div_mul`.
    calc
      avg (fun F : Slice n (r - 1) => Tfun F)
          = avg (fun F : Slice n (r - 1) => (Tfun F) / (N : ℝ)) * (N : ℝ) := by
              simpa [mul_comm] using hdiv.symm
      _ = μ * (N : ℝ) := by
              simp [hμ', mul_comm]

  -- Algebraic identity averaged: `E[T^2] = E[T]·N - E[T(N-T)]`.
  have hSq_decomp :
      avg (fun F : Slice n (r - 1) => (Tfun F)^2)
        =
        (avg (fun F : Slice n (r - 1) => Tfun F)) * (N : ℝ)
          - avg (fun F : Slice n (r - 1) =>
              let T := Tfun F
              T * ((N : ℝ) - T)) := by
    -- Pointwise identity `T^2 = T*N - T*(N-T)` and linearity of `avg`.
    have hpoint :
        (fun F : Slice n (r - 1) => (Tfun F)^2)
          =
        fun F : Slice n (r - 1) =>
          (Tfun F) * (N : ℝ) - (Tfun F) * ((N : ℝ) - (Tfun F)) := by
      funext F
      ring
    calc
      avg (fun F : Slice n (r - 1) => (Tfun F)^2)
          = avg (fun F : Slice n (r - 1) =>
                (Tfun F) * (N : ℝ) - (Tfun F) * ((N : ℝ) - (Tfun F))) := by
              simp [hpoint]
      _ = avg (fun F : Slice n (r - 1) => (Tfun F) * (N : ℝ))
            - avg (fun F : Slice n (r - 1) => (Tfun F) * ((N : ℝ) - (Tfun F))) := by
              unfold avg
              simp [Finset.sum_sub_distrib, sub_div]
      _ = (avg (fun F : Slice n (r - 1) => Tfun F)) * (N : ℝ)
            - avg (fun F : Slice n (r - 1) => (Tfun F) * ((N : ℝ) - (Tfun F))) := by
              have hmul :
                  avg (fun F : Slice n (r - 1) => (Tfun F) * (N : ℝ))
                    = (avg (fun F : Slice n (r - 1) => Tfun F)) * (N : ℝ) := by
                simpa using (avg_mul_const (f:=fun F : Slice n (r - 1) => Tfun F) (N : ℝ)).symm
              simp [hmul]

  -- Plug in `E[T] = μ·N` and use the upper bound on `E[T(N-T)]`.
  have hMain :
      μ * (N : ℝ)^2 - η * μ^2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ)
        ≤ avg (fun F : Slice n (r - 1) => (Tfun F)^2) := by
    -- Start from `a - bound ≤ a - E[T(N-T)]` with `a := μ·N^2`.
    have hsub :
        μ * (N : ℝ)^2 - η * μ^2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ)
          ≤ μ * (N : ℝ)^2
              - avg (fun F : Slice n (r - 1) =>
                  let T := Tfun F
                  T * ((N : ℝ) - T)) := by
      exact sub_le_sub_left hTN (μ * (N : ℝ)^2)
    -- Rewrite the RHS using the decomposition and the first moment identity.
    have hA :
        μ * (N : ℝ)^2
            - avg (fun F : Slice n (r - 1) =>
                let T := Tfun F
                T * ((N : ℝ) - T))
          =
        avg (fun F : Slice n (r - 1) => (Tfun F)^2) := by
      -- Use `hSq_decomp` and `hT_avg`.
      -- `N * avg T = N * (μN) = μN^2`.
      calc
        μ * (N : ℝ)^2
            - avg (fun F : Slice n (r - 1) =>
                let T := Tfun F
                T * ((N : ℝ) - T))
            =
          (avg (fun F : Slice n (r - 1) => Tfun F)) * (N : ℝ)
            - avg (fun F : Slice n (r - 1) =>
                let T := Tfun F
                T * ((N : ℝ) - T)) := by
              -- replace `μ * N^2` by `N * avg T` using `hT_avg`
              -- and commute factors.
              simp [pow_two, hT_avg, mul_comm, mul_left_comm]
        _ = avg (fun F : Slice n (r - 1) => (Tfun F)^2) := by
              simp [hSq_decomp]
    -- Combine.
    simpa [hA] using hsub

  -- Goal is the same inequality, just with `≥`.
  simpa [Tfun] using hMain

/-- Paley–Zygmund in the filtered-cardinality form for uniform averages. -/
lemma paleyZygmund_avg
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (Z : α → ℝ) (hZ_nonneg : ∀ x, 0 ≤ Z x)
    (c : ℝ) (hc : 0 ≤ c ∧ c < 1) :
    let m1 : ℝ := avg Z
    let m2 : ℝ := avg (fun x => (Z x)^2)
    (0 < m1) →
    ((Finset.univ.filter (fun x => c * m1 ≤ Z x)).card : ℝ) / (Fintype.card α : ℝ)
      ≥ (1 - c)^2 * m1^2 / m2 := by
  intro m1 m2 hm1_pos
  rw [← eventProb_eq_filterCard_div]
  exact Probability.paleyZygmund Z hm1_pos hc.1 hc.2.le

end BasicLemmas

section ForcingStep

/-- **Upper bound on E[T²]**: Since T(F) ≤ N for all fibers, we have E[T²] ≤ N · E[T] = μN².
This is the key bound that makes Paley-Zygmund work. -/
lemma avg_threshold_sq_le_mean_times_N_sq
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (μ : ℝ)
    (hμ : μ = mean (indicator U)) :
    let N : ℕ := n - r + 1
    avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ)^2)
      ≤ μ * (N : ℝ)^2 := by
  classical
  intro N
  have : Nonempty (Slice n (r - 1)) := slice_r_minus_one_nonempty (le_of_lt hrn)

  -- Key fact: T(F) ≤ N for all F (threshold can't exceed fiber complement size)
  have hT_le_N : ∀ F : Slice n (r - 1), (fiberCount hr U F : ℝ) ≤ (N : ℝ) := by
    intro F
    have h := fiberCount_le_N hr U F
    -- h : fiberCount hr U F ≤ Fintype.card (Fin n) - (r - 1)
    -- Need: fiberCount hr U F ≤ N = n - r + 1
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hrn' : r ≤ n := le_of_lt hrn
    have hsub : Fintype.card (Fin n) - (r - 1) = n - r + 1 := by
      rw [hcard]
      omega
    simp only [N, ← hsub]
    exact_mod_cast h

  -- Therefore T² ≤ T · N pointwise
  have hT_sq_le : ∀ F : Slice n (r - 1),
      (fiberCount hr U F : ℝ)^2 ≤ (fiberCount hr U F : ℝ) * (N : ℝ) := by
    intro F
    have hT_nonneg : 0 ≤ (fiberCount hr U F : ℝ) := Nat.cast_nonneg _
    calc (fiberCount hr U F : ℝ)^2
        = (fiberCount hr U F : ℝ) * (fiberCount hr U F : ℝ) := sq _
      _ ≤ (fiberCount hr U F : ℝ) * (N : ℝ) := by
          apply mul_le_mul_of_nonneg_left (hT_le_N F) hT_nonneg

  -- Average the pointwise bound
  have h_avg_le : avg (fun F => (fiberCount hr U F : ℝ)^2)
      ≤ avg (fun F => (fiberCount hr U F : ℝ) * (N : ℝ)) := by
    apply avg_le_of_pointwise
    exact hT_sq_le

  -- Simplify RHS: avg(T · N) = N · avg(T) = N · μN = μN²
  have h_rhs : avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ) * (N : ℝ))
      = (N : ℝ) * avg (fun F => (fiberCount hr U F : ℝ)) := by
    rw [← avg_mul_const, mul_comm]

  have hT_avg : avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ)) = μ * (N : ℝ) := by
    convert avg_fiberCount_eq_mean_times_N hr hrn U μ hμ N rfl

  calc avg (fun F => (fiberCount hr U F : ℝ)^2)
      ≤ avg (fun F => (fiberCount hr U F : ℝ) * (N : ℝ)) := h_avg_le
    _ = (N : ℝ) * avg (fun F => (fiberCount hr U F : ℝ)) := h_rhs
    _ = (N : ℝ) * (μ * (N : ℝ)) := by rw [hT_avg]
    _ = μ * (N : ℝ)^2 := by ring

/-- **Conditional means are antitone for left-compressed families.**
For i < j, we have α_i ≥ α_j where α_k = E[1_U | k ∈ S].
This follows because coordinate degrees are antitone under left-compression. -/
lemma conditionalMean_antitone_leftCompressed
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
    {i j : Fin n} (_hij : i < j) :
    conditionalMean (indicator U) j ≤ conditionalMean (indicator U) i := by
  -- This is exactly `BlockBump.alpha_monotone`, written with `≤` instead of `≥`.
  exact
    alpha_monotone (n := n) (r := r) (hr := hr) (hrn := Nat.le_of_lt hrn)
      (U := U) hLC (i := i) (j := j) _hij

/-- **Block average lower bound from coordinate bump.**
If `i` is the **last index** in the block `{0,...,m-1}` and `α_i ≥ b`, then
`blockAvgConditional ≥ b` by antitonicity (all earlier coordinates have conditional mean ≥ α_i). -/
lemma blockAvgConditional_ge_of_coord_ge
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U)
    (m : ℕ) (hm_pos : 0 < m) (hmn : m ≤ n)
    (b : ℝ)
    (i : Fin n) (hi_last : i.val + 1 = m)
    (hi_ge : conditionalMean (indicator U) i ≥ b) :
    blockAvgConditional (indicator U) m hmn ≥ b := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  unfold blockAvgConditional
  have h_each : ∀ j : Fin m, b ≤ conditionalMean (indicator U) (Fin.castLE hmn j) := by
    intro j
    -- Since `j.val < m = i.val + 1`, we have `castLE j ≤ i`.
    have hji_le : (Fin.castLE hmn j).val ≤ i.val := by
      have hj_lt : j.val < m := j.isLt
      have hj_le : j.val ≤ i.val := by
        have : j.val < i.val + 1 := by simp only [hi_last, Fin.is_lt]
        exact Nat.le_of_lt_succ this
      simpa [Fin.val_castLE] using hj_le
    rcases lt_or_eq_of_le hji_le with hlt | heq
    · -- `castLE j < i`, so its conditional mean is ≥ α_i ≥ b.
      have hmono :
          conditionalMean (indicator U) i
            ≤ conditionalMean (indicator U) (Fin.castLE hmn j) := by
        exact conditionalMean_antitone_leftCompressed (n := n) (r := r)
          (hr := hr) (hrn := hrn) U hLC (i := Fin.castLE hmn j) (j := i) hlt
      linarith [hi_ge, hmono]
    · -- `castLE j = i`, so this is exactly `hi_ge`.
      have hcast_eq : Fin.castLE hmn j = i := Fin.ext heq
      simpa [hcast_eq] using hi_ge

  -- Average of a pointwise-lower-bounded function is lower bounded by the same constant.
  have h_avg :
      avg (fun _j : Fin m => b)
        ≤ avg (fun j : Fin m => conditionalMean (indicator U) (Fin.castLE hmn j)) := by
    apply avg_le_of_pointwise
    intro j
    exact h_each j
  -- `avg` of a constant is the constant itself.
  have h_const : avg (fun _j : Fin m => b) = b := by
    unfold avg
    simp [Finset.sum_const, hm_pos.ne']
  -- Turn `avg(const b) ≤ ...` into the goal `b ≤ ...`.
  simpa [h_const] using h_avg

/-- The original fiber tail estimate follows from the bounded-range estimate. -/
lemma paleyZygmund_fiberTail_density
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (μ : ℝ)
    (hμ : μ = mean (indicator U))
    (hμ_pos : 0 < μ)
    (c : ℝ) (hc : 0 < c ∧ c < 1) :
    let N : ℕ := n - r + 1
    let t₀ : ℝ := c * μ * (N : ℝ)
    (Finset.univ.filter (fun F : Slice n (r - 1) => t₀ ≤ (fiberCount hr U F : ℝ))).card
        / (Fintype.card (Slice n (r - 1)) : ℝ) ≥ (1 - c)^2 * μ := by
  intro N t₀
  rw [ge_iff_le, ← eventProb_eq_filterCard_div]
  refine le_trans ?_ (fiberCount_tail_density hr hrn U μ hμ hc.1.le hc.2)
  have hcard : (0 : ℝ) < Fintype.card (Slice n r) := by
    simpa using (slice_r_minus_one_card_pos (n := n) (r := r + 1) (by omega))
  have hμ₁ : μ ≤ 1 := by
    rw [hμ, mean_indicator, div_le_one₀ hcard]
    exact_mod_cast Finset.card_le_univ U
  have hden : 0 < 1 - c * μ := by
    have := mul_le_mul_of_nonneg_left hμ₁ hc.1.le
    linarith
  have hden₁ : 1 - c * μ ≤ 1 := sub_le_self _ (mul_nonneg hc.1.le hμ_pos.le)
  have hnum : 0 ≤ (1 - c) * μ := mul_nonneg (sub_nonneg.mpr hc.2.le) hμ_pos.le
  calc
    (1 - c)^2 * μ ≤ (1 - c) * μ := by
      have hsq : (1 - c)^2 ≤ 1 - c := by
        nlinarith [mul_nonneg hc.1.le (sub_nonneg.mpr hc.2.le)]
      exact mul_le_mul_of_nonneg_right hsq hμ_pos.le
    _ ≤ (1 - c) * μ / (1 - c * μ) :=
      (le_div_iff₀ hden).2 (mul_le_of_le_one_right hnum hden₁)

end ForcingStep

section MainTheorems

end MainTheorems

end --noncomputable section

end Slice.UniqueTester
