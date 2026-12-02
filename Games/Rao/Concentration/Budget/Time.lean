import Games.Rao.Concentration.Ceil

/-!
# Rao's concentration time equation

Rao defines `t` by equation (4),

`2^{-γ²(n-t)+tc} = (1 - ε + 25γ)^t`.

This file defines the real solution `raoConcentrationTime γ n c ε`, proves the equation, and
states the concentration tail for prefix length `k` under the exponent condition
`(-log₂(1 - ε + δ/4)) k ≤ (δ/400)² |outside S|`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- `2^{log₂ a} = a` for `a > 0`. -/
theorem pow2_log2_of_pos {a : ℝ} (ha : 0 < a) : pow2 (log2 a) = a := by
  unfold pow2 log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hmul : Real.log 2 * (Real.log a / Real.log 2) = Real.log a := by
    field_simp [hlog2]
  rw [hmul, Real.exp_log ha]

/-- `2^{(log₂ a) t} = a^t` for `a > 0` and real `t`. -/
theorem pow2_log2_mul {a t : ℝ} (ha : 0 < a) :
    pow2 (log2 a * t) = a ^ t := by
  unfold pow2 log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Real.rpow_def_of_pos ha]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hmul : Real.log 2 * (Real.log a / Real.log 2 * t) = Real.log a * t := by
    field_simp [hlog2]
  rw [hmul]

/-- Rao's concentration time `t = γ² n / (c + γ² - log₂(1 - ε + 25γ))`, the solution of
equation (4). Here `n` is real; the integer argument rounds `t` separately. -/
def raoConcentrationTime (γ n c ε : ℝ) : ℝ :=
  γ ^ 2 * n / (c + γ ^ 2 - log2 (1 - ε + 25 * γ))

/-- The linear form `γ² n = t (c + γ² - log₂(1 - ε + 25γ))` of equation (4) for
`t = raoConcentrationTime γ n c ε`. -/
theorem raoConcentrationTime_linear_identity {γ n c ε : ℝ}
    (hden : c + γ ^ 2 - log2 (1 - ε + 25 * γ) ≠ 0) :
    γ ^ 2 * n =
      raoConcentrationTime γ n c ε * (c + γ ^ 2 - log2 (1 - ε + 25 * γ)) := by
  unfold raoConcentrationTime
  have hden' : c + γ ^ 2 - log2 (1 - ε + γ * 25) ≠ 0 := by
    convert hden using 2
    ring_nf
  field_simp [hden']

/-- Rao's equation (4): `t = raoConcentrationTime γ n c ε` satisfies
`2^{-γ²(n-t)+tc} = (1 - ε + 25γ)^t`, when `1 - ε + 25γ > 0` and the denominator is nonzero. -/
theorem raoConcentrationTime_pow_identity {γ n c ε : ℝ}
    (ha : 0 < 1 - ε + 25 * γ)
    (hden : c + γ ^ 2 - log2 (1 - ε + 25 * γ) ≠ 0) :
    pow2 (-(γ ^ 2) * (n - raoConcentrationTime γ n c ε) +
        raoConcentrationTime γ n c ε * c) =
      (1 - ε + 25 * γ) ^ raoConcentrationTime γ n c ε := by
  let a : ℝ := 1 - ε + 25 * γ
  let t : ℝ := raoConcentrationTime γ n c ε
  have hlin : γ ^ 2 * n = t * (c + γ ^ 2 - log2 a) := by
    dsimp [t, a]
    exact raoConcentrationTime_linear_identity hden
  have hexp : -(γ ^ 2) * (n - t) + t * c = log2 a * t := by
    nlinarith
  rw [show raoConcentrationTime γ n c ε = t by rfl]
  rw [hexp]
  exact pow2_log2_mul (by simpa [a] using ha)

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The concentration tail of `rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_budget` with
`x = -log₂(1 - ε + δ/4)`: under the size condition and
`(-log₂(1 - ε + δ/4)) k ≤ (δ/400)² |outside S|` for every set `S` of fewer than `k` coordinates,
`P[at least ⌈(1 - ε + δ) n⌉ wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_log_budget
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k : ℕ} {ε δ : ℝ}
    (hkn : k ≤ n)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hsize :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
          (outsideCard S : ℝ))
    (hbudget :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (-log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
          (δ / 400) ^ 2 * (outsideCard S : ℝ)) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  exact G.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_budget n σ
    hkn (le_of_lt hbasePos) hdenBase hkSmall hval hδ
    (by simpa using le_of_eq (pow2_log2_of_pos hbasePos))
    hsize hbudget

end

end

end Games.Rao
