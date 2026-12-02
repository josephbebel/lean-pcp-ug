import Games.Rao.Projection.FinalInduction
import Games.Rao.Concentration.Budget.Time

/-!
# Lemma 18 of Rao for projection games

This file proves Lemma 18 of Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*: for a projection game `G` of value at most `1 - ε`, every repeated strategy has a set of
`k` coordinates that it wins with probability at most
`max(2^{-β²(n-k)}, (1 - ε + 100β)^k)`, hence `val(G^n)` is at most this maximum. The main lemma
`mainLemma_projection` has slack `100β`, so `1 - ε + 100β` replaces Rao's printed
`1 - ε + 75β` throughout, including in the stopping time `raoProjectionTime`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- The stopping time `t = β² n / (β² - log₂(1 - ε + 100β))` of Rao's Equation (2), the solution
of `2^{-β²(n-t)} = (1 - ε + 100β)^t`, with `100β` in place of the paper's `75β`. -/
def raoProjectionTime (β n ε : ℝ) : ℝ :=
  β ^ 2 * n / (β ^ 2 - log2 (1 - ε + 100 * β))

/-- `β² n = t (β² - log₂(1 - ε + 100β))` for `t = raoProjectionTime β n ε`, when the denominator
is nonzero. -/
theorem raoProjectionTime_linear_identity {β n ε : ℝ}
    (hden : β ^ 2 - log2 (1 - ε + 100 * β) ≠ 0) :
    β ^ 2 * n =
      raoProjectionTime β n ε * (β ^ 2 - log2 (1 - ε + 100 * β)) := by
  unfold raoProjectionTime
  have hden' : β ^ 2 - log2 (1 - ε + β * 100) ≠ 0 := by
    convert hden using 2
    ring_nf
  field_simp [hden']

/-- Rao's Equation (2) with `100β` slack: `2^{-β²(n-t)} = (1 - ε + 100β)^t` for
`t = raoProjectionTime β n ε`, when `1 - ε + 100β > 0` and the denominator is nonzero. -/
theorem raoProjectionTime_pow_identity {β n ε : ℝ}
    (ha : 0 < 1 - ε + 100 * β)
    (hden : β ^ 2 - log2 (1 - ε + 100 * β) ≠ 0) :
    pow2 (-(β ^ 2) * (n - raoProjectionTime β n ε)) =
      (1 - ε + 100 * β) ^ raoProjectionTime β n ε := by
  let a : ℝ := 1 - ε + 100 * β
  let t : ℝ := raoProjectionTime β n ε
  have hlin : β ^ 2 * n = t * (β ^ 2 - log2 a) := by
    dsimp [t, a]
    exact raoProjectionTime_linear_identity hden
  have hexp : -(β ^ 2) * (n - t) = log2 a * t := by
    nlinarith
  rw [show raoProjectionTime β n ε = t by rfl]
  rw [hexp]
  exact pow2_log2_mul (by simpa [a] using ha)

section
open Games.ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- If `|S| < k`, then `2^{-β² m} ≤ 2^{-β²(n-k)}`, where `m` is the number of coordinates outside
`S`. -/
theorem _root_.Games.ProjectionGame.pow2_neg_beta_sq_outside_le_raoProjectionThreshold
    {β : ℝ} {n k : ℕ} (S : Finset (Fin n))
    (hcard : S.card < k) :
    pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤
      pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)) := by
  have hout : ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) :=
    sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S) hcard
  have hmul : β ^ 2 * ((n - k : ℕ) : ℝ) ≤ β ^ 2 * (outsideCard S : ℝ) := by
    exact mul_le_mul_of_nonneg_left hout (sq_nonneg β)
  exact pow2_le_pow2 (by nlinarith)

/-- `2^{-β²(n-k)} ≤ 2^{-β²(n-K)}` when `k ≤ K`. -/
theorem _root_.Games.ProjectionGame.pow2_neg_beta_sq_sub_le_of_le
    {β : ℝ} {n k K : ℕ} (hkK : k ≤ K) :
    pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)) ≤
      pow2 (-(β ^ 2) * ((n - K : ℕ) : ℝ)) := by
  have hsub : ((n - K : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hkK n
  have hmul : β ^ 2 * ((n - K : ℕ) : ℝ) ≤ β ^ 2 * ((n - k : ℕ) : ℝ) := by
    exact mul_le_mul_of_nonneg_left hsub (sq_nonneg β)
  exact pow2_le_pow2 (by nlinarith)

/-- Lemma 18 of Rao for a fixed strategy, with `100β` slack. If `val(G) ≤ 1 - ε`, `β > 0`,
`1 - ε + 100β ≥ 0`, `k ≤ n` and `log₂(1/(5β²)) / (2β²) ≤ n - k`, then the repeated strategy `σ`
wins some set of exactly `k` coordinates with probability at most
`max(2^{-β²(n-k)}, (1 - ε + 100β)^k)`. -/
theorem _root_.Games.ProjectionGame.exists_subset_with_small_win_prob_of_raoProjectionLemma18
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n k : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ))
    (hk : k ≤ n) :
    ∃ S : Finset (Fin n),
      S.card = k ∧
        G.rawWinsOnProb n σ S ≤
          max (pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ))) ((1 - ε + 100 * β) ^ k) := by
  classical
  let τ : ℝ := pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ))
  have hτ0 : 0 ≤ τ := by
    simp [τ, pow2_nonneg]
  have hsubset :=
    G.exists_subset_with_small_win_prob_of_mainLemma_upTo n σ k hval hβ hτ0 hc0
      (by
        intro S hS
        exact le_trans hsize
          (sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S) hS))
      (by
        intro S hS
        exact pow2_neg_beta_sq_outside_le_raoProjectionThreshold (β := β) S hS)
      k le_rfl hk
  simpa [τ] using hsubset

/-- Lemma 18 of Rao at the level of values, with `100β` slack: under the hypotheses of
`exists_subset_with_small_win_prob_of_raoProjectionLemma18`,
`val(G^n) ≤ max(2^{-β²(n-k)}, (1 - ε + 100β)^k)`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_max_of_raoProjectionLemma18
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n k : ℕ) {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ))
    (hk : k ≤ n) :
    (G.parallelRepeat n).value ≤
      max (pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ))) ((1 - ε + 100 * β) ^ k) := by
  classical
  exact G.parallelRepeat_value_le_of_forall_exists_subset_bound n (by
    intro σ
    rcases G.exists_subset_with_small_win_prob_of_raoProjectionLemma18
        n k σ hval hβ hc0 hsize hk with
      ⟨S, _hcard, hprob⟩
    exact ⟨S, hprob⟩)

/-- Lemma 18 of Rao in the paper's form: for `k ≤ ⌈t⌉ ≤ n`, with `t = raoProjectionTime β n ε`
and `log₂(1/(5β²)) / (2β²) ≤ n - ⌈t⌉`, `val(G^n) ≤ max(2^{-β²(n-⌈t⌉)}, (1 - ε + 100β)^k)`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_max_of_raoProjectionTime
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n k : ℕ) {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hk : k ≤ Nat.ceil (raoProjectionTime β (n : ℝ) ε))
    (hceiln : Nat.ceil (raoProjectionTime β (n : ℝ) ε) ≤ n)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((n - Nat.ceil (raoProjectionTime β (n : ℝ) ε) : ℕ) : ℝ)) :
    (G.parallelRepeat n).value ≤
      max
        (pow2 (-(β ^ 2) *
          ((n - Nat.ceil (raoProjectionTime β (n : ℝ) ε) : ℕ) : ℝ)))
        ((1 - ε + 100 * β) ^ k) := by
  classical
  let K : ℕ := Nat.ceil (raoProjectionTime β (n : ℝ) ε)
  have hk_n : k ≤ n := le_trans hk hceiln
  have hsize_k :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ) := by
    exact le_trans hsize (by exact_mod_cast Nat.sub_le_sub_left hk n)
  have hbound :=
    G.parallelRepeat_value_le_max_of_raoProjectionLemma18 n k hval hβ hc0 hsize_k hk_n
  have hthreshold :
      pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)) ≤
        pow2 (-(β ^ 2) * ((n - K : ℕ) : ℝ)) := by
    exact pow2_neg_beta_sq_sub_le_of_le (β := β) (n := n) (k := k) (K := K) hk
  exact le_trans hbound (by
    dsimp [K] at hthreshold
    exact max_le_max hthreshold le_rfl)

end

end

end Games.Rao
