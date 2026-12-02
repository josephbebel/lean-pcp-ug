import Games.Rao.Edge.MainLemmaSharp
import Games.Rao.Edge.Lemma18

/-!
# Lemma 18 of Rao with slack `75β + 2η`, for edge-sampled games

`Games.Rao.Edge.Lemma18` proves Lemma 18 of Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, with the bound `1 - ε + 100β`. This file proves it with
`1 - ε + (75β + 2η)` for any `η > 0`, using the main lemma with the sharper error `75β + 2η`
(`exists_coordinate_le_of_mainLemma_arMinus_eta`), where `η` is the error of the finite
correlated-sampling protocol. Writing `ζ = 2η` gives the paper's `75β` plus an arbitrary positive
slack `ζ`. The stopping times `raoProjectionTimeSharp` and `raoProjectionTimePaperSlack` are the
corresponding solutions of Rao's Equation (2).
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- The stopping time `t = β² n / (β² - log₂(1 - ε + 75β + 2η))`, the solution of Rao's
Equation (2) `2^{-β²(n-t)} = (1 - ε + 75β + 2η)^t` with slack `75β + 2η`. -/
def raoProjectionTimeSharp (β η n ε : ℝ) : ℝ :=
  β ^ 2 * n / (β ^ 2 - log2 (1 - ε + (75 * β + 2 * η)))

/-- The stopping time `t = β² n / (β² - log₂(1 - ε + 75β + ζ))`, with an arbitrary additive slack
`ζ` above `75β`. -/
def raoProjectionTimePaperSlack (β ζ n ε : ℝ) : ℝ :=
  β ^ 2 * n / (β ^ 2 - log2 (1 - ε + (75 * β + ζ)))

/-- `β² n = t (β² - log₂(1 - ε + 75β + 2η))` for `t = raoProjectionTimeSharp β η n ε`, when the
denominator is nonzero. -/
theorem raoProjectionTimeSharp_linear_identity {β η n ε : ℝ}
    (hden : β ^ 2 - log2 (1 - ε + (75 * β + 2 * η)) ≠ 0) :
    β ^ 2 * n =
      raoProjectionTimeSharp β η n ε *
        (β ^ 2 - log2 (1 - ε + (75 * β + 2 * η))) := by
  unfold raoProjectionTimeSharp
  have hden' : β ^ 2 - log2 (1 - ε + (β * 75 + 2 * η)) ≠ 0 := by
    convert hden using 2
    ring_nf
  field_simp [hden']

/-- Equation (2) of Rao for `t = raoProjectionTimeSharp β η n ε`:
`2^{-β²(n-t)} = (1 - ε + 75β + 2η)^t`, when the base is positive and the denominator nonzero. -/
theorem raoProjectionTimeSharp_pow_identity {β η n ε : ℝ}
    (ha : 0 < 1 - ε + (75 * β + 2 * η))
    (hden : β ^ 2 - log2 (1 - ε + (75 * β + 2 * η)) ≠ 0) :
    pow2 (-(β ^ 2) * (n - raoProjectionTimeSharp β η n ε)) =
      (1 - ε + (75 * β + 2 * η)) ^ raoProjectionTimeSharp β η n ε := by
  let a : ℝ := 1 - ε + (75 * β + 2 * η)
  let t : ℝ := raoProjectionTimeSharp β η n ε
  have hlin : β ^ 2 * n = t * (β ^ 2 - log2 a) := by
    dsimp [t, a]
    exact raoProjectionTimeSharp_linear_identity hden
  have hexp : -(β ^ 2) * (n - t) = log2 a * t := by
    nlinarith
  rw [show raoProjectionTimeSharp β η n ε = t by rfl]
  rw [hexp]
  exact pow2_log2_mul (by simpa [a] using ha)

/-- The `ζ`-slack stopping time is the `η = ζ / 2` instance of
`raoProjectionTimeSharp`. -/
theorem raoProjectionTimeSharp_slack_eq (β ζ n ε : ℝ) :
    raoProjectionTimeSharp β (ζ / 2) n ε =
      raoProjectionTimePaperSlack β ζ n ε := by
  unfold raoProjectionTimeSharp raoProjectionTimePaperSlack
  ring_nf

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Lemma 18 for one repeated strategy, with slack `75β + 2η`: if `G.value ≤ 1 - ε`, `β, η > 0`,
`1 - ε + 75β + 2η ≥ 0`, `k ≤ n` and `n - k ≥ log₂(1/(5β²))/(2β²)`, then `σ` wins some set of
exactly `k` coordinates with probability at most
`max(2^{-β²(n-k)}, (1 - ε + 75β + 2η)^k)`. -/
theorem _root_.Games.EdgeProjectionGame.exists_subset_with_small_win_prob_of_raoProjectionLemma18_arMinus_eta
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n k : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β η : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hη : 0 < η)
    (hc0 : 0 ≤ 1 - ε + (75 * β + 2 * η))
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ))
    (hk : k ≤ n) :
    ∃ S : Finset (Fin n),
      S.card = k ∧
        G.rawWinsOnProb n σ S ≤
          max (pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)))
            ((1 - ε + (75 * β + 2 * η)) ^ k) := by
  classical
  let τ : ℝ := pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ))
  have hτ0 : 0 ≤ τ := by
    simp [τ, pow2_nonneg]
  have hselect :
      G.CoordinateSelectionHypothesisUpTo n σ τ (1 - ε + (75 * β + 2 * η)) k := by
    intro S hcardk hcardn hS hτprob
    exact
      G.exists_coordinate_le_of_mainLemma_arMinus_eta
        n σ S hval hβ hη hS (outside_nonempty_of_card_lt hcardn)
        (le_trans hsize
          (sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S) hcardk))
        (le_trans
          (pow2_neg_beta_sq_outside_le_raoProjectionThreshold (β := β) S hcardk)
          hτprob)
  have hsubset :=
    G.exists_subset_with_small_win_prob_of_selection_upTo n σ k hτ0 hc0 hselect
      k le_rfl hk
  simpa [τ] using hsubset

/-- Lemma 18 with slack `75β + 2η`: under the hypotheses of
`exists_subset_with_small_win_prob_of_raoProjectionLemma18_arMinus_eta`,
`val(G^n) ≤ max(2^{-β²(n-k)}, (1 - ε + 75β + 2η)^k)`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus_eta
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n k : ℕ) {ε β η : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hη : 0 < η)
    (hc0 : 0 ≤ 1 - ε + (75 * β + 2 * η))
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ))
    (hk : k ≤ n) :
    (G.parallelRepeat n).value ≤
      max (pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)))
        ((1 - ε + (75 * β + 2 * η)) ^ k) := by
  classical
  exact G.parallelRepeat_value_le_of_forall_exists_subset_bound n (by
    intro σ
    rcases G.exists_subset_with_small_win_prob_of_raoProjectionLemma18_arMinus_eta
        n k σ hval hβ hη hc0 hsize hk with
      ⟨S, _hcard, hprob⟩
    exact ⟨S, hprob⟩)

/-- Lemma 18 with slack `75β + ζ`: if `G.value ≤ 1 - ε`, `β, ζ > 0`, `1 - ε + 75β + ζ ≥ 0`,
`k ≤ n` and `n - k ≥ log₂(1/(5β²))/(2β²)`, then
`val(G^n) ≤ max(2^{-β²(n-k)}, (1 - ε + 75β + ζ)^k)`. This is the case `η = ζ / 2` of
`parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus_eta`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus_slack
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n k : ℕ) {ε β ζ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hζ : 0 < ζ)
    (hc0 : 0 ≤ 1 - ε + (75 * β + ζ))
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ))
    (hk : k ≤ n) :
    (G.parallelRepeat n).value ≤
      max (pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)))
        ((1 - ε + (75 * β + ζ)) ^ k) := by
  have hbase : 1 - ε + (75 * β + 2 * (ζ / 2)) = 1 - ε + (75 * β + ζ) := by
    ring
  have hη : 0 < ζ / 2 := by positivity
  have hsharp :=
    G.parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus_eta
      (n := n) (k := k) (ε := ε) (β := β) (η := ζ / 2)
      hval hβ hη (by simpa [hbase] using hc0) hsize hk
  simpa [hbase] using hsharp

/-- Lemma 18 with slack `75β + 2η` at the stopping time: if `G.value ≤ 1 - ε`, `β, η > 0`,
`1 - ε + 75β + 2η ≥ 0`, `K = ⌈raoProjectionTimeSharp β η n ε⌉ ≤ n`,
`n - K ≥ log₂(1/(5β²))/(2β²)` and `k ≤ K`, then
`val(G^n) ≤ max(2^{-β²(n-K)}, (1 - ε + 75β + 2η)^k)`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_max_of_raoProjectionTime_arMinus_eta
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n k : ℕ) {ε β η : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hη : 0 < η)
    (hc0 : 0 ≤ 1 - ε + (75 * β + 2 * η))
    (hk : k ≤ Nat.ceil (raoProjectionTimeSharp β η (n : ℝ) ε))
    (hceiln : Nat.ceil (raoProjectionTimeSharp β η (n : ℝ) ε) ≤ n)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((n - Nat.ceil (raoProjectionTimeSharp β η (n : ℝ) ε) : ℕ) : ℝ)) :
    (G.parallelRepeat n).value ≤
      max
        (pow2 (-(β ^ 2) *
          ((n - Nat.ceil (raoProjectionTimeSharp β η (n : ℝ) ε) : ℕ) : ℝ)))
        ((1 - ε + (75 * β + 2 * η)) ^ k) := by
  classical
  let K : ℕ := Nat.ceil (raoProjectionTimeSharp β η (n : ℝ) ε)
  have hk_n : k ≤ n := le_trans hk hceiln
  have hsize_k :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ) := by
    exact le_trans hsize (by exact_mod_cast Nat.sub_le_sub_left hk n)
  have hbound :=
    G.parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus_eta n k
      hval hβ hη hc0 hsize_k hk_n
  have hthreshold :
      pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)) ≤
        pow2 (-(β ^ 2) * ((n - K : ℕ) : ℝ)) := by
    exact ProjectionGame.pow2_neg_beta_sq_sub_le_of_le
      (β := β) (n := n) (k := k) (K := K) hk
  exact le_trans hbound (by
    dsimp [K] at hthreshold
    exact max_le_max hthreshold le_rfl)

/-- Lemma 18 with slack `75β + ζ` at the stopping time: if `G.value ≤ 1 - ε`, `β, ζ > 0`,
`1 - ε + 75β + ζ ≥ 0`, `K = ⌈raoProjectionTimePaperSlack β ζ n ε⌉ ≤ n`,
`n - K ≥ log₂(1/(5β²))/(2β²)` and `k ≤ K`, then
`val(G^n) ≤ max(2^{-β²(n-K)}, (1 - ε + 75β + ζ)^k)`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_max_of_raoProjectionTime_arMinus_slack
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n k : ℕ) {ε β ζ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hζ : 0 < ζ)
    (hc0 : 0 ≤ 1 - ε + (75 * β + ζ))
    (hk : k ≤ Nat.ceil (raoProjectionTimePaperSlack β ζ (n : ℝ) ε))
    (hceiln : Nat.ceil (raoProjectionTimePaperSlack β ζ (n : ℝ) ε) ≤ n)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((n - Nat.ceil (raoProjectionTimePaperSlack β ζ (n : ℝ) ε) : ℕ) : ℝ)) :
    (G.parallelRepeat n).value ≤
      max
        (pow2 (-(β ^ 2) *
          ((n - Nat.ceil (raoProjectionTimePaperSlack β ζ (n : ℝ) ε) : ℕ) : ℝ)))
        ((1 - ε + (75 * β + ζ)) ^ k) := by
  have hbase : 1 - ε + (75 * β + 2 * (ζ / 2)) = 1 - ε + (75 * β + ζ) := by
    ring
  have htime :
      raoProjectionTimeSharp β (ζ / 2) (n : ℝ) ε =
        raoProjectionTimePaperSlack β ζ (n : ℝ) ε :=
    raoProjectionTimeSharp_slack_eq β ζ (n : ℝ) ε
  have hη : 0 < ζ / 2 := by positivity
  have hsharp :=
    G.parallelRepeat_value_le_max_of_raoProjectionTime_arMinus_eta
      (n := n) (k := k) (ε := ε) (β := β) (η := ζ / 2)
      hval hβ hη (by simpa [hbase] using hc0)
      (by simpa [htime] using hk)
      (by simpa [htime] using hceiln)
      (by simpa [htime] using hsize)
  simpa [hbase, htime] using hsharp

end

end

end Games.Rao
