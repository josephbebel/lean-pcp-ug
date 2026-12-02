import Games.Rao.Concentration.UniformStep

/-!
# High/low prefix splitting in Rao's Lemma 31

This file proves the high/low split in the proof of Lemma 31 of Anup Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, for edge-sampled projection games. A set `S` of
coordinates is *high* for a threshold `θ` when the strategy wins every coordinate of `S` with
probability above `θ`. The probability of winning a uniformly random `k`-subset is at most `θ` plus
the high part (`rawUniformKSubsetHighWinProb`), and if every high `k`-set has average
next-coordinate win probability at most `a`, the high part at level `k + 1` is at most `a` times the
high part at level `k`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- For `k < n` and any `f` on coordinate sets, averaging `f (insert j S)` over a uniform `k`-set
`S` and a uniform `j ∉ S` is the same as averaging `f` over a uniform `(k + 1)`-set. -/
theorem avg_powersetCard_avgOutside_insert_eq_avg_powersetCard_succ {n k : ℕ}
    (hk : k < n) (f : Finset (Fin n) → ℝ) :
    avgOnFinset ((Finset.univ : Finset (Fin n)).powersetCard k)
      (fun S => avgOutside S (fun j => f (insert j S))) =
      avgOnFinset ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)) f := by
  classical
  let Tk : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let Tsucc : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
  have hTk_nonempty : Tk.Nonempty := by
    have hcard_pos : 0 < Tk.card := by
      simpa [Tk, Fintype.card_fin] using Nat.choose_pos (Nat.le_of_lt hk)
    exact Finset.card_pos.mp hcard_pos
  have hTsucc_nonempty : Tsucc.Nonempty := by
    have hcard_pos : 0 < Tsucc.card := by
      simpa [Tsucc, Fintype.card_fin] using Nat.choose_pos hk
    exact Finset.card_pos.mp hcard_pos
  have hTk_card : (Tk.card : ℝ) = (Nat.choose n k : ℝ) := by
    simp [Tk, Fintype.card_fin]
  have hTsucc_card : (Tsucc.card : ℝ) = (Nat.choose n (k + 1) : ℝ) := by
    simp [Tsucc, Fintype.card_fin]
  have hsumAvg :
      (∑ S ∈ Tk, avgOutside S (fun j => f (insert j S))) =
        (((k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
          ∑ T : {T : Finset (Fin n) // T ∈ Tsucc}, f T.1 := by
    calc
      (∑ S ∈ Tk, avgOutside S (fun j => f (insert j S)))
          = ∑ S : {S : Finset (Fin n) // S ∈ Tk},
              avgOutside S.1 (fun j => f (insert j S.1)) := by
            exact Finset.sum_subtype Tk (by intro S; rfl)
              (fun S => avgOutside S (fun j => f (insert j S)))
      _ = (((k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
          ∑ T : {T : Finset (Fin n) // T ∈ Tsucc}, f T.1 := by
            exact sum_powersetCard_avgOutside_insert_eq_succ_mul_div hk f
  have hsumSucc :
      (∑ T ∈ Tsucc, f T) =
        ∑ T : {T : Finset (Fin n) // T ∈ Tsucc}, f T.1 := by
    exact Finset.sum_subtype Tsucc (by intro T; rfl) f
  rw [avgOnFinset_eq_div_of_nonempty hTk_nonempty]
  rw [avgOnFinset_eq_div_of_nonempty hTsucc_nonempty]
  rw [hsumAvg, hsumSucc, hTk_card, hTsucc_card]
  exact choose_succ_average_factor hk (∑ T : {T : Finset (Fin n) // T ∈ Tsucc}, f T.1)

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The average over all `k`-sets `S` of `P[σ wins on S]` restricted to the high sets, those with
`P[σ wins on S] > θ` (low sets contribute `0`). -/
def _root_.Games.EdgeProjectionGame.rawUniformKSubsetHighWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) (θ : ℝ) : ℝ :=
  avgOnFinset ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => if θ < G.rawWinsOnProb n σ S then G.rawWinsOnProb n σ S else 0)

/-- For `0 ≤ θ`, the probability of winning every coordinate of a uniformly random `k`-subset is at
most `θ` plus `rawUniformKSubsetHighWinProb n σ k θ`. -/
theorem _root_.Games.EdgeProjectionGame.rawUniformKSubsetWinProb_le_threshold_add_high
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    G.rawUniformKSubsetWinProb n σ k ≤
      θ + G.rawUniformKSubsetHighWinProb n σ k θ := by
  unfold rawUniformKSubsetWinProb rawUniformKSubsetHighWinProb
  exact avgOnFinset_le_const_add_avgOnFinset_of_forall_le
    ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => G.rawWinsOnProb n σ S)
    (fun S => if θ < G.rawWinsOnProb n σ S then G.rawWinsOnProb n σ S else 0)
    hθ
    (by
      intro S _hS
      by_cases hhigh : θ < G.rawWinsOnProb n σ S
      · simp [hhigh, hθ]
      · have hle : G.rawWinsOnProb n σ S ≤ θ := le_of_not_gt hhigh
        calc
          G.rawWinsOnProb n σ S ≤ θ := hle
          _ = θ + (if θ < G.rawWinsOnProb n σ S then G.rawWinsOnProb n σ S else 0) := by
                simp [hhigh])

/-- One high-prefix contraction step: for `k < n`, if every high `k`-set has next-coordinate
average at most `a`, then `rawUniformKSubsetHighWinProb` at level `k + 1` is at most `a` times its
value at level `k`. -/
theorem _root_.Games.EdgeProjectionGame.rawUniformKSubsetHighWinProb_succ_le_mul
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k : ℕ} (hk : k < n) {θ a : ℝ}
    (hstep :
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        θ < G.rawWinsOnProb n σ S → G.rawNextWinAvg n σ S ≤ a) :
    G.rawUniformKSubsetHighWinProb n σ (k + 1) θ ≤
      a * G.rawUniformKSubsetHighWinProb n σ k θ := by
  classical
  let Tk : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let high : Finset (Fin n) → ℝ :=
    fun S => if θ < G.rawWinsOnProb n σ S then G.rawWinsOnProb n σ S else 0
  have hpoint :
      ∀ S ∈ Tk,
        avgOutside S (fun j => high (insert j S)) ≤ a * high S := by
    intro S hS
    by_cases hShigh : θ < G.rawWinsOnProb n σ S
    · have htoInsert :
          avgOutside S (fun j => high (insert j S)) ≤
            avgOutside S (fun j => G.rawWinsOnProb n σ (insert j S)) := by
        exact avgOutside_le_avgOutside_of_forall_le S _ _ (by
          intro j _hj
          unfold high
          by_cases hjhigh : θ < G.rawWinsOnProb n σ (insert j S)
          · simp [hjhigh]
          · simp [hjhigh, G.rawWinsOnProb_nonneg n σ (insert j S)])
      have hprefix :
          avgOutside S (fun j => G.rawWinsOnProb n σ (insert j S)) =
            G.rawWinsOnProb n σ S * G.rawNextWinAvg n σ S := by
        rw [← G.rawWinsOnProb_mul_rawNextWinAvg_eq_avgOutside_insert n σ S]
      have hnext : G.rawNextWinAvg n σ S ≤ a := hstep S hS hShigh
      have hmul :
          G.rawWinsOnProb n σ S * G.rawNextWinAvg n σ S ≤
            G.rawWinsOnProb n σ S * a := by
        exact mul_le_mul_of_nonneg_left hnext (G.rawWinsOnProb_nonneg n σ S)
      calc
        avgOutside S (fun j => high (insert j S))
            ≤ avgOutside S (fun j => G.rawWinsOnProb n σ (insert j S)) := htoInsert
        _ = G.rawWinsOnProb n σ S * G.rawNextWinAvg n σ S := hprefix
        _ ≤ G.rawWinsOnProb n σ S * a := hmul
        _ = a * high S := by
              simp [high, hShigh, mul_comm]
    · have hnotInsert :
          ∀ j, j ∉ S → ¬ θ < G.rawWinsOnProb n σ (insert j S) := by
        intro j _hj hjhigh
        have hle := G.rawWinsOnProb_insert_le n σ S j
        exact hShigh (lt_of_lt_of_le hjhigh hle)
      have hzero :
          avgOutside S (fun j => high (insert j S)) = 0 := by
        unfold avgOutside
        by_cases hcard : ((Finset.univ : Finset (Fin n)) \ S).card = 0
        · simp [avgOnFinset, hcard]
        · have hnonempty : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
            Finset.card_ne_zero.mp hcard
          rw [avgOnFinset_eq_div_of_nonempty hnonempty]
          have hsumzero :
              (∑ x ∈ (Finset.univ : Finset (Fin n)) \ S, high (insert x S)) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro x hx
            have hxnot : x ∉ S := by simpa using hx
            have hnot := hnotInsert x hxnot
            simp [high, hnot]
          simp [hsumzero]
      simp [high, hShigh, hzero]
  have havg :
      avgOnFinset Tk (fun S => avgOutside S (fun j => high (insert j S))) ≤
        avgOnFinset Tk (fun S => a * high S) := by
    simpa [zero_add] using avgOnFinset_le_const_add_avgOnFinset_of_forall_le Tk
      (fun S => avgOutside S (fun j => high (insert j S)))
      (fun S => a * high S)
      (by norm_num : (0 : ℝ) ≤ 0)
      (by
        intro S hS
        simpa using hpoint S hS)
  have hmulAvg :
      avgOnFinset Tk (fun S => a * high S) =
        a * G.rawUniformKSubsetHighWinProb n σ k θ := by
    rw [avgOnFinset_const_mul]
    rfl
  change avgOnFinset ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)) high ≤
    a * G.rawUniformKSubsetHighWinProb n σ k θ
  rw [← avg_powersetCard_avgOutside_insert_eq_avg_powersetCard_succ hk high]
  exact le_trans havg (by rw [hmulAvg])

end

end

end Games.Rao
