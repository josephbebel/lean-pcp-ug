import Games.Rao.Concentration.HighLow

/-!
# Lemma 31 of Rao from a high-prefix estimate

This file proves the induction of Lemma 31 of Anup Rao, *Parallel Repetition in Projection Games
and a Concentration Bound*, for edge-sampled projection games, with the next-coordinate estimate
as a hypothesis: if every set `S` of fewer than `t` coordinates on which the strategy wins with
probability above `a^t` has average next-coordinate win probability at most `a`, then a uniformly
random `t`-subset is won with probability at most `2 a^t`. Rao's Lemma 15 provides that estimate.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- `rawUniformKSubsetHighWinProb n σ k θ ≤ 1`. -/
theorem _root_.Games.EdgeProjectionGame.rawUniformKSubsetHighWinProb_le_one
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) (θ : ℝ) :
    G.rawUniformKSubsetHighWinProb n σ k θ ≤ 1 := by
  unfold rawUniformKSubsetHighWinProb
  exact avgOnFinset_le_of_forall_le
    ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => if θ < G.rawWinsOnProb n σ S then G.rawWinsOnProb n σ S else 0)
    (by norm_num : (0 : ℝ) ≤ 1)
    (by
      intro S _hS
      by_cases hhigh : θ < G.rawWinsOnProb n σ S
      · simp [hhigh, G.rawWinsOnProb_le_one n σ S]
      · simp [hhigh])

/-- If `0 ≤ a`, `t ≤ n`, and every high set (win probability above `θ`) of size `k < t` has average
next-coordinate win probability at most `a`, then `rawUniformKSubsetHighWinProb n σ t θ ≤ a^t`. -/
theorem _root_.Games.EdgeProjectionGame.rawUniformKSubsetHighWinProb_le_pow_of_step
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {t : ℕ} (htn : t ≤ n) {θ a : ℝ} (ha : 0 ≤ a)
    (hstep :
      ∀ k < t, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        θ < G.rawWinsOnProb n σ S → G.rawNextWinAvg n σ S ≤ a) :
    G.rawUniformKSubsetHighWinProb n σ t θ ≤ a ^ t := by
  induction t with
  | zero =>
      simpa using G.rawUniformKSubsetHighWinProb_le_one n σ 0 θ
  | succ t ih =>
      have ht_lt_n : t < n := Nat.lt_of_succ_le htn
      have ht_le_n : t ≤ n := Nat.le_of_lt ht_lt_n
      have hcontract :
          G.rawUniformKSubsetHighWinProb n σ (t + 1) θ ≤
            a * G.rawUniformKSubsetHighWinProb n σ t θ :=
        G.rawUniformKSubsetHighWinProb_succ_le_mul n σ ht_lt_n
          (hstep t (Nat.lt_succ_self t))
      have hih :
          G.rawUniformKSubsetHighWinProb n σ t θ ≤ a ^ t :=
        ih ht_le_n (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self t)))
      calc
        G.rawUniformKSubsetHighWinProb n σ (t + 1) θ
            ≤ a * G.rawUniformKSubsetHighWinProb n σ t θ := hcontract
        _ ≤ a * a ^ t := by
              exact mul_le_mul_of_nonneg_left hih ha
        _ = a ^ (t + 1) := by
              rw [pow_succ]
              ring

/-- Under the hypotheses of `rawUniformKSubsetHighWinProb_le_pow_of_step` and `0 ≤ θ`, a uniformly
random `t`-subset is won with probability at most `θ + a^t`. -/
theorem _root_.Games.EdgeProjectionGame.rawUniformKSubsetWinProb_le_threshold_add_pow_of_high_step
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {t : ℕ} (htn : t ≤ n) {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hstep :
      ∀ k < t, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        θ < G.rawWinsOnProb n σ S → G.rawNextWinAvg n σ S ≤ a) :
    G.rawUniformKSubsetWinProb n σ t ≤ θ + a ^ t := by
  have hsplit := G.rawUniformKSubsetWinProb_le_threshold_add_high n σ t hθ
  have hhigh := G.rawUniformKSubsetHighWinProb_le_pow_of_step n σ htn ha hstep
  exact le_trans hsplit (add_le_add_right hhigh θ)

/-- Lemma 31 of Rao with threshold `θ = a^t`: if `0 ≤ a`, `t ≤ n`, and every set of size `k < t` won
with probability above `a^t` has average next-coordinate win probability at most `a`, then a
uniformly random `t`-subset is won with probability at most `2 a^t`. -/
theorem _root_.Games.EdgeProjectionGame.rawUniformKSubsetWinProb_le_two_mul_pow_of_high_step
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {t : ℕ} (htn : t ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (hstep :
      ∀ k < t, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        a ^ t < G.rawWinsOnProb n σ S → G.rawNextWinAvg n σ S ≤ a) :
    G.rawUniformKSubsetWinProb n σ t ≤ 2 * a ^ t := by
  have hthreshold : 0 ≤ a ^ t := pow_nonneg ha t
  have hbound :=
    G.rawUniformKSubsetWinProb_le_threshold_add_pow_of_high_step n σ htn hthreshold ha hstep
  calc
    G.rawUniformKSubsetWinProb n σ t ≤ a ^ t + a ^ t := hbound
    _ = 2 * a ^ t := by ring

end

end

end Games.Rao
