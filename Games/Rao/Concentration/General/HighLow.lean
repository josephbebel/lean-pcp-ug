import Games.Rao.Concentration.General.Counting
import Games.Rao.Concentration.General.Prefix

/-!
# The induction of Rao's Lemma 31 for general games

Rao's Lemma 31 bounds the probability of winning a uniformly random `t`-subset of coordinates by
`2 a^t`. This file proves that induction for arbitrary finite games, assuming the
next-coordinate estimate as a hypothesis: whenever a set `S` of fewer than `t` coordinates is won
with probability above the threshold `θ`, the average over `j ∉ S` of the conditional
probability of winning `j` given `S` (`rawNextWinAvg`) is at most `a`. Rao's Lemma 15 (the main
lemma for general games) supplies this estimate.

The proof splits the `k`-subsets into those won with probability above `θ` (high) and the rest
(low). The averaged mass of the high subsets (`rawUniformKSubsetHighWinProb`) contracts by a
factor `a` from `k` to `k + 1`, by a double-counting identity between `k`-subsets with a fresh
coordinate and `(k+1)`-subsets with a marked coordinate; the low subsets contribute at most `θ`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- The bijection between pairs `(S, j)` with `|S| = k` and `j ∉ S`, and pairs `(T, j)` with
`|T| = k + 1` and `j ∈ T`, given by `T = insert j S`. -/
def generalPowersetCardFreshEquivSuccMarked {n k : ℕ} :
    (Σ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
      {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1}) ≃
    (Σ T : {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1)},
      {j : Fin n // j ∈ T.1}) where
  toFun p := by
    refine ⟨⟨insert p.2.1 p.1.1, ?_⟩, ⟨p.2.1, ?_⟩⟩
    · have hS := Finset.mem_powersetCard.mp p.1.2
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        simp
      · have hnot : p.2.1 ∉ p.1.1 := (Finset.mem_sdiff.mp p.2.2).2
        rw [Finset.card_insert_of_notMem hnot, hS.2]
    · simp
  invFun q := by
    refine ⟨⟨q.1.1.erase q.2.1, ?_⟩, ⟨q.2.1, ?_⟩⟩
    · have hT := Finset.mem_powersetCard.mp q.1.2
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        simp
      · rw [Finset.card_erase_of_mem q.2.2, hT.2]
        omega
    · simp
  left_inv p := by
    ext <;> simp [(Finset.mem_sdiff.mp p.2.2).2]
  right_inv q := by
    ext <;> simp [Finset.insert_erase q.2.2]

/-- Double counting: `∑_{|S| = k} ∑_{j ∉ S} f (insert j S) = (k + 1) ∑_{|T| = k+1} f T`. -/
theorem general_sum_powersetCard_fresh_insert_eq_succ_mul {n k : ℕ}
    (f : Finset (Fin n) → ℝ) :
    (∑ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
      ∑ j : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1},
        f (insert j.1 S.1)) =
      ((k + 1 : ℕ) : ℝ) *
        ∑ T : {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1)},
          f T.1 := by
  classical
  let L := (Σ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
      {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1})
  let R := (Σ T : {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1)},
      {j : Fin n // j ∈ T.1})
  have hleft :
      (∑ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
        ∑ j : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1},
          f (insert j.1 S.1)) =
        ∑ p : L, f (insert p.2.1 p.1.1) := by
    dsimp [L]
    simpa using (Fintype.sum_sigma (fun p :
      (Σ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
        {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1}) =>
          f (insert p.2.1 p.1.1))).symm
  have hsum_equiv :
      (∑ p : L, f (insert p.2.1 p.1.1)) =
        ∑ q : R, f q.1.1 := by
    refine Fintype.sum_equiv (generalPowersetCardFreshEquivSuccMarked (n := n) (k := k)) _ _ ?_
    intro p
    rfl
  have hright :
      (∑ q : R, f q.1.1) =
      ((k + 1 : ℕ) : ℝ) *
        ∑ T : {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1)},
          f T.1 := by
    dsimp [R]
    rw [Fintype.sum_sigma]
    calc
      (∑ x : {T : Finset (Fin n) // T ∈ Finset.powersetCard (k + 1) Finset.univ},
        ∑ _y : {j : Fin n // j ∈ x.1}, f x.1)
          = ∑ x : {T : Finset (Fin n) // T ∈ Finset.powersetCard (k + 1) Finset.univ},
              ((k + 1 : ℕ) : ℝ) * f x.1 := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            have hxcard : Fintype.card {j : Fin n // j ∈ x.1} = k + 1 := by
              have hxmem := Finset.mem_powersetCard.mp x.2
              simp [hxmem.2]
            rw [Finset.sum_const, Finset.card_univ, hxcard, nsmul_eq_mul]
      _ = ((k + 1 : ℕ) : ℝ) *
          ∑ T : {T : Finset (Fin n) // T ∈ Finset.powersetCard (k + 1) Finset.univ},
            f T.1 := by
            rw [Finset.mul_sum]
  rw [hleft, hsum_equiv, hright]

/-- The double-counting identity with the inner sum replaced by the average over `j ∉ S`, for
`k < n`. -/
theorem general_sum_powersetCard_avgOutside_insert_eq_succ_mul_div {n k : ℕ}
    (hk : k < n) (f : Finset (Fin n) → ℝ) :
    (∑ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
      avgOutside S.1 (fun j => f (insert j S.1))) =
      (((k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
        ∑ T : {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1)},
          f T.1 := by
  classical
  have havg :
      ∀ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
        avgOutside S.1 (fun j => f (insert j S.1)) =
          (∑ j : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1},
              f (insert j.1 S.1)) /
            ((n - k : ℕ) : ℝ) := by
    intro S
    have hS := Finset.mem_powersetCard.mp S.2
    have hcardOutside : ((Finset.univ : Finset (Fin n)) \ S.1).card = n - k := by
      simp [Finset.card_sdiff, hS.2]
    have houtside_nonempty : ((Finset.univ : Finset (Fin n)) \ S.1).Nonempty := by
      rw [← Finset.card_pos, hcardOutside]
      exact Nat.sub_pos_of_lt hk
    rw [avgOutside_eq_subtype_sum_div_of_nonempty S.1 houtside_nonempty]
    have hcardSubtypeNat :
        Fintype.card {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1} =
          n - k := by
      calc
        Fintype.card {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1}
            = n - S.1.card := by
              simp
        _ = n - k := by
              rw [hS.2]
    have hcardSubtype :
        (Fintype.card {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1} : ℝ) =
          ((n - k : ℕ) : ℝ) := by
      exact_mod_cast hcardSubtypeNat
    rw [hcardSubtype]
  calc
    (∑ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
      avgOutside S.1 (fun j => f (insert j S.1)))
        = ∑ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
            (∑ j : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1},
                f (insert j.1 S.1)) /
              ((n - k : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro S _hS
          rw [havg S]
    _ = (∑ S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k},
            ∑ j : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n)) \ S.1},
              f (insert j.1 S.1)) /
          ((n - k : ℕ) : ℝ) := by
          rw [Finset.sum_div]
    _ = (((k + 1 : ℕ) : ℝ) *
          ∑ T : {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1)},
            f T.1) /
          ((n - k : ℕ) : ℝ) := by
          rw [general_sum_powersetCard_fresh_insert_eq_succ_mul]
    _ = (((k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
        ∑ T : {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1)},
          f T.1 := by
          ring

/-- The normalization `((k + 1) / (n - k)) z / (n choose k) = z / (n choose (k + 1))` that turns
the double-counting factor into the average over `(k + 1)`-subsets. -/
theorem general_choose_succ_average_factor {n k : ℕ} (hk : k < n) (z : ℝ) :
    ((((k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) * z) /
        (Nat.choose n k : ℝ) =
      z / (Nat.choose n (k + 1) : ℝ) := by
  have hchoosek_pos : 0 < (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hk)
  have hchoosesucc_pos : 0 < (Nat.choose n (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hnk_pos : 0 < ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk
  have hchoose :
      (Nat.choose n (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ)) =
        (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  field_simp [ne_of_gt hchoosek_pos, ne_of_gt hchoosesucc_pos, ne_of_gt hnk_pos]
  ring_nf at hchoose ⊢
  rw [hchoose]

/-- For `k < n` and any `f` on coordinate sets, averaging `f (insert j S)` over `j ∉ S` and then
over `k`-subsets `S` gives the average of `f` over `(k + 1)`-subsets. -/
theorem general_avg_powersetCard_avgOutside_insert_eq_avg_powersetCard_succ {n k : ℕ}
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
            exact general_sum_powersetCard_avgOutside_insert_eq_succ_mul_div hk f
  have hsumSucc :
      (∑ T ∈ Tsucc, f T) =
        ∑ T : {T : Finset (Fin n) // T ∈ Tsucc}, f T.1 := by
    exact Finset.sum_subtype Tsucc (by intro T; rfl) f
  rw [avgOnFinset_eq_div_of_nonempty hTk_nonempty]
  rw [avgOnFinset_eq_div_of_nonempty hTsucc_nonempty]
  rw [hsumAvg, hsumSucc, hTk_card, hTsucc_card]
  exact general_choose_succ_average_factor hk
    (∑ T : {T : Finset (Fin n) // T ∈ Tsucc}, f T.1)

section
open Games.Game

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The high part of the random `k`-subset win probability: the average over `k`-subsets `S` of
`P[win all of S]` if this probability exceeds `θ`, and `0` otherwise. -/
def _root_.Games.Game.rawUniformKSubsetHighWinProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) (θ : ℝ) : ℝ :=
  avgOnFinset ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => if θ < G.rawWinsOnProb n σ S then G.rawWinsOnProb n σ S else 0)

/-- For `θ ≥ 0`, the win probability of a random `k`-subset is at most
`θ + rawUniformKSubsetHighWinProb n σ k θ`. -/
theorem _root_.Games.Game.rawUniformKSubsetWinProb_le_threshold_add_high
    (G : Game X Y A B) (n : ℕ)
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

/-- The contraction step: if `k < n` and every `k`-subset won with probability above `θ` has
`rawNextWinAvg ≤ a`, then the high mass at `k + 1` is at most `a` times the high mass at `k`. -/
theorem _root_.Games.Game.rawUniformKSubsetHighWinProb_succ_le_mul
    (G : Game X Y A B) (n : ℕ)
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
  rw [← general_avg_powersetCard_avgOutside_insert_eq_avg_powersetCard_succ hk high]
  exact le_trans havg (by rw [hmulAvg])

/-- `rawUniformKSubsetHighWinProb n σ k θ ≤ 1`. -/
theorem _root_.Games.Game.rawUniformKSubsetHighWinProb_le_one
    (G : Game X Y A B) (n : ℕ)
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

/-- Iterating the contraction step: if `t ≤ n`, `a ≥ 0`, and every set of fewer than `t`
coordinates won with probability above `θ` has `rawNextWinAvg ≤ a`, then the high mass at `t` is
at most `a^t`. -/
theorem _root_.Games.Game.rawUniformKSubsetHighWinProb_le_pow_of_step
    (G : Game X Y A B) (n : ℕ)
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

/-- Under the hypotheses of `rawUniformKSubsetHighWinProb_le_pow_of_step` and `θ ≥ 0`, the win
probability of a random `t`-subset is at most `θ + a^t`. -/
theorem _root_.Games.Game.rawUniformKSubsetWinProb_le_threshold_add_pow_of_high_step
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {t : ℕ} (htn : t ≤ n) {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    (hstep :
      ∀ k < t, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        θ < G.rawWinsOnProb n σ S → G.rawNextWinAvg n σ S ≤ a) :
    G.rawUniformKSubsetWinProb n σ t ≤ θ + a ^ t := by
  have hsplit := G.rawUniformKSubsetWinProb_le_threshold_add_high n σ t hθ
  have hhigh := G.rawUniformKSubsetHighWinProb_le_pow_of_step n σ htn ha hstep
  exact le_trans hsplit (add_le_add_right hhigh θ)

/-- The induction of Rao's Lemma 31 with threshold `θ = a^t`: if `t ≤ n`, `a ≥ 0`, and every set
`S` of fewer than `t` coordinates with `P[win all of S] > a^t` has `rawNextWinAvg ≤ a`, then the
win probability of a random `t`-subset is at most `2 a^t`. -/
theorem _root_.Games.Game.rawUniformKSubsetWinProb_le_two_mul_pow_of_high_step
    (G : Game X Y A B) (n : ℕ)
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
