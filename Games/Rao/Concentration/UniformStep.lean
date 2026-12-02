import Mathlib.Data.Finset.Powerset
import Games.Rao.Concentration.Blame
import Games.Rao.Concentration.Prefix

/-!
# Uniform-prefix step in Rao's concentration proof

Lemma 31 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, picks a
uniformly random `k`-set `S` and then a fresh coordinate outside `S`. This file proves the
double-counting identity behind that step: pairs (a `k`-set, a coordinate outside it) correspond to
pairs (a `(k + 1)`-set, a marked element of it), so averaging over a `k`-set and a fresh coordinate
is the same as averaging over a uniformly random `(k + 1)`-set. For edge-sampled projection games
this gives `avg_rawWinsOnProb_mul_rawNextWinAvg_eq_rawUniformKSubsetWinProb_succ`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- The bijection `(S, j) ↦ (insert j S, j)` between pairs of a `k`-subset `S` of `Fin n` and a
coordinate `j ∉ S`, and pairs of a `(k + 1)`-subset `T` and a marked element `j ∈ T`; the inverse is
`(T, j) ↦ (T.erase j, j)`. -/
def powersetCardFreshEquivSuccMarked {n k : ℕ} :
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

/-- Double counting: the sum over `k`-sets `S` and `j ∉ S` of `f (insert j S)` is `k + 1` times the
sum of `f` over `(k + 1)`-sets. -/
theorem sum_powersetCard_fresh_insert_eq_succ_mul {n k : ℕ}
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
    refine Fintype.sum_equiv (powersetCardFreshEquivSuccMarked (n := n) (k := k)) _ _ ?_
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

/-- For `k < n`, the sum over `k`-sets `S` of the average over `j ∉ S` of `f (insert j S)` is
`(k + 1) / (n - k)` times the sum of `f` over `(k + 1)`-sets. -/
theorem sum_powersetCard_avgOutside_insert_eq_succ_mul_div {n k : ℕ}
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
          rw [sum_powersetCard_fresh_insert_eq_succ_mul]
    _ = (((k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
        ∑ T : {T : Finset (Fin n) // T ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1)},
          f T.1 := by
          ring

/-- For `k < n`, `((k + 1) / (n - k)) z / C(n, k) = z / C(n, k + 1)`. -/
theorem choose_succ_average_factor {n k : ℕ} (hk : k < n) (z : ℝ) :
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

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- For `k < n`, the average over uniformly random `k`-sets `S` of
`P[σ wins on S] · rawNextWinAvg S` equals the probability that `σ` wins every coordinate of a
uniformly random `(k + 1)`-set. -/
theorem _root_.Games.EdgeProjectionGame.avg_rawWinsOnProb_mul_rawNextWinAvg_eq_rawUniformKSubsetWinProb_succ
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k : ℕ} (hk : k < n) :
    avgOnFinset ((Finset.univ : Finset (Fin n)).powersetCard k)
      (fun S => G.rawWinsOnProb n σ S * G.rawNextWinAvg n σ S) =
      G.rawUniformKSubsetWinProb n σ (k + 1) := by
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
  have hsumProduct :
      (∑ S ∈ Tk, G.rawWinsOnProb n σ S * G.rawNextWinAvg n σ S) =
        (((k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
          ∑ T : {T : Finset (Fin n) // T ∈ Tsucc},
            G.rawWinsOnProb n σ T.1 := by
    calc
      (∑ S ∈ Tk, G.rawWinsOnProb n σ S * G.rawNextWinAvg n σ S)
          = ∑ S : {S : Finset (Fin n) // S ∈ Tk},
              G.rawWinsOnProb n σ S.1 * G.rawNextWinAvg n σ S.1 := by
            exact Finset.sum_subtype Tk (by intro S; rfl)
              (fun S => G.rawWinsOnProb n σ S * G.rawNextWinAvg n σ S)
      _ = ∑ S : {S : Finset (Fin n) // S ∈ Tk},
              avgOutside S.1 (fun j => G.rawWinsOnProb n σ (insert j S.1)) := by
            refine Finset.sum_congr rfl ?_
            intro S _hS
            rw [G.rawWinsOnProb_mul_rawNextWinAvg_eq_avgOutside_insert n σ S.1]
      _ = (((k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) *
          ∑ T : {T : Finset (Fin n) // T ∈ Tsucc},
            G.rawWinsOnProb n σ T.1 := by
            exact sum_powersetCard_avgOutside_insert_eq_succ_mul_div hk
              (fun S => G.rawWinsOnProb n σ S)
  have hsumSucc :
      (∑ T ∈ Tsucc, G.rawWinsOnProb n σ T) =
        ∑ T : {T : Finset (Fin n) // T ∈ Tsucc},
          G.rawWinsOnProb n σ T.1 := by
    exact Finset.sum_subtype Tsucc (by intro T; rfl) (fun T => G.rawWinsOnProb n σ T)
  rw [avgOnFinset_eq_div_of_nonempty hTk_nonempty]
  rw [rawUniformKSubsetWinProb, avgOnFinset_eq_div_of_nonempty hTsucc_nonempty]
  rw [hsumProduct, hsumSucc, hTk_card, hTsucc_card]
  exact choose_succ_average_factor hk
    (∑ T : {T : Finset (Fin n) // T ∈ Tsucc}, G.rawWinsOnProb n σ T.1)

end

end

end Games.Rao
