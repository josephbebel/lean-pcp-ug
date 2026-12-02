import Hardness.FourToOne.Inner.Strategy.WinProbability
import Hardness.FourToOne.Inner.Strategy.ThresholdGrowth
import Hardness.FourToOne.Inner.Strategy.ZoomTwo

set_option synthInstance.maxSize 4000

/-!
# Growth and agreement estimates for inner-game strategies

The threshold, witness, and zoom estimates used in the strategy soundness argument.
-/

namespace Hardness.FourToOne.Inner
open scoped BigOperators Classical
open FourToOne.Middle FourToOne.Outer Probability Games
noncomputable section

namespace Params67

/-- For `q₀ ≥ 40`, the loss `2·2^{-q₀}` from pruning a strategy's tables is at most `δ/2`. -/
theorem pruning_loss_le_delta_half {C : ℝ} (P : Condition39 C) (hq : 40 ≤ P.q₀) :
    2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ P.δ/2 := by
  have hqR : (40 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq
  have hh : 4*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ (2 : ℝ)^(-(P.q₀ : ℝ)/40) := by
    calc _ = (2 : ℝ)^(2-(P.q₀ : ℝ)) := by
           rw [Real.rpow_sub (by norm_num)]
           norm_num [Real.rpow_neg (by norm_num : (0 : ℝ)≤2),div_eq_mul_inv]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hd := hh.trans (two_rpow_neg_q₀_div_forty_le_delta P)
  linarith


/-- For `C ≥ 1028`, Condition 3.9's dimensions satisfy `q₂ + 8 + 2·513·q₂² < ℓ₂`, the
dimension hypothesis of Theorem 3.3 at constant `513`. -/
theorem middle_dimension_gap {C : ℝ} (P : Condition39 C)
    (hC : 1028 ≤ C) :
    (P.q₂ : ℝ) + 8 + 2 * 513 * (P.q₂ : ℝ)^2 < (P.ell₂ : ℝ) := by
  have hq := FourToOne.Middle.Condition39.twentyFour_le_q₂ P
  have hℓ : 1028 * (P.q₂ : ℝ)^2 ≤ (P.ell₂ : ℝ) :=
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans P.ell₂_ge
  nlinarith


/-- For `q₀ ≥ 2`, `2^{-q₂/4} < exp(-3C q₀² ℓ₁)·exp(-5ℓ₁²)/2`: the success probability
`exp(-3C q₀² ℓ₁)` of the Claim 6.58 strategy, times an excellent mass of `exp(-5ℓ₁²)/2`, exceeds
the middle-game bound `2^{-q₂/4}`. -/
theorem success_gt_middle {C : ℝ} (P : Condition39 C) (hq : 2 ≤ P.q₀) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/4) <
      Real.exp (-(3*C*(P.q₀ : ℝ)^2*P.ell₁)) *
        (Real.exp (-5*(P.ell₁ : ℝ)^2)/2) := by
  have hq2 : (2 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast hq
  have hqpow : (P.q₀ : ℝ)^4 ≤ (P.q₀ : ℝ)^C := by
    rw [← Real.rpow_natCast (P.q₀ : ℝ) 4]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num only [Nat.cast_ofNat]
    linarith [P.hC]
  have hbase : C*(P.q₀ : ℝ)^4 ≤ (P.ell₁ : ℝ) :=
    (mul_le_mul_of_nonneg_left hqpow P.C_pos.le).trans (C_mul_q₀_rpow_le_ell₁ P)
  have hq4 : 3*(P.q₀ : ℝ)^2 ≤ (P.q₀ : ℝ)^4 := by
    nlinarith [sq_nonneg ((P.q₀ : ℝ)^2-2)]
  have hbase2 : 3*C*(P.q₀ : ℝ)^2 ≤ (P.ell₁ : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hq4 P.C_pos.le]
  have hcost : 3*C*(P.q₀ : ℝ)^2*P.ell₁ ≤ (P.ell₁ : ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hbase2 (Nat.cast_nonneg P.ell₁)]
  have hℓ : (40 : ℝ) ≤ (P.ell₁ : ℝ) := by
    have := C_mul_q₀_le_ell₁ P
    nlinarith [P.hC]
  have hq₂ : 40*(P.ell₁ : ℝ)^2 ≤ (P.q₂ : ℝ) :=
    (mul_le_mul_of_nonneg_right P.hC (sq_nonneg _)).trans P.q₂_ge
  have hlog : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hupper : (13/2 : ℝ)*(P.ell₁ : ℝ)^2 ≤ (P.q₂ : ℝ)*Real.log 2/4 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg P.q₂)]
  have hlog1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hfactor :
      Real.exp (-(3*C*(P.q₀ : ℝ)^2*P.ell₁)) *
        (Real.exp (-5*(P.ell₁ : ℝ)^2)/2) =
      Real.exp (-(3*C*(P.q₀ : ℝ)^2*P.ell₁)-5*(P.ell₁ : ℝ)^2-Real.log 2) := by
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2),
      ← mul_div_assoc,← Real.exp_add]
    congr 2
    ring
  rw [hfactor,Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2),Real.exp_lt_exp]
  nlinarith only [hcost,hupper,hℓ,hlog1]

/-- For every `q₀ ≥ 1`, `2^{-q₂/16} < exp(-3C q₀² ℓ₁)·exp(-(8/5)ℓ₁²)/2`: the success probability
`exp(-3C q₀² ℓ₁)` of the Claim 6.58 strategy, times an excellent mass of `exp(-(8/5)ℓ₁²)/2`,
exceeds the middle-game bound `2^{-q₂/16}`. -/
theorem success_gt_middle_sixteenth {C : ℝ} (P : Condition39 C) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      Real.exp (-(3*C*(P.q₀ : ℝ)^2*P.ell₁)) *
        (Real.exp (-(8/5 : ℝ)*(P.ell₁ : ℝ)^2)/2) := by
  have hq1 : (1 : ℝ) ≤ (P.q₀ : ℝ) := by exact_mod_cast P.q₀_pos
  have hcost := private_cost_le_hundredth P
  have hℓ : (40 : ℝ) ≤ (P.ell₁ : ℝ) := by
    nlinarith only [C_mul_q₀_le_ell₁ P, P.hC, hq1]
  have hq₂ : 40*(P.ell₁ : ℝ)^2 ≤ (P.q₂ : ℝ) :=
    (mul_le_mul_of_nonneg_right P.hC (sq_nonneg _)).trans P.q₂_ge
  have hlog : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hupper : (33/20 : ℝ)*(P.ell₁ : ℝ)^2 ≤ (P.q₂ : ℝ)*Real.log 2/16 := by
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg P.q₂), hq₂,
      sq_nonneg (P.ell₁ : ℝ)]
  have hlog1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hfactor :
      Real.exp (-(3*C*(P.q₀ : ℝ)^2*P.ell₁)) *
        (Real.exp (-(8/5 : ℝ)*(P.ell₁ : ℝ)^2)/2) =
      Real.exp (-(3*C*(P.q₀ : ℝ)^2*P.ell₁)-(8/5 : ℝ)*(P.ell₁ : ℝ)^2-Real.log 2) := by
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ)<2),
      ← mul_div_assoc,← Real.exp_add]
    congr 2
    ring
  rw [hfactor,Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2),Real.exp_lt_exp]
  nlinarith only [hcost,hupper,hℓ,hlog1]



end Params67

/-- The main step of the proof of Lemma 6.31 (Section 6.5 of TR26-179), for `q₀ ≥ 2`: if a Game3
strategy wins with probability more than `δ`, then
`val(Game2c[H, k, ℓ₂, t, 2^{2ℓ₁-q₀}s, q₀, β]) > 2^{-q₂/16}`. The strategy's tables are pruned at a
cost of `2·2^{-q₀}`, the good questions then have mass at least `exp(-(8/5)ℓ₁²)`, and on the
excellent ones the strategy of Claim 6.58 wins Game2c with probability at least
`exp(-3C q₀² ℓ₁)`. -/
theorem game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hq : 2 ≤ P.q₀)
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  classical
  let μ := dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos
    (betaNN P) (betaNN_le_one P)
  obtain ⟨F,G,htr,hF,_,hret⟩ := exists_pruned_tables_retained_loss P σ
  change _ ≤ vrf3 μ F G+2*(2 : ℝ)^(-(P.q₀ : ℝ))*(1-vrf3 μ F G) at hret
  have hloss : (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ-2*(2 : ℝ)^(-(P.q₀ : ℝ)) ≤ vrf3 μ F G := by
    have hη : 0 ≤ (2 : ℝ)^(-(P.q₀ : ℝ)) := by positivity
    have hp := dinProb_nonneg μ (Vrf3Event F G)
    nlinarith only [hret, mul_nonneg hη hp]
  have hans : Real.exp (-(3/2 : ℝ)*(P.ell₁ : ℝ)^2) ≤ dinProb μ (fun z => ∃ c : Fin P.t,
      AnswerableBob P.ell₁ P.s P.q₀ c G (bobPacket3 z.2.2) z.2.1) := by
    by_cases hq40 : 40 ≤ P.q₀
    · have hvrf : P.δ/2 ≤ vrf3 μ F G := by
        have hp := Params67.pruning_loss_le_delta_half P hq40
        change _ ≤ vrf3 μ F G at hloss
        linarith
      exact prob_answerableBob_global_ge P P.q₀_le F G μ rfl htr hq40 hvrf
    · by_cases hq21 : 21 ≤ P.q₀
      · apply prob_answerableBob_global_ge_of_twentyOne_le_q₀ P F G μ rfl htr hq21 (by omega)
        change _ ≤ vrf3 μ F G at hloss
        linarith
      · by_cases hq8 : 8 ≤ P.q₀
        · apply prob_answerableBob_global_ge_of_eight_le_q₀ P F G μ rfl htr hq8 (by omega)
          change _ ≤ vrf3 μ F G at hloss
          linarith
        · by_cases hq5 : 5 ≤ P.q₀
          · apply prob_answerableBob_global_ge_of_five_le_q₀ P F G μ rfl htr hq5 (by omega)
            change _ ≤ vrf3 μ F G at hloss
            linarith
          · by_cases hq4 : 4 ≤ P.q₀
            · have hqeq : P.q₀ = 4 := by omega
              have hd := Params67.delta_ge_linear P
              rw [hqeq] at hd
              norm_num at hd
              have hs := hret
              norm_num [hqeq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hs
              have hpacket : (1/512 : ℝ)+(4/5 : ℝ) ≤ vrf3 μ F G := by
                linarith only [hd, hw, hs]
              have hell : 8 ≤ P.ell₁ := by
                have hqR : (4 : ℝ) ≤ P.q₀ := by exact_mod_cast hq4
                have hh : (8 : ℝ) ≤ P.ell₁ := by
                  nlinarith only [C_mul_q₀_le_ell₁ P, P.hC, hqR]
                exact_mod_cast hh
              have hg := prob_answerableBob_global_ge_of_spectral_cutoff (r := 1)
                (by norm_num [spectralDensityBound] : spectralDensityBound 1 ≤ (60 : ℝ))
                P P.q₀_le F G μ rfl htr (by omega) (by norm_num) (by omega)
                (by
                  refine (DecodingCutoff.fixed_one_density_89 hq4).trans ?_
                  exact div_le_div_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by norm_num))
                (4/5) (1/512) (by norm_num) (DecodingCutoff.fixed_one_nilOut_edge_budget hell) hpacket
              exact (Params67.exp_threeHalves_le_fixed_packet_mass P).trans hg
            · have hpacket : (1/512 : ℝ)+(9/10 : ℝ) ≤ vrf3 μ F G := by
                have hd := Params67.delta_ge_linear P
                have hs := hret
                have hqcases : P.q₀=2 ∨ P.q₀=3 := by omega
                rcases hqcases with hqeq | hqeq
                · norm_num [hqeq,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hd hs
                  linarith only [hd,hw,hs]
                · norm_num [hqeq,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hd hs
                  linarith only [hd,hw,hs]
              have hell : 16 ≤ P.ell₁ := by
                have hqR : (2 : ℝ) ≤ P.q₀ := by exact_mod_cast hq
                have h40q := mul_le_mul_of_nonneg_right P.hC (Nat.cast_nonneg P.q₀)
                have hh : (16 : ℝ) ≤ P.ell₁ := by
                  nlinarith only [C_mul_q₀_le_ell₁ P,h40q,hqR]
                exact_mod_cast hh
              have hg := prob_answerableBob_global_ge_of_weighted_one
                P P.q₀_le F G μ rfl htr hq (9/10) (1/512) (by norm_num)
                (DecodingCutoff.weighted_one_edge_budget hell) hpacket
              exact (Params67.exp_threeHalves_le_fixed_packet_mass P).trans hg
  let proposed : BobChoice V P.k P.t := fun _ _ => none
  have hgood := prob_isGood3_ge_of_two_le_q₀ P F G proposed μ rfl htr (by omega)
    (3/2) (by norm_num) (1/10) (by norm_num) hans
  simp only [show (3/2 : ℝ)+1/10 = 8/5 by norm_num] at hgood
  let Good := fun z : DinSample H P.k P.t => ∃ c : Fin P.t,
    IsGood3 P.ell₁ P.s P.q₀ c F G (completeBobChoice P.ell₁ P.s P.q₀ G proposed)
      (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
  change Real.exp (-(8/5 : ℝ)*(P.ell₁ : ℝ)^2) ≤ dinProb μ Good at hgood
  have herror := excellent_mass_error_le P
  have hscale : Real.exp (-8*(P.ell₁ : ℝ)^2) ≤ Real.exp (-(8/5 : ℝ)*(P.ell₁ : ℝ)^2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (P.ell₁ : ℝ)])
  have hmass : Real.exp (-(8/5 : ℝ)*(P.ell₁ : ℝ)^2)/2 ≤
      dinProb μ Good - excellentCriticalIndexError P -
        Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) := by
    linarith only [hgood,herror,hscale]
  have hvalue := game2c_value_ge_good_dInPlus P σ F G proposed (fun z hz => (hF z hz).2)
  have hlower :
      Real.exp (-(3*C*(P.q₀ : ℝ)^2*P.ell₁)) *
        (Real.exp (-(8/5 : ℝ)*(P.ell₁ : ℝ)^2)/2) ≤
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value :=
    (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le).trans hvalue
  exact (Params67.success_gt_middle_sixteenth P).trans_le hlower

/-- `game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀` under `q₀ ≥ 3`. -/
theorem game2c_value_gt_sixteenth_of_game3_win_of_three_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hq : 3 ≤ P.q₀)
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  exact game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀ P (by omega) σ hw

/-- `game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀` under `q₀ ≥ 4`. -/
theorem game2c_value_gt_sixteenth_of_game3_win_of_four_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hq : 4 ≤ P.q₀)
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  exact game2c_value_gt_sixteenth_of_game3_win_of_three_le_q₀ P (by omega) σ hw

/-- `game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀` under `q₀ ≥ 5`. -/
theorem game2c_value_gt_sixteenth_of_game3_win_of_five_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hq : 5 ≤ P.q₀)
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  exact game2c_value_gt_sixteenth_of_game3_win_of_four_le_q₀ P (by omega) σ hw

/-- `game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀` under `q₀ ≥ 8`. -/
theorem game2c_value_gt_sixteenth_of_game3_win_of_eight_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hq : 8 ≤ P.q₀)
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  exact game2c_value_gt_sixteenth_of_game3_win_of_five_le_q₀ P (by omega) σ hw

/-- `game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀` under `q₀ ≥ 21`. -/
theorem game2c_value_gt_sixteenth_of_game3_win_of_twentyOne_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hq : 21 ≤ P.q₀)
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  exact game2c_value_gt_sixteenth_of_game3_win_of_eight_le_q₀ P (by omega) σ hw



/-- `game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀` under `q₀ ≥ 26`. -/
theorem game2c_value_gt_sixteenth_of_game3_win_of_twentySix_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hq : 26 ≤ P.q₀)
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  exact game2c_value_gt_sixteenth_of_game3_win_of_twentyOne_le_q₀ P (by omega) σ hw


/-- `game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀` under `q₀ ≥ 40`. -/
theorem game2c_value_gt_sixteenth_of_game3_win.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hq : 40 ≤ P.q₀)
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ) :
    (2 : ℝ)^(-(P.q₂ : ℝ)/16) <
      (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  exact game2c_value_gt_sixteenth_of_game3_win_of_twentySix_le_q₀ P (by omega) σ hw

/-- Lemma 6.31 for `q₀ ≥ 2`: `val(Game3) ≤ δ`, using the middle-game bound
`value_game2c_le_sixteenth`, which needs no hypothesis beyond Condition 3.9. -/
theorem value_game3_le_delta_of_two_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq : 2 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  classical
  have hq₂ : 840 ≤ P.q₂ := by
    have hℓ : 5 ≤ P.ell₁ := by
      have hqR : (2 : ℝ) ≤ P.q₀ := by exact_mod_cast hq
      have hh : (5 : ℝ) ≤ P.ell₁ := by
        nlinarith only [C_mul_q₀_le_ell₁ P, P.hC, hqR]
      exact_mod_cast hh
    have hℓR : (5 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast hℓ
    have hqR : (840 : ℝ) ≤ (P.q₂ : ℝ) := by
      have h40 := (mul_le_mul_of_nonneg_right P.hC (sq_nonneg (P.ell₁ : ℝ))).trans P.q₂_ge
      nlinarith [sq_nonneg ((P.ell₁ : ℝ)-5)]
    exact_mod_cast hqR
  refine Game.value_le_of_forall_strategy _ fun σ => ?_
  by_contra hn
  have hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ := lt_of_not_ge hn
  have hlower := game2c_value_gt_sixteenth_of_game3_win_of_two_le_q₀ P hq σ hw
  have hupper := value_game2c_le_sixteenth P hq₂ hHne hH
  exact (not_lt_of_ge hupper) hlower

/-- Lemma 6.31 when `ℓ₁ ≥ 2^68`. For `q₀ ≥ 2` this is `value_game3_le_delta_of_two_le_q₀`; for
`q₀ = 1` the same game satisfies Condition 3.9 with `q₀ = 2` (`Params67.condition39AtTwo`). -/
theorem value_game3_le_delta_of_large_inner_dimension.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hell : (2 : ℕ)^68 ≤ P.ell₁)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  by_cases hq2 : 2 ≤ P.q₀
  · exact value_game3_le_delta_of_two_le_q₀ P hq2 hHne hH
  · have hq1 : P.q₀=1 := by have := P.q₀_pos; omega
    let P2 := Params67.condition39AtTwo P hq1 hell
    have : NeZero P2.t := ‹NeZero P.t›
    have : Nonempty (EdgeChoice H P2.k) := ‹Nonempty (EdgeChoice H P.k)›
    have hh := value_game3_le_delta_of_two_le_q₀ P2 (by change 2 ≤ 2; omega) hHne hH
    exact hh

/-- Lemma 6.31 for every positive `q₀` when `C ≥ 2^23`; this forces `ℓ₁ ≥ 2^68`. -/
theorem value_game3_le_delta_of_large_constant.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hC : (2 : ℝ)^23 ≤ C)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  have hcube : (2 : ℝ)^68 ≤ C^3 :=
    (show (2 : ℝ)^68 ≤ ((2 : ℝ)^23)^3 by norm_num).trans
      (pow_le_pow_left₀ (by positivity) hC 3)
  have hq1 : (1 : ℝ) ≤ P.q₀ := by exact_mod_cast P.q₀_pos
  have hqpow : (1 : ℝ) ≤ (P.q₀ : ℝ)^C := Real.one_le_rpow hq1 P.C_pos.le
  have hellR : (2 : ℝ)^68 ≤ (P.ell₁ : ℝ) := hcube.trans
    ((le_mul_of_one_le_right (by positivity) hqpow).trans
      (Params67.C_cubed_mul_q₀_rpow_le_ell₁ P))
  have hell : (2 : ℕ)^68 ≤ P.ell₁ := by exact_mod_cast hellR
  exact value_game3_le_delta_of_large_inner_dimension P hell hHne hH

/-- Lemma 6.31 for `q₀ ≥ 3`, by the argument of `value_game3_le_delta_of_two_le_q₀`. -/
theorem value_game3_le_delta_of_three_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq : 3 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  classical
  have hq₂ : 840 ≤ P.q₂ := by
    have hℓ : 5 ≤ P.ell₁ := by
      have hqR : (3 : ℝ) ≤ P.q₀ := by exact_mod_cast hq
      have hh : (5 : ℝ) ≤ P.ell₁ := by
        nlinarith only [C_mul_q₀_le_ell₁ P, P.hC, hqR]
      exact_mod_cast hh
    have hℓR : (5 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast hℓ
    have hqR : (840 : ℝ) ≤ (P.q₂ : ℝ) := by
      have h40 := (mul_le_mul_of_nonneg_right P.hC (sq_nonneg (P.ell₁ : ℝ))).trans P.q₂_ge
      nlinarith [sq_nonneg ((P.ell₁ : ℝ)-5)]
    exact_mod_cast hqR
  refine Game.value_le_of_forall_strategy _ fun σ => ?_
  by_contra hn
  have hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ := lt_of_not_ge hn
  have hlower := game2c_value_gt_sixteenth_of_game3_win_of_three_le_q₀ P hq σ hw
  have hupper := value_game2c_le_sixteenth P hq₂ hHne hH
  exact (not_lt_of_ge hupper) hlower

/-- Lemma 6.31 for `q₀ ≥ 4`, by the argument of `value_game3_le_delta_of_two_le_q₀`. -/
theorem value_game3_le_delta_of_four_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq : 4 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  classical
  have hq₂ : 840 ≤ P.q₂ := by
    have hℓ : 5 ≤ P.ell₁ := by
      have hqR : (4 : ℝ) ≤ P.q₀ := by exact_mod_cast hq
      have hh : (5 : ℝ) ≤ P.ell₁ := by
        nlinarith only [C_mul_q₀_le_ell₁ P, P.hC, hqR]
      exact_mod_cast hh
    have hℓR : (5 : ℝ) ≤ (P.ell₁ : ℝ) := by exact_mod_cast hℓ
    have hqR : (840 : ℝ) ≤ (P.q₂ : ℝ) := by
      have h40 := (mul_le_mul_of_nonneg_right P.hC (sq_nonneg (P.ell₁ : ℝ))).trans P.q₂_ge
      nlinarith [sq_nonneg ((P.ell₁ : ℝ)-5)]
    exact_mod_cast hqR
  refine Game.value_le_of_forall_strategy _ fun σ => ?_
  by_contra hn
  have hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ := lt_of_not_ge hn
  have hlower := game2c_value_gt_sixteenth_of_game3_win_of_four_le_q₀ P hq σ hw
  have hupper := value_game2c_le_sixteenth P hq₂ hHne hH
  exact (not_lt_of_ge hupper) hlower

/-- Lemma 6.31 under `q₀ ≥ 5`. -/
theorem value_game3_le_delta_of_five_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq : 5 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  exact value_game3_le_delta_of_four_le_q₀ P (by omega) hHne hH

/-- Lemma 6.31 under `q₀ ≥ 8`. -/
theorem value_game3_le_delta_of_eight_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq : 8 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  exact value_game3_le_delta_of_five_le_q₀ P (by omega) hHne hH

/-- Lemma 6.31 under `q₀ ≥ 21`. -/
theorem value_game3_le_delta_of_twentyOne_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq : 21 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  exact value_game3_le_delta_of_eight_le_q₀ P (by omega) hHne hH



/-- Lemma 6.31 under `q₀ ≥ 26`. -/
theorem value_game3_le_delta_of_twentySix_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq : 26 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  exact value_game3_le_delta_of_twentyOne_le_q₀ P (by omega) hHne hH


/-- Lemma 6.31 under `q₀ ≥ 40`. -/
theorem value_game3_le_delta_of_forty_le_q₀.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)] (hq : 40 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  exact value_game3_le_delta_of_twentySix_le_q₀ P (by omega) hHne hH

/-- Lemma 6.31 for `q₀ ≥ 40` when `q₂ + 8 + 2·513·q₂² < ℓ₂`, using Theorem 3.3 with the
Grassmann expansion constant `513`. -/
theorem value_game3_le_delta_of_dimension_gap.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * 513 * (P.q₂ : ℝ)^2 < (P.ell₂ : ℝ))
    (hq : 40 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ := by
  classical
  refine Game.value_le_of_forall_strategy _ fun σ => ?_
  by_contra hn
  have hw : P.δ < (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).winProb σ := lt_of_not_ge hn
  have hlower := game2c_value_gt_sixteenth_of_game3_win P hq σ hw
  have h₃₃ : Theorem33At.{u,u} 513 :=
    theorem33At_of_lemmaD8 (lemmaD8At_of_grExpansionAt grassmannExpansion_513)
  have hupper := value_game2c_le_pow P (C₃ := 513) (by norm_num) h₃₃
    hell₂ hHne hH
  have hupperWeak := hupper.trans (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) (by
      have := Nat.cast_nonneg (α := ℝ) P.q₂
      linarith : -(P.q₂ : ℝ)/4 ≤ -(P.q₂ : ℝ)/16))
  exact (not_lt_of_ge hupperWeak) hlower

/-- Lemma 6.31 for `C ≥ 1028` and `q₀ ≥ 356`, through `value_game3_le_delta_of_dimension_gap`
and `Params67.middle_dimension_gap`. -/
theorem value_game3_le_delta_of_large_parameters.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hC : 1028 ≤ C) (hq : 356 ≤ P.q₀)
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game3 H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ :=
  value_game3_le_delta_of_dimension_gap P (Params67.middle_dimension_gap P hC) (by omega) hHne hH

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Soundness of the corrected game for `C ≥ 2^23`, without the `sorry` of `value_game3_le_delta`:
`val(G_□) ≤ δ` via `value_game3_le_delta_of_large_constant`. -/
theorem value_gameSq_le_delta_of_large_constant {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hC : (2 : ℝ)^23 ≤ C) (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (gameSq H P.k P.ell₁ P.ell₂ P.t P.s P.ell₁_pos
      (betaNN P) (betaNN_le_one P)).value ≤ P.δ :=
  (value_gameSq_le_value_game3 _ _ _ _ _ _ _ _ _).trans
    (value_game3_le_delta_of_large_constant P hC hHne hH)

end
end Hardness.FourToOne.Inner
