import PCP.Dinur.SelfLoop.PowerUnsat
import PCP.Dinur.Amplification.MomentAssembly

/-!
# The self-looped amplification theorem (Dinur §6, Eq (7))

This module proves the amplification inequality of §6 of I. Dinur, *The PCP theorem by gap
amplification*, for the powered graph built from walks with self-loops (the paper's `Gᵗ`).
It applies the Paley–Zygmund inequality (Dinur's Equation (7)) on the self-looped sample
space `selfLoopWalkSpace` and concludes a lower bound on `selfLoopUNSAT`, the weighted
UNSAT of the self-looped power:

  `(p²·c₁²/(2c₂))·√t·min(base.UNSAT, 1/t) ≤ selfLoopUNSAT(Gᵗ)`.

All quantities live on one probability space: the normalized self-looped measure
`lazyNormWeight w = lazyWalkWeight w / selfLoopMassTotal`, with `N = lazyNcount` the number
of hits of a walk. The three moment facts (first moment `=`, second moment `≤`, positivity)
are the normalized forms of the identities of `PCP.Dinur.SelfLoop.Marginal`, and the bound
`Pr[N > 0] ≤ selfLoopUNSAT` is `prob_lazyNcount_pos_le_selfLoopUNSAT`
(`PCP.Dinur.SelfLoop.PowerUnsat`).

The first-moment hypothesis `hEN : c₁√t·ρ ≤ lazy_expectN / Z_tot` and the second-moment
hypothesis `hEN2 : lazy_expectNcountSq / Z_tot ≤ c₂√t·ρ` are the `Z_tot`-divided forms of
`lazy_lemma_6_2` (`PCP.Dinur.SelfLoop.FirstMoment`) and `lazy_lemma_6_3_closed`
(`PCP.Dinur.SelfLoop.MomentBounds`), taken here as explicit hypotheses.

The second half of the file repeats the argument for an arbitrary decoder `σ` in place of
the popular-opinion assignment (`lazy_UNSAT_selfLoopPower_ge_amplifiedOn`), and for the hit
count scaled by a weight `ww > 0` (`lazy_UNSAT_selfLoopPower_ge_amplified_scaledOn`).
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The normalized self-looped measure and its moment facts -/

/-- **The normalized self-looped walk weight** `normWeight w = lazyWalkWeight w / Z_tot`,
the probability measure on the self-looped sample space (total mass `1`). -/
noncomputable def lazyNormWeight (P : PoweringData V S) (t : ℕ)
    (w : SelfLoopWalkIndex P t) : ℝ :=
  P.lazyWalkWeight t w / P.selfLoopMassTotal t

omit [Fintype S] [DecidableEq S] in
/-- `lazyNormWeight ≥ 0` (nonnegative weight over nonnegative total). -/
theorem lazyNormWeight_nonneg (P : PoweringData V S) (t : ℕ) (hd : 0 < P.d)
    (w : SelfLoopWalkIndex P t) :
    0 ≤ P.lazyNormWeight t w :=
  div_nonneg (P.lazyWalkWeight_nonneg t hd w) (P.selfLoopMassTotal_nonneg t hd)

/-- **Normalized first moment.**  `∑_w normWeight·N = p·lazy_expectN / Z_tot`, the
`Z_tot`-division of the first-moment identity `selfLoop_avg_N_eq`. -/
theorem selfLoop_avg_N_norm_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ i ∈ middleWindow t, ∀ m : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ i ∈ middleWindow t, ∀ m' : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m') :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyNormWeight t w * P.lazyNcount t sigmaTilde w)
      = P.lazyMoveProb * P.lazy_expectN t sigmaTilde / P.selfLoopMassTotal t := by
  unfold lazyNormWeight
  rw [← P.selfLoop_avg_N_eq t sigmaTilde hpopAnchor hpopP hpopS, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **Normalized second moment bound, with factor 2.**
`∑_w normWeight·N² ≤ 2·(lazy_expectNcountSq / Z_tot)`, the `Z_tot`-division of the
bound `selfLoop_avg_Nsq_le` (`∑ w·N² ≤ 2·lazy_expectNcountSq`).  The
factor 2 is the min/max off-diagonal double-count and goes into the final
constant `p²c1²/(2c2)`. -/
theorem selfLoop_avg_Nsq_norm_le [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d)
    (hd2 : 2 ≤ P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hZtot : 0 < P.selfLoopMassTotal t) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyNormWeight t w * P.lazyNcount t sigmaTilde w ^ 2)
      ≤ 2 * (P.lazy_expectNcountSq t sigmaTilde / P.selfLoopMassTotal t) := by
  have hrw : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcount t sigmaTilde w ^ 2)
      = (∑ w ∈ P.selfLoopWalkSpace t,
          P.lazyWalkWeight t w * P.lazyNcount t sigmaTilde w ^ 2) / P.selfLoopMassTotal t := by
    unfold lazyNormWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hrw]
  rw [show 2 * (P.lazy_expectNcountSq t sigmaTilde / P.selfLoopMassTotal t)
      = (2 * P.lazy_expectNcountSq t sigmaTilde) / P.selfLoopMassTotal t by ring]
  apply div_le_div_of_nonneg_right (P.selfLoop_avg_Nsq_le hd hd2 t sigmaTilde) hZtot.le

/-- **Normalized second moment positivity.**  `0 < ∑_w normWeight·N²`, from
`selfLoop_Nsq_pos` and `Z_tot > 0`. -/
theorem selfLoop_Nsq_norm_pos [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    (hd2 : 2 ≤ P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hZtot : 0 < P.selfLoopMassTotal t)
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ i ∈ middleWindow t, ∀ m : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ i ∈ middleWindow t, ∀ m' : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m')
    (hEN : 0 < P.lazy_expectN t sigmaTilde) :
    0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcount t sigmaTilde w ^ 2 := by
  have hrw : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcount t sigmaTilde w ^ 2)
      = (∑ w ∈ P.selfLoopWalkSpace t,
          P.lazyWalkWeight t w * P.lazyNcount t sigmaTilde w ^ 2) / P.selfLoopMassTotal t := by
    unfold lazyNormWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hrw]
  exact div_pos (P.selfLoop_Nsq_pos hd hd2 t sigmaTilde hpopAnchor hpopP hpopS hEN) hZtot

/-- **The normalized `{N>0}` mass equals the un-normalized mass over `Z_tot`.** -/
theorem selfLoop_normMass_pos_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) :
    (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcount t sigmaTilde w),
        P.lazyNormWeight t w)
      = (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcount t sigmaTilde w),
          P.lazyWalkWeight t w) / P.selfLoopMassTotal t := by
  unfold lazyNormWeight
  rw [Finset.sum_div]

/-! ## The amplification theorem -/

/-- **Equation (7) on the self-looped walk space (Dinur §6).**
Assume `2 ≤ P.d`, a density `ρ ≥ min(base.UNSAT, 1/t)`, the first and second moment bounds
in their `Z_tot`-normalized form (`hEN`, `hEN2`, the `Z_tot`-divisions of
`lazy_lemma_6_2`/`lazy_lemma_6_3_closed`), `0 < E[N]`, that `sigmaTilde` attains the
self-looped UNSAT minimum (`hmin`), a positive total self-looped mass (`hZtot`), and that
the popular opinions at radii `ballRadius t`, `i - 1` and `t - i` agree with
`popularOpinion` (`hpopAnchor`, `hpopP`, `hpopS`). Then

  `(p²·c₁²/(2c₂))·√t·min(base.UNSAT, 1/t) ≤ selfLoopUNSAT(Gᵗ)`.

The proof is Paley–Zygmund (`amplification_envelope`) on the normalized self-looped measure
`lazyNormWeight`, followed by `prob_lazyNcount_pos_le_selfLoopUNSAT`. The factor 2 in `2c₂`
comes from the second-moment bound `selfLoop_avg_Nsq_le`, where the symmetric product
`lazyZi·lazyZi` counts each unordered pair of steps twice; it changes only the constant,
not the `√t` gain.

As in Dinur §6, every quantity (`E[N]`, `E[N²]`, `Pr[N>0]`) is on the same self-looped
probability space, and the conclusion is about the paper's `UNSAT(Gᵗ)`. -/
theorem lazy_UNSAT_selfLoopPower_ge_amplified [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d) (t : ℕ) (base : ConstraintGraph V S)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (c1 c2 rho : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hmin_le_rho : min base.UNSAT (1 / t) ≤ rho)
    (hENpos : 0 < P.lazy_expectN t sigmaTilde)
    (hEN : c1 * Real.sqrt t * rho ≤ P.lazy_expectN t sigmaTilde / P.selfLoopMassTotal t)
    (hEN2 : P.lazy_expectNcountSq t sigmaTilde / P.selfLoopMassTotal t
      ≤ c2 * Real.sqrt t * rho)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t)
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ i ∈ middleWindow t, ∀ m : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ i ∈ middleWindow t, ∀ m' : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m') :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t)
      ≤ P.selfLoopUNSAT t := by
  classical
  -- `0 < p`: the probability of a move rather than a marked self-loop, using `d ≥ 2`.
  have hp : 0 < P.lazyMoveProb := P.lazyMoveProb_pos hd2
  -- The first-moment identity is `∑ normWeight·N = p·lazy_expectN/Z_tot`: a hit at a step
  -- forces a move, which has probability `p`. So the first-moment constant is `c1' := p·c1`.
  have hEN' : (P.lazyMoveProb * c1) * Real.sqrt t * rho ≤
      ∑ w ∈ P.selfLoopWalkSpace t, P.lazyNormWeight t w * P.lazyNcount t sigmaTilde w := by
    rw [P.selfLoop_avg_N_norm_eq t sigmaTilde hpopAnchor hpopP hpopS]
    rw [mul_div_assoc]
    have hstep : (P.lazyMoveProb * c1) * Real.sqrt t * rho
        = P.lazyMoveProb * (c1 * Real.sqrt t * rho) := by ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_left hEN hp.le
  have hEN2pos' : 0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcount t sigmaTilde w ^ 2 :=
    P.selfLoop_Nsq_norm_pos hd hd2 t sigmaTilde hZtot hpopAnchor hpopP hpopS hENpos
  -- Second-moment constant `c2' := 2·c2`: `∑ normWeight·N² ≤ 2·(.../Z_tot) ≤ 2·c2·√t·ρ`.
  have hEN2' : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcount t sigmaTilde w ^ 2)
        ≤ (2 * c2) * Real.sqrt t * rho := by
    refine le_trans (P.selfLoop_avg_Nsq_norm_le hd hd2 t sigmaTilde hZtot) ?_
    rw [show (2 * c2) * Real.sqrt t * rho = 2 * (c2 * Real.sqrt t * rho) by ring]
    exact mul_le_mul_of_nonneg_left hEN2 (by norm_num)
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have h2c2 : 0 < 2 * c2 := by positivity
  -- Paley–Zygmund on the normalized self-looped space, with `c1' = p·c1`, `c2' = 2·c2`.
  have henv :
      ((P.lazyMoveProb * c1) ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t) ≤
        (∑ w ∈ (P.selfLoopWalkSpace t).filter
            (fun w => 0 < P.lazyNcount t sigmaTilde w), P.lazyNormWeight t w) :=
    amplification_envelope (P.selfLoopWalkSpace t) (P.lazyNormWeight t)
      (P.lazyNcount t sigmaTilde)
      (fun w _ => P.lazyNormWeight_nonneg t hd w)
      (fun w _ => P.lazyNcount_nonneg t sigmaTilde w)
      (P.lazyMoveProb * c1) (2 * c2) (t : ℝ) base.UNSAT rho (mul_pos hp hc1) h2c2 ht
      base.UNSAT_nonneg hmin_le_rho hEN' hEN2pos' hEN2'
  -- `(p·c1)² = p²·c1²`.
  have henv' :
      (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t) ≤
        (∑ w ∈ (P.selfLoopWalkSpace t).filter
            (fun w => 0 < P.lazyNcount t sigmaTilde w), P.lazyNormWeight t w) := by
    rw [show P.lazyMoveProb ^ 2 * c1 ^ 2 = (P.lazyMoveProb * c1) ^ 2 by ring]
    exact henv
  -- `Pr[N > 0] ≤ selfLoopUNSAT`, on the same normalized space.
  have hrej :
      (∑ w ∈ (P.selfLoopWalkSpace t).filter
          (fun w => 0 < P.lazyNcount t sigmaTilde w), P.lazyNormWeight t w)
        ≤ P.selfLoopUNSAT t := by
    rw [P.selfLoop_normMass_pos_eq t sigmaTilde]
    exact P.prob_lazyNcount_pos_le_selfLoopUNSAT hd t sigmaTilde hmin hZtot
  exact le_trans henv' hrej

/-! ## The `σ`-generic self-looped amplification theorem -/

/-- **A walk with a hit rejects, for an arbitrary decoder `σ`.**  The analogue of
`selfLoop_walkRejects_of_Ncount_pos` without the plurality-alignment hypotheses: a
self-looped walk with `lazyNcountOn σ > 0` rejects the loopless powered constraint on its
endpoints.  The proof is the same, with `σ` in place of `popularOpinion`: the two ball
memberships in `hitByEdgeSLOn σ` give the seats, the two opinion-match conjuncts fix the seat
values to `σ`, and `walkEdgeRel_rejects` applies. -/
theorem selfLoop_walkRejects_of_NcountOn_pos [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (w : SelfLoopWalkIndex P t) (hN : 0 < P.lazyNcountOn t sigmaTilde σ w) :
    P.selfLoopWalkRejects t sigmaTilde w := by
  -- `lazyNcountOn σ > 0 ↔ ∃ i ∈ middleWindow t, hitByEdgeSLOn σ w i` (as `lazyNcount_pos_iff`).
  have hpos_iff : 0 < P.lazyNcountOn t sigmaTilde σ w ↔
      ∃ i ∈ middleWindow t, P.hitByEdgeSLOn t sigmaTilde σ w i := by
    unfold lazyNcountOn lazyNiOn
    constructor
    · intro hpos
      by_contra hcon
      push Not at hcon
      have hz : ∀ i ∈ middleWindow t,
          (if P.hitByEdgeSLOn t sigmaTilde σ w i then (1 : ℝ) else 0) = 0 :=
        fun i hi => ite_eq_right (hcon i hi)
      rw [Finset.sum_congr rfl hz, Finset.sum_const_zero] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨i, hi, hhit⟩
      refine Finset.sum_pos' (fun j _ => by split <;> norm_num) ⟨i, hi, ?_⟩
      rw [ite_eq_left hhit]; norm_num
  obtain ⟨i, _, hhit⟩ := hpos_iff.mp hN
  obtain ⟨hadj, hrelrej, hopU, hopV, hmemU, hmemV⟩ := hhit
  have hcapU : (P.ballFinset t w.u).card ≤ P.ballCap t :=
    P.ballFinset_card_le_sum_pow t w.u
  have hcapV : (P.ballFinset t w.v).card ≤ P.ballCap t :=
    P.ballFinset_card_le_sum_pow t w.v
  have hexU : ∃ k : Fin (P.ballCap t), P.seat t w.u k = P.getVertSL t w (i - 1) :=
    P.seat_surjOn_ball t w.u hcapU hmemU
  have hexV : ∃ k : Fin (P.ballCap t), P.seat t w.v k = P.getVertSL t w i :=
    P.seat_surjOn_ball t w.v hcapV hmemV
  set i' := hexU.choose with hi'
  have hseatU : P.seat t w.u i' = P.getVertSL t w (i - 1) := hexU.choose_spec
  set j' := hexV.choose with hj'
  have hseatV : P.seat t w.v j' = P.getVertSL t w i := hexV.choose_spec
  have haU : sigmaTilde w.u i' = P.opinionAt t sigmaTilde w.u (P.getVertSL t w (i - 1)) := by
    unfold opinionAt; rw [dite_eq_left hexU]
  have haV : sigmaTilde w.v j' = P.opinionAt t sigmaTilde w.v (P.getVertSL t w i) := by
    unfold opinionAt; rw [dite_eq_left hexV]
  have hai : sigmaTilde w.u i' = σ (P.getVertSL t w (i - 1)) := by rw [haU, hopU]
  have hbj : sigmaTilde w.v j' = σ (P.getVertSL t w i) := by rw [haV, hopV]
  have hxmem : P.getVertSL t w (i - 1) ∈ P.ballFinset t w.u ∪ P.ballFinset t w.v :=
    Finset.mem_union_left _ (hseatU ▸ P.seat_mem_ballFinset t w.u i')
  have hymem : P.getVertSL t w i ∈ P.ballFinset t w.u ∪ P.ballFinset t w.v :=
    Finset.mem_union_right _ (hseatV ▸ P.seat_mem_ballFinset t w.v j')
  refine P.walkEdgeRel_rejects t w.u w.v (sigmaTilde w.u) (sigmaTilde w.v)
    (P.getVertSL t w (i - 1)) (P.getVertSL t w i) i' j' hseatU hseatV hxmem hymem hadj ?_
  rw [hai, hbj]
  exact hrelrej

/-- **`Pr[N > 0] ≤ selfLoopUNSAT`, for an arbitrary decoder `σ`.**
The analogue of `prob_lazyNcount_pos_le_selfLoopUNSAT`: when `sigmaTilde` attains the
self-looped UNSAT minimum, the normalized self-looped mass of `{lazyNcountOn σ > 0}` is at
most `selfLoopUNSAT(Gᵗ)`.  The set `{N > 0}` is contained in the set of walks rejected by
`sigmaTilde` (`selfLoop_walkRejects_of_NcountOn_pos`), and the weights are nonnegative. -/
theorem prob_lazyNcountOn_pos_le_selfLoopUNSAT [Nonempty S] (P : PoweringData V S)
    (hd : 0 < P.d) (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w),
        P.lazyWalkWeight t w) / P.selfLoopMassTotal t
      ≤ P.selfLoopUNSAT t := by
  rw [← hmin]
  unfold selfLoopWeightedUnsatFracOn
  rw [P.selfLoop_rejectMass_eq_filter t sigmaTilde]
  have hsub : (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w) ⊆
      (P.selfLoopWalkSpace t).filter
        (fun w => (sigmaTilde w.u, sigmaTilde w.v) ∉ P.walkEdgeRel t w.u w.v) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, P.selfLoop_walkRejects_of_NcountOn_pos t sigmaTilde σ w hw.2⟩
  have hnum :
      (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w),
          P.lazyWalkWeight t w)
        ≤ ∑ w ∈ (P.selfLoopWalkSpace t).filter
            (fun w => (sigmaTilde w.u, sigmaTilde w.v) ∉ P.walkEdgeRel t w.u w.v),
          P.lazyWalkWeight t w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun w _ _ => P.lazyWalkWeight_nonneg t hd w)
  gcongr

omit [Fintype S] in
/-- **Normalized first moment, `σ`-generic.**  `∑_w normWeight·NcountOn σ
= p·lazy_expectNOn σ / Z_tot`, the `Z_tot`-division of `selfLoop_avg_NOn_eq`. -/
theorem selfLoop_avg_NOn_norm_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w)
      = P.lazyMoveProb * P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t := by
  unfold lazyNormWeight
  rw [← P.selfLoop_avg_NOn_eq t sigmaTilde σ, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

omit [Fintype S] in
/-- **Normalized second moment bound, `σ`-generic.**  `∑_w normWeight·NcountOn σ²
≤ 2·(lazy_expectNcountSqOn σ / Z_tot)`, the `Z_tot`-division of `selfLoop_avg_NsqOn_le`. -/
theorem selfLoop_avg_NsqOn_norm_le [Nonempty S] [Nonempty V] (P : PoweringData V S)
    (hd : 0 < P.d) (hd2 : 2 ≤ P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (∑ w ∈ P.selfLoopWalkSpace t, P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2)
      ≤ 2 * (P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t) := by
  have hrw : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2)
      = (∑ w ∈ P.selfLoopWalkSpace t,
          P.lazyWalkWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2)
        / P.selfLoopMassTotal t := by
    unfold lazyNormWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hrw]
  rw [show 2 * (P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t)
      = (2 * P.lazy_expectNcountSqOn t σ) / P.selfLoopMassTotal t by ring]
  apply div_le_div_of_nonneg_right (P.selfLoop_avg_NsqOn_le hd hd2 t sigmaTilde σ) hZtot.le

omit [Fintype S] in
/-- **Normalized second moment positivity, `σ`-generic**, from `selfLoop_NsqOn_pos`
and `Z_tot > 0`. -/
theorem selfLoop_NsqOn_norm_pos [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    (hd2 : 2 ≤ P.d) (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (hZtot : 0 < P.selfLoopMassTotal t) (hEN : 0 < P.lazy_expectNOn t sigmaTilde σ) :
    0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2 := by
  have hrw : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2)
      = (∑ w ∈ P.selfLoopWalkSpace t,
          P.lazyWalkWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2)
        / P.selfLoopMassTotal t := by
    unfold lazyNormWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hrw]
  exact div_pos (P.selfLoop_NsqOn_pos hd hd2 t sigmaTilde σ hEN) hZtot

omit [Fintype S] in
/-- **The normalized `{NcountOn σ>0}` mass equals the un-normalized mass over `Z_tot`.** -/
theorem selfLoop_normMassOn_pos_eq [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S) :
    (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w),
        P.lazyNormWeight t w)
      = (∑ w ∈ (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w),
          P.lazyWalkWeight t w) / P.selfLoopMassTotal t := by
  unfold lazyNormWeight
  rw [Finset.sum_div]

/-- **Equation (7) on the self-looped walk space, for an arbitrary decoder `σ`.**  The
analogue of `lazy_UNSAT_selfLoopPower_ge_amplified` in which a single decoder `σ` is used in
every moment quantity (`lazyNcountOn σ`, `lazy_expectNOn σ`, `lazy_expectNcountSqOn σ`), with
the density `ρ ≥ min(base.UNSAT, 1/t)` free. Because the same `σ` appears in the hit
indicator and in the moments, the plurality-alignment hypotheses
`hpopAnchor`/`hpopP`/`hpopS` are not needed. The proof is the same Paley–Zygmund argument
(`amplification_envelope` on the normalized measure, followed by
`prob_lazyNcountOn_pos_le_selfLoopUNSAT`):

  `(p²·c₁²/(2c₂))·√t·min(base.UNSAT, 1/t) ≤ selfLoopUNSAT(Gᵗ)`. -/
theorem lazy_UNSAT_selfLoopPower_ge_amplifiedOn [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d) (t : ℕ) (base : ConstraintGraph V S)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (c1 c2 rho : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hmin_le_rho : min base.UNSAT (1 / t) ≤ rho)
    (hENpos : 0 < P.lazy_expectNOn t sigmaTilde σ)
    (hEN : c1 * Real.sqrt t * rho ≤ P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t)
    (hEN2 : P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t ≤ c2 * Real.sqrt t * rho)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t)
      ≤ P.selfLoopUNSAT t := by
  classical
  have hp : 0 < P.lazyMoveProb := P.lazyMoveProb_pos hd2
  have hEN' : (P.lazyMoveProb * c1) * Real.sqrt t * rho ≤
      ∑ w ∈ P.selfLoopWalkSpace t, P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w := by
    rw [P.selfLoop_avg_NOn_norm_eq t sigmaTilde σ]
    rw [mul_div_assoc]
    have hstep : (P.lazyMoveProb * c1) * Real.sqrt t * rho
        = P.lazyMoveProb * (c1 * Real.sqrt t * rho) := by ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_left hEN hp.le
  have hEN2pos' : 0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2 :=
    P.selfLoop_NsqOn_norm_pos hd hd2 t sigmaTilde σ hZtot hENpos
  have hEN2' : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2)
        ≤ (2 * c2) * Real.sqrt t * rho := by
    refine le_trans (P.selfLoop_avg_NsqOn_norm_le hd hd2 t sigmaTilde σ hZtot) ?_
    rw [show (2 * c2) * Real.sqrt t * rho = 2 * (c2 * Real.sqrt t * rho) by ring]
    exact mul_le_mul_of_nonneg_left hEN2 (by norm_num)
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have h2c2 : 0 < 2 * c2 := by positivity
  have henv :
      ((P.lazyMoveProb * c1) ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t) ≤
        (∑ w ∈ (P.selfLoopWalkSpace t).filter
            (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w), P.lazyNormWeight t w) :=
    amplification_envelope (P.selfLoopWalkSpace t) (P.lazyNormWeight t)
      (P.lazyNcountOn t sigmaTilde σ)
      (fun w _ => P.lazyNormWeight_nonneg t hd w)
      (fun w _ => P.lazyNcountOn_nonneg t sigmaTilde σ w)
      (P.lazyMoveProb * c1) (2 * c2) (t : ℝ) base.UNSAT rho (mul_pos hp hc1) h2c2 ht
      base.UNSAT_nonneg hmin_le_rho hEN' hEN2pos' hEN2'
  have henv' :
      (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t) ≤
        (∑ w ∈ (P.selfLoopWalkSpace t).filter
            (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w), P.lazyNormWeight t w) := by
    rw [show P.lazyMoveProb ^ 2 * c1 ^ 2 = (P.lazyMoveProb * c1) ^ 2 by ring]
    exact henv
  have hrej :
      (∑ w ∈ (P.selfLoopWalkSpace t).filter
          (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w), P.lazyNormWeight t w)
        ≤ P.selfLoopUNSAT t := by
    rw [P.selfLoop_normMassOn_pos_eq t sigmaTilde σ]
    exact P.prob_lazyNcountOn_pos_le_selfLoopUNSAT hd t sigmaTilde σ hmin hZtot
  exact le_trans henv' hrej

/-- **Equation (7) on the self-looped walk space with a scaled hit count.**  The version of
`lazy_UNSAT_selfLoopPower_ge_amplifiedOn` in which the Paley–Zygmund statistic is
`ww · lazyNcountOn σ` for a weight `ww > 0`, so the moment hypotheses are stated for the
scaled count (`hEN` on `ww·E[N]`, `hEN2` on `ww²·E[N²]`). Since `{ww·N > 0} = {N > 0}`,
the bound `prob_lazyNcountOn_pos_le_selfLoopUNSAT` applies as before, and
`amplification_envelope` gives the same constant `p²·c₁²/(2c₂)`. This form serves the
dense case: when the edge density `ρ` exceeds `1/t`, one takes `ww = 1/(t·ρ)` and density
`1/t`, and the second-moment bound holds at that truncated density although it fails at
`ρ`. -/
theorem lazy_UNSAT_selfLoopPower_ge_amplified_scaledOn [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d) (t : ℕ) (base : ConstraintGraph V S)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (c1 c2 rho ww : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hww0 : 0 < ww)
    (hmin_le_rho : min base.UNSAT (1 / t) ≤ rho)
    (hENpos : 0 < P.lazy_expectNOn t sigmaTilde σ)
    (hEN : c1 * Real.sqrt t * rho ≤
      ww * (P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t))
    (hEN2 : ww ^ 2 * (P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t)
      ≤ c2 * Real.sqrt t * rho)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t)
      ≤ P.selfLoopUNSAT t := by
  classical
  have hp : 0 < P.lazyMoveProb := P.lazyMoveProb_pos hd2
  -- scaled first moment: `∑ normW·(ww·N) = ww·(p·E[N]/Z)`
  have hAvgNw : (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyNormWeight t w * (ww * P.lazyNcountOn t sigmaTilde σ w))
      = ww * (P.lazyMoveProb * P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t) := by
    rw [← P.selfLoop_avg_NOn_norm_eq t sigmaTilde σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  have hEN' : (P.lazyMoveProb * c1) * Real.sqrt t * rho ≤
      ∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyNormWeight t w * (ww * P.lazyNcountOn t sigmaTilde σ w) := by
    rw [hAvgNw]
    have hmul := mul_le_mul_of_nonneg_left hEN hp.le
    calc (P.lazyMoveProb * c1) * Real.sqrt t * rho
        = P.lazyMoveProb * (c1 * Real.sqrt t * rho) := by ring
      _ ≤ P.lazyMoveProb * (ww * (P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t)) := hmul
      _ = ww * (P.lazyMoveProb * P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t) := by ring
  -- scaled second moment: `∑ normW·(ww·N)² = ww²·∑ normW·N²`
  have hAvgNw2 : (∑ w ∈ P.selfLoopWalkSpace t,
        P.lazyNormWeight t w * (ww * P.lazyNcountOn t sigmaTilde σ w) ^ 2)
      = ww ^ 2 * (∑ w ∈ P.selfLoopWalkSpace t,
          P.lazyNormWeight t w * P.lazyNcountOn t sigmaTilde σ w ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  have hEN2' : (∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * (ww * P.lazyNcountOn t sigmaTilde σ w) ^ 2)
        ≤ (2 * c2) * Real.sqrt t * rho := by
    rw [hAvgNw2]
    refine le_trans (mul_le_mul_of_nonneg_left
      (P.selfLoop_avg_NsqOn_norm_le hd hd2 t sigmaTilde σ hZtot) (by positivity)) ?_
    calc ww ^ 2 * (2 * (P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t))
        = 2 * (ww ^ 2 * (P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t)) := by ring
      _ ≤ 2 * (c2 * Real.sqrt t * rho) := by linarith [hEN2]
      _ = (2 * c2) * Real.sqrt t * rho := by ring
  have hEN2pos' : 0 < ∑ w ∈ P.selfLoopWalkSpace t,
      P.lazyNormWeight t w * (ww * P.lazyNcountOn t sigmaTilde σ w) ^ 2 := by
    rw [hAvgNw2]
    exact mul_pos (pow_pos hww0 2)
      (P.selfLoop_NsqOn_norm_pos hd hd2 t sigmaTilde σ hZtot hENpos)
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have h2c2 : 0 < 2 * c2 := by positivity
  have henv :
      ((P.lazyMoveProb * c1) ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t) ≤
        (∑ w ∈ (P.selfLoopWalkSpace t).filter
            (fun w => 0 < ww * P.lazyNcountOn t sigmaTilde σ w), P.lazyNormWeight t w) :=
    amplification_envelope (P.selfLoopWalkSpace t) (P.lazyNormWeight t)
      (fun w => ww * P.lazyNcountOn t sigmaTilde σ w)
      (fun w _ => P.lazyNormWeight_nonneg t hd w)
      (fun w _ => mul_nonneg hww0.le (P.lazyNcountOn_nonneg t sigmaTilde σ w))
      (P.lazyMoveProb * c1) (2 * c2) (t : ℝ) base.UNSAT rho (mul_pos hp hc1) h2c2 ht
      base.UNSAT_nonneg hmin_le_rho hEN' hEN2pos' hEN2'
  have henv' :
      (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) * Real.sqrt t * min base.UNSAT (1 / t) ≤
        (∑ w ∈ (P.selfLoopWalkSpace t).filter
            (fun w => 0 < ww * P.lazyNcountOn t sigmaTilde σ w), P.lazyNormWeight t w) := by
    rw [show P.lazyMoveProb ^ 2 * c1 ^ 2 = (P.lazyMoveProb * c1) ^ 2 by ring]
    exact henv
  -- `{ww·N > 0} = {N > 0}` for `ww > 0`, so the rejection link applies unchanged.
  have hfilter : (P.selfLoopWalkSpace t).filter
        (fun w => 0 < ww * P.lazyNcountOn t sigmaTilde σ w)
      = (P.selfLoopWalkSpace t).filter (fun w => 0 < P.lazyNcountOn t sigmaTilde σ w) := by
    apply Finset.filter_congr
    intro w _
    exact mul_pos_iff_of_pos_left hww0
  have hrej :
      (∑ w ∈ (P.selfLoopWalkSpace t).filter
          (fun w => 0 < ww * P.lazyNcountOn t sigmaTilde σ w), P.lazyNormWeight t w)
        ≤ P.selfLoopUNSAT t := by
    rw [hfilter, P.selfLoop_normMassOn_pos_eq t sigmaTilde σ]
    exact P.prob_lazyNcountOn_pos_le_selfLoopUNSAT hd t sigmaTilde σ hmin hZtot
  exact le_trans henv' hrej

end PoweringData

end
end PCP.Dinur
