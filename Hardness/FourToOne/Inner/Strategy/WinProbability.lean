import Hardness.FourToOne.Inner.Strategy.PrivateAnswers
import Hardness.FourToOne.Inner.GoodTuples
import Games.General.EmbeddingValue
import Probability.FDist.Pi.Basic

set_option synthInstance.maxSize 4000

/-!
# The private Game2c strategy and the value of Game2c

Part of the inner-game soundness analysis (Section 6) of TR26-179, "On the Hardness of 4-to-1
Games with Perfect Completeness". Claim 6.58 (`prob_game2c_answers_accept_ge`) gives, on each
excellent Game2c question pair, a pair of independent randomized answers that is accepted with
probability at least `exp(-3C·q₀²·ℓ₁)`. A product distribution over complete answer tables
realizes these question-dependent answer laws, so their average acceptance probability is at
most the value of the game (`private_winProb_le_value`). Averaging Claim 6.58 over the excellent
event therefore bounds `val(Game2c)` from below by `exp(-3C·q₀²·ℓ₁)` times the probability of
that event, which by Claim 6.57 is at least the good mass minus two error terms. The file also
restates the middle-game upper bounds on `val(Game2c)` (Lemma 5.22) at the advice length used
by the inner game.

## Main results

* `private_winProb_le_value`: randomized question-dependent answers do not beat the game value.
* `game2c_value_ge_excellent_dInPlus`, `game2c_value_ge_good_dInPlus`: lower bounds on
  `val(Game2c)` in terms of the excellent and the good events under `D_in^+`.
* `value_game2c_le_sixteenth`, `value_game2c_le_pow`: Lemma 5.22 for this Game2c.
-/

namespace Hardness.FourToOne.Inner
open Boolean Grassmann UniqueGames.DKKMS Probability Games FourToOne.Outer FourToOne.Middle
open scoped BigOperators Classical
noncomputable section

/-- If each question `x` (resp. `y`) is answered by an independent sample of `κX x`
(resp. `κY y`), the acceptance probability averaged over the question law is at most the value
of the game. -/
theorem private_winProb_le_value {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (Gm : Game X Y A B) (κX : X → FDist A) (κY : Y → FDist B) :
    (∑ xy, (Gm.q.p xy : ℝ) *
      dinProb ((κX xy.1).prod (κY xy.2)) (fun a => Gm.accept xy.1 xy.2 a.1 a.2)) ≤
      Gm.value := by
  classical
  let K : LocalKernel X Y A B := (FDist.pi κX).prod (FDist.pi κY)
  have hpoint (xy : X × Y) :
      dinProb K (fun fg => Gm.accept xy.1 xy.2 (fg.1 xy.1) (fg.2 xy.2)) =
        dinProb ((κX xy.1).prod (κY xy.2)) (fun a => Gm.accept xy.1 xy.2 a.1 a.2) := by
    have hmap : K.map (fun fg => (fg.1 xy.1, fg.2 xy.2)) = (κX xy.1).prod (κY xy.2) := by
      refine (FDist.prod_map_pair (FDist.pi κX) (FDist.pi κY)
        (fun f => f xy.1) (fun g => g xy.2)).trans ?_
      rw [FDist.pi_map_coord, FDist.pi_map_coord]
    calc
      dinProb K (fun fg => Gm.accept xy.1 xy.2 (fg.1 xy.1) (fg.2 xy.2)) =
          dinProb (K.map (fun fg => (fg.1 xy.1, fg.2 xy.2)))
            (fun a => Gm.accept xy.1 xy.2 a.1 a.2) :=
        (dinProb_map K (fun fg => (fg.1 xy.1, fg.2 xy.2))
          (fun a => Gm.accept xy.1 xy.2 a.1 a.2)).symm
      _ = _ := by rw [hmap]
  have hid : Gm.localKernelWinProb K =
      ∑ xy, (Gm.q.p xy : ℝ) *
        dinProb ((κX xy.1).prod (κY xy.2)) (fun a => Gm.accept xy.1 xy.2 a.1 a.2) := by
    unfold Game.localKernelWinProb LocalKernel.output
    rw [FDist.prob_bind]
    apply Finset.sum_congr rfl
    intro xy _
    congr 1
    rw [FDist.prob_map_preimage]
    exact hpoint xy
  rw [← hid]
  exact Gm.localKernelWinProb_le_value K

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `val(Game2c) ≥ exp(-3C·q₀²·ℓ₁) · Pr[excellent]`, the probability taken over the Game2c
question law with advice parameter `s₁`; this averages Claim 6.58 over the excellent event.
The hypothesis `hrows` says that every defined row of Alice's table `F` restricts the strategy
`σ`'s answer and that this answer satisfies the SNR condition on the packet. -/
theorem game2c_value_ge_excellent_prob {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (proposed : BobChoice V P.k P.t)
    (hrows : ∀ y, F y ≠ none →
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2)) (s₁ : ℕ) :
    Real.exp (-(3 * C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) *
      dinProb (game2cQuestions H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P))
        (fun xy => IsExcellent3 P.ell₁ P.q₀ P.τ F
          (completeBobChoice P.ell₁ P.s P.q₀ G proposed) (xy.2.1, xy.2.2.2) (xy.1.1, xy.1.2.2)
            (sigmaAdv (critOne xy.2.2.1.1) s₁ xy.2.2.1.2)) ≤
      (game2c H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P)).value := by
  classical
  let μ := game2cQuestions H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P)
  let E (xy : BobQ2c V P.k P.t P.q₀ (advLength P.q₀ s₁) ×
      AliceQ2c H P.k P.t P.q₀ (advLength P.q₀ s₁)) :=
    IsExcellent3 P.ell₁ P.q₀ P.τ F (completeBobChoice P.ell₁ P.s P.q₀ G proposed)
      (xy.2.1, xy.2.2.2) (xy.1.1, xy.1.2.2) (sigmaAdv (critOne xy.2.2.1.1) s₁ xy.2.2.1.2)
  let ε := Real.exp (-(3 * C * (P.q₀ : ℝ) ^ 2 * P.ell₁))
  let success (xy : BobQ2c V P.k P.t P.q₀ (advLength P.q₀ s₁) ×
      AliceQ2c H P.k P.t P.q₀ (advLength P.q₀ s₁)) :=
    dinProb ((game2cBobAnswers P G proposed s₁ xy.1).prod (game2cAliceAnswers P F s₁ xy.2))
      (fun a => (game2c H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P)).accept
        xy.1 xy.2 a.1 a.2)
  have hpoint (xy) : (μ.p xy : ℝ) * (if E xy then ε else 0) ≤ (μ.p xy : ℝ) * success xy := by
    by_cases hs : μ.p xy = 0
    · simp only [hs, NNReal.coe_zero, zero_mul, le_refl]
    by_cases he : E xy
    · rw [ite_eq_left he]
      exact mul_le_mul_of_nonneg_left
        (prob_game2c_answers_accept_ge P σ F G proposed hrows s₁ xy.1 xy.2 hs he)
        (NNReal.coe_nonneg _)
    · rw [ite_eq_right he, mul_zero]
      exact mul_nonneg (NNReal.coe_nonneg _) (dinProb_nonneg _ _)
  have hsum := Finset.sum_le_sum (fun xy (_ : xy ∈ Finset.univ) => hpoint xy)
  have hleft : (∑ xy, (μ.p xy : ℝ) * (if E xy then ε else 0)) = ε * dinProb μ E := by
    rw [dinProb_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun xy _ => by split_ifs <;> ring
  rw [hleft] at hsum
  exact hsum.trans (private_winProb_le_value
    (game2c H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P))
    (game2cBobAnswers P G proposed s₁) (game2cAliceAnswers P F s₁))

/-- An event depending only on Alice's packet, Bob's packet and the subspace `Q` has the same
probability under `D_in^+` as under the Game2c question law with `s₁ = 2^(2ℓ₁-q₀)s`: forgetting
the two window coordinates and truncating the raw advice with `subAdvice` (Definition 6.16) maps
one law to the other. -/
theorem prob_dInPlus_packet_pin_eq_game2c {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (E : AlicePacket3 H P.k P.t → BobPacket3 V P.k P.t →
      Submodule F2 (PacketVec V P.k P.t) → Prop) :
    dinProb (dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos
      (betaNN P) (betaNN_le_one P))
      (fun z => E (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1) =
    let s₁ := 2 ^ (2 * P.ell₁ - P.q₀) * P.s
    dinProb (game2cQuestions H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P))
      (fun xy => E (xy.2.1, xy.2.2.2) (xy.1.1, xy.1.2.2)
        (sigmaAdv (critOne xy.2.2.1.1) s₁ xy.2.2.1.2)) := by
  classical
  dsimp only
  simp only [dInPlus, game2cQuestions, dinProb_bind, dinProb_map]
  apply Finset.sum_congr rfl
  intro Es _
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  have hmap := map_subAdvice_uniformAdvice (ι := VertexIndex V P.k)
    (ℓ := 2 * P.ell₁) (ℓ' := P.q₀) (q := advLength (2 * P.ell₁) P.s)
    (q' := advLength P.q₀ (2 ^ (2 * P.ell₁ - P.q₀) * P.s))
    w.1 w.2.2.1 P.q₀_le (advLength_sub_le P.q₀_le)
  rw [← hmap, dinProb_map]
  rfl

/-- `val(Game2c) ≥ exp(-3C·q₀²·ℓ₁) · Pr_{D_in^+}[excellent]`, at `s₁ = 2^(2ℓ₁-q₀)s`; this is
`game2c_value_ge_excellent_prob` transported to `D_in^+` (Notation 6.32), the law under which
Claim 6.57 measures the excellent event. -/
theorem game2c_value_ge_excellent_dInPlus {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (proposed : BobChoice V P.k P.t)
    (hrows : ∀ y, F y ≠ none →
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2)) :
    Real.exp (-(3 * C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) *
      dinProb (dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos
        (betaNN P) (betaNN_le_one P))
        (fun z => IsExcellent3 P.ell₁ P.q₀ P.τ F
          (completeBobChoice P.ell₁ P.s P.q₀ G proposed)
          (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1) ≤
      (game2c H P.k P.ell₂ P.t (2 ^ (2 * P.ell₁ - P.q₀) * P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  rw [prob_dInPlus_packet_pin_eq_game2c P
    (fun pa pb Q => IsExcellent3 P.ell₁ P.q₀ P.τ F
      (completeBobChoice P.ell₁ P.s P.q₀ G proposed) pa pb Q)]
  exact game2c_value_ge_excellent_prob P σ F G proposed hrows _

/-- `val(Game2c) ≥ exp(-3C·q₀²·ℓ₁) · (Pr_{D_in^+}[good] - E - exp(-k^{1/4}))`, where `E` is
`excellentCriticalIndexError P`. The two subtracted terms are the errors of Claim 6.57
(`prob_good_not_excellent_le`), so any lower bound on the good mass can be inserted. -/
theorem game2c_value_ge_good_dInPlus {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (proposed : BobChoice V P.k P.t)
    (hrows : ∀ y, F y ≠ none →
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2)) :
    Real.exp (-(3 * C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) *
      (dinProb (dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos
          (betaNN P) (betaNN_le_one P))
          (fun z => ∃ c : Fin P.t, IsGood3 P.ell₁ P.s P.q₀ c F G
            (completeBobChoice P.ell₁ P.s P.q₀ G proposed)
            (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1) -
        excellentCriticalIndexError P - Real.exp (-((P.k : ℝ)^((1 : ℝ)/4)))) ≤
      (game2c H P.k P.ell₂ P.t (2 ^ (2 * P.ell₁ - P.q₀) * P.s) P.q₀
        (betaNN P) (betaNN_le_one P)).value := by
  let μ := dInPlus H P.k P.ell₁ P.ell₂ P.t P.s P.q₀ P.q₀_le P.ell₁_pos
    (betaNN P) (betaNN_le_one P)
  let Good := fun z : DinSample H P.k P.t => ∃ c : Fin P.t,
    IsGood3 P.ell₁ P.s P.q₀ c F G (completeBobChoice P.ell₁ P.s P.q₀ G proposed)
      (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
  let Excellent := fun z : DinSample H P.k P.t =>
    IsExcellent3 P.ell₁ P.q₀ P.τ F (completeBobChoice P.ell₁ P.s P.q₀ G proposed)
      (alicePacket3 z.1) (bobPacket3 z.2.2) z.2.1
  have hbad := prob_good_not_excellent_le P P.q₀_le F G
    (completeBobChoice P.ell₁ P.s P.q₀ G proposed) μ rfl
  have hsplit := ProbAux.prob_split_and μ Good Excellent
  have hinter := dinProb_mono μ (E := fun z => Good z ∧ Excellent z)
    (F := Excellent) (fun _ h => h.2)
  have hmass : dinProb μ Good - excellentCriticalIndexError P -
      Real.exp (-((P.k : ℝ)^((1 : ℝ)/4))) ≤ dinProb μ Excellent := by
    linarith
  exact (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le).trans
    (game2c_value_ge_excellent_dInPlus P σ F G proposed hrows)

/-- The advice length `advLength q₀ s₁` at `s₁ = 2^(2ℓ₁-q₀)s` is at most `6ℓ₁·4^ℓ₁`, the advice
range allowed by the middle-game soundness theorems. -/
theorem criticalAdvLength_le {C : ℝ} (P : Condition39 C) :
    advLength P.q₀ (2^(2*P.ell₁-P.q₀)*P.s) ≤ 6*P.ell₁*4^P.ell₁ := by
  unfold advLength
  calc
    2 * (2 ^ (2 * P.ell₁ - P.q₀) * P.s) * (2 ^ P.q₀ - 1) ≤
        2 * (2 ^ (2 * P.ell₁ - P.q₀) * P.s) * 2 ^ P.q₀ :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 * P.s * (2 ^ (2 * P.ell₁ - P.q₀) * 2 ^ P.q₀) := by ring
    _ = 2 * (3 * P.ell₁) * 4 ^ P.ell₁ := by
      rw [← pow_add, Nat.sub_add_cancel P.q₀_le, P.s_eq, pow_mul]
      norm_num
    _ = 6 * P.ell₁ * 4 ^ P.ell₁ := by ring


/-- Lemma 5.22 at the advice parameter `s₁ = 2^(2ℓ₁-q₀)s` of the inner game: for `q₂ ≥ 840`,
without the Theorem 3.3 hypotheses, `val(Game2c) ≤ 2^{-q₂/16}`. -/
theorem value_game2c_le_sixteenth.{u} {C : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    (hq₂ : 840 ≤ P.q₂) [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game2c H P.k P.ell₂ P.t (2^(2*P.ell₁-P.q₀)*P.s) P.q₀
      (betaNN P) (betaNN_le_one P)).value ≤ (2 : ℝ)^(-(P.q₂ : ℝ)/16) := by
  rw [← value_game2b_eq_value_game2c]
  exact value_game2b_le_sixteenth P (criticalAdvLength_le P) P.q₀ hq₂ hHne hH

/-- **Lemma 5.22 at the advice parameter used in Lemma 6.31**: `val(Game2c) ≤ 2^{-q₂/4}`.
Proposition 6.28 uses `advLength q₀ s₁` with `s₁ = 2^(2ℓ₁-q₀)s`. This is larger than Table 1's
`P.q₁`, but at most `6ℓ₁·4^ℓ₁` (`criticalAdvLength_le`), the advice range of the middle-game
soundness theorem. The hypotheses are Theorem 3.3 at constant `C₃` and the dimension hypothesis
of Lemma 5.16. -/
theorem value_game2c_le_pow.{u} {C C₃ : ℝ} {V : Type u}
    [Fintype V] [LinearOrder V] (P : Condition39 C) {H : Hypergraph3 V}
    (hC₃ : 0 < C₃) (h₃₃ : Theorem33At.{u, u} C₃)
    (hell₂ : (P.q₂ : ℝ) + 8 + 2 * C₃ * (P.q₂ : ℝ) ^ 2 < (P.ell₂ : ℝ))
    [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (hHne : H.edges.Nonempty) (hH : NoCasePow H 4 P.r P.ε) :
    (game2c H P.k P.ell₂ P.t (2 ^ (2 * P.ell₁ - P.q₀) * P.s) P.q₀
      (betaNN P) (betaNN_le_one P)).value ≤ (2 : ℝ) ^ (-(P.q₂ : ℝ) / 4) := by
  have hq₁ := criticalAdvLength_le P
  rw [← value_game2b_eq_value_game2c]
  exact value_game2b_le_pow P hq₁ P.q₀ hC₃ h₃₃ hell₂ hHne hH


end
end Hardness.FourToOne.Inner
