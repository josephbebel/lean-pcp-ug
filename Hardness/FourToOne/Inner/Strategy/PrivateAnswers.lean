import Hardness.FourToOne.Inner.Strategy.Selection
import Hardness.FourToOne.Inner.Strategy.Extensions

set_option synthInstance.maxSize 4000

/-!
# Claim 6.58: the randomized strategy for Game2c

The strategy in the proof of Claim 6.58 of TR26-179 ("On the Hardness of 4-to-1 Games with
Perfect Completeness"), and its success bound. Alice, on her packet `(ℰ, 𝒰)` and the advice
subspace `Q`, samples a subspace `Q' ≤ Q` of codimension at most one and a pair `(f_A, W_A)` of
`LIST_{Q'}^τ` of her table (`intrinsicListSelection`), then extends `f_A` uniformly to `𝒱(ℰ)`.
Bob takes the pair `(f_B, W_B)` that his completed choice assigns to `(ℰ', 𝒰', Q)` and extends
`f_B` uniformly to `𝒱(ℰ')`. The two draws are independent.

On every excellent question pair in the support of the Game2c question distribution, the
encoded answers are accepted with probability at least `exp(-3C q₀² ℓ₁)`
(`prob_game2c_answers_accept_ge`).
-/

namespace Hardness.FourToOne.Inner
open Boolean Grassmann UniqueGames.DKKMS Probability Games FourToOne.Outer FourToOne.Middle
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Alice's answer distribution on her packet `pa` given the advice subspace `Q`: draw `(Q', p)`
from `intrinsicListSelection`, then extend `p.g` uniformly from `p.W` to a functional on
`𝒱(ℰ)`. -/
def alicePrivateLinearAnswers {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    (F : AliceTable3 H P.k P.t) (pa : AlicePacket3 H P.k P.t)
    (Q : Submodule F2 (PacketVec V P.k P.t)) :
    FDist (alicePacketSpace pa →ₗ[F2] F2) :=
  (intrinsicListSelection P F pa Q).bind fun z => uniformExtension z.2.W z.2.g

/-- Bob's answer distribution on his packet `pb` given the advice subspace `Q`: if
`completeBobChoice` assigns him a pair `(f, W)`, extend `f` uniformly from `W` to a functional
on `𝒱(ℰ')`; otherwise answer `0`. -/
def bobPrivateLinearAnswers {C : ℝ} (P : Condition39 C)
    (G : BobTable3 V P.k P.t) (proposed : BobChoice V P.k P.t)
    (pb : BobPacket3 V P.k P.t) (Q : Submodule F2 (PacketVec V P.k P.t)) :
    FDist (bobPacketSpace pb →ₗ[F2] F2) :=
  match completeBobChoice P.ell₁ P.s P.q₀ G proposed pb Q with
  | none => FDist.pure 0
  | some (f, W) => uniformExtension (Submodule.comap (bobPacketSpace pb).subtype W)
      ((f.comp (bobPacketSpace pb).subtype).domRestrict
        (Submodule.comap (bobPacketSpace pb).subtype W))

/-- Claim 6.58 for one question pair. Let `F` be an Alice-table whose non-nil entries are
restrictions of the strategy's SNR-satisfying Alice answers, `𝒱(ℰ') ≤ 𝒱(ℰ)`, and `Q ≤ 𝒱(ℰ)` with
`dim Q ≤ q₀`. If the tuple is excellent, the independent answers of
`alicePrivateLinearAnswers` and `bobPrivateLinearAnswers`, in coefficient encoding, are accepted
by the Game2c verifier with probability at least `exp(-3C q₀² ℓ₁)`. The proof multiplies the
selection bound `2^{-q₀}·exp(-C q₀² ℓ₁)` (`prob_intrinsicListSelection_dominates_ge`) by the
extension bound `2^{-3q₀}` (`prob_pruned_extension_answers_accept_ge`). -/
theorem prob_private_answers_accept_ge {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (proposed : BobChoice V P.k P.t)
    (hrows : ∀ y, F y ≠ none →
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2))
    (pa : AlicePacket3 H P.k P.t) (pb : BobPacket3 V P.k P.t)
    (hBA : bobPacketSpace pb ≤ alicePacketSpace pa)
    (Q : Submodule F2 (PacketVec V P.k P.t)) (hQA : Q ≤ alicePacketSpace pa)
    (hQ : Module.finrank F2 Q ≤ P.q₀)
    (hexc : IsExcellent3 P.ell₁ P.q₀ P.τ F
      (completeBobChoice P.ell₁ P.s P.q₀ G proposed) pa pb Q)
    (s₁ : ℕ) (c : Fin P.t)
    (adv : MixedAdvice (VertexIndex V P.k) P.t P.q₀ (advLength P.q₀ s₁)) :
    Real.exp (-(3 * C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) ≤
      dinProb (((alicePrivateLinearAnswers P F pa Q).prod
        (bobPrivateLinearAnswers P G proposed pb Q)).map
          (fun z => (coeffVec (extendFun z.2), coeffVec (extendFun z.1))))
        (fun z => (game2c H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P)).accept
          (pb.1,(c,adv),pb.2) (pa.1,(c,adv),pa.2) z.1 z.2) := by
  classical
  have hans : ∃ c, AnswerableBob P.ell₁ P.s P.q₀ c G pb Q := by
    by_contra hn
    have hnil := (completeBobChoice_eq_none_iff P.ell₁ P.s P.q₀ G proposed pb Q).2 hn
    obtain ⟨f, W, hentry, _⟩ := hexc
    rw [hnil] at hentry
    cases hentry
  obtain ⟨cb, fB, WB, hentry, hvalid⟩ :=
    completeBobChoice_spec P.ell₁ P.s P.q₀ G proposed pb Q hans
  let A := alicePacketSpace pa
  let B := bobPacketSpace pb
  let BW := Submodule.comap B.subtype WB
  let bf := (fB.comp B.subtype).domRestrict BW
  let μS := intrinsicListSelection P F pa Q
  let μB := bobPrivateLinearAnswers P G proposed pb Q
  have hbob : μB = uniformExtension BW bf := by
    simp only [μB, bobPrivateLinearAnswers, hentry]
    rfl
  let E (z : PacketVec V P.k P.t × PacketVec V P.k P.t) :=
    (game2c H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P)).accept
      (pb.1,(c,adv),pb.2) (pa.1,(c,adv),pa.2) z.1 z.2
  let D (z : Submodule F2 (PacketVec V P.k P.t) × Pair A) :=
    z.2 ∈ LIST P.ell₁ (2 * P.q₀) P.τ (Submodule.comap A.subtype z.1)
      (aliceIntrinsicRow P.ell₁ F pa) ∧
    WB ≤ liftSub A z.2.W ∧
    ∀ x : z.2.W, ((x : A) : PacketVec V P.k P.t) ∈ WB →
      z.2.g x = fB ((x : A) : PacketVec V P.k P.t)
  let κ (z : Submodule F2 (PacketVec V P.k P.t) × Pair A) :=
    ((uniformExtension z.2.W z.2.g).prod μB).map
      (fun z => (coeffVec (extendFun z.2), coeffVec (extendFun z.1)))
  have hsel : ((2 : ℝ) ^ P.q₀)⁻¹ * Real.exp (-(C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) ≤
      dinProb μS D := prob_intrinsicListSelection_dominates_ge P F
        (completeBobChoice P.ell₁ P.s P.q₀ G proposed) pa pb Q hQ fB WB hentry hexc
  have hpoint (z : Submodule F2 (PacketVec V P.k P.t) × Pair A) :
      (μS.p z : ℝ) * (if D z then ((2 : ℝ) ^ (3 * P.q₀))⁻¹ else 0) ≤
        (μS.p z : ℝ) * dinProb (κ z) E := by
    by_cases hz : μS.p z = 0
    · simp only [hz, NNReal.coe_zero, zero_mul, le_refl]
    have hpin : z.1 ≤ Q := by
      change (intrinsicListSelection P F pa Q).p z ≠ 0 at hz
      unfold intrinsicListSelection at hz
      obtain ⟨i, _, hz⟩ := exists_of_bind_p_ne_zero hz
      obtain ⟨p, _, heq⟩ := exists_of_map_p_ne_zero hz
      rw [← heq]
      exact i.property.1
    by_cases hd : D z
    · rw [ite_eq_left hd]
      apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
      dsimp only [κ]
      rw [hbob]
      exact prob_pruned_extension_answers_accept_ge P σ F pa hrows z.1
        (hpin.trans hQA) ((Submodule.finrank_mono hpin).trans hQ) z.2 hd.1
        pb hBA fB WB hvalid.2.2.1 hvalid.2.2.2.1 hd.2.1 hd.2.2 s₁ c adv
    · rw [ite_eq_right hd, mul_zero]
      exact mul_nonneg (NNReal.coe_nonneg _) (dinProb_nonneg _ _)
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpoint z)
  have hleft : (∑ z, (μS.p z : ℝ) * (if D z then ((2 : ℝ) ^ (3 * P.q₀))⁻¹ else 0)) =
      ((2 : ℝ) ^ (3 * P.q₀))⁻¹ * dinProb μS D := by
    rw [dinProb_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  have htotal : dinProb (((alicePrivateLinearAnswers P F pa Q).prod μB).map
      (fun z => (coeffVec (extendFun z.2), coeffVec (extendFun z.1)))) E =
        ∑ z, (μS.p z : ℝ) * dinProb (κ z) E := by
    rw [dinProb_map]
    unfold alicePrivateLinearAnswers
    rw [FDist.prod, FDist.bind_bind, dinProb_bind]
    exact Finset.sum_congr rfl fun z _ => by
      dsimp only [κ]
      rw [dinProb_map]
      rfl
  rw [hleft, ← htotal] at hsum
  have hraw := (mul_le_mul_of_nonneg_left hsel
    (by positivity : 0 ≤ ((2 : ℝ) ^ (3 * P.q₀))⁻¹)).trans hsum
  let M : ℝ := C * (P.q₀ : ℝ) ^ 2 * P.ell₁
  have hq1 : (1 : ℝ) ≤ P.q₀ := by exact_mod_cast P.q₀_pos
  have hell1 : (1 : ℝ) ≤ P.ell₁ := by exact_mod_cast P.ell₁_pos
  have hqpow : (P.q₀ : ℝ) ≤ (P.q₀ : ℝ) ^ 2 := by nlinarith
  have hMq : 40 * (P.q₀ : ℝ) ≤ M := by
    have hfirst : 40 * (P.q₀ : ℝ) ≤ C * (P.q₀ : ℝ) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right P.hC (sq_nonneg (P.q₀ : ℝ))
      nlinarith
    have hsecond := mul_le_mul_of_nonneg_left hell1
      (mul_nonneg P.C_pos.le (sq_nonneg (P.q₀ : ℝ)))
    dsimp [M]
    nlinarith
  have hpow : (2 : ℝ) ^ (4 * P.q₀) ≤ Real.exp (2 * M) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9]
  have hpin : Real.exp (-(2 * M)) ≤ ((2 : ℝ) ^ (4 * P.q₀))⁻¹ := by
    simpa only [one_div] using exp_neg_le_one_div (by positivity) hpow
  have hproduct : ((2 : ℝ) ^ (3 * P.q₀))⁻¹ * ((2 : ℝ) ^ P.q₀)⁻¹ =
      ((2 : ℝ) ^ (4 * P.q₀))⁻¹ := by
    rw [← mul_inv, ← pow_add]
    congr 2
    omega
  apply le_trans ?_ hraw
  calc
    Real.exp (-(3 * C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) =
        Real.exp (-(2 * M)) * Real.exp (-M) := by
      rw [← Real.exp_add]
      dsimp [M]
      congr 1
      ring
    _ ≤ ((2 : ℝ) ^ (4 * P.q₀))⁻¹ * Real.exp (-M) :=
      mul_le_mul_of_nonneg_right hpin (Real.exp_pos _).le
    _ = ((2 : ℝ) ^ (3 * P.q₀))⁻¹ *
        (((2 : ℝ) ^ P.q₀)⁻¹ * Real.exp (-(C * (P.q₀ : ℝ) ^ 2 * P.ell₁))) := by
      rw [← mul_assoc, hproduct]

/-- Alice's encoded Game2c answer distribution: `alicePrivateLinearAnswers` on her packet and the
advice subspace `σ(𝒜_{[q₀]})` read from her question, mapped to coefficient vectors. It depends
only on Alice's question. -/
def game2cAliceAnswers {C : ℝ} (P : Condition39 C) {H : Hypergraph3 V}
    (F : AliceTable3 H P.k P.t) (s₁ : ℕ)
    (y : AliceQ2c H P.k P.t P.q₀ (advLength P.q₀ s₁)) : FDist (PacketVec V P.k P.t) :=
  (alicePrivateLinearAnswers P F (y.1, y.2.2)
    (sigmaAdv (critOne y.2.1.1) s₁ y.2.1.2)).map (fun a => coeffVec (extendFun a))

/-- Bob's encoded Game2c answer distribution: `bobPrivateLinearAnswers` on his packet and the
advice subspace `σ(𝒜_{[q₀]})` read from his question, mapped to coefficient vectors. It depends
only on Bob's question. -/
def game2cBobAnswers {C : ℝ} (P : Condition39 C)
    (G : BobTable3 V P.k P.t) (proposed : BobChoice V P.k P.t) (s₁ : ℕ)
    (x : BobQ2c V P.k P.t P.q₀ (advLength P.q₀ s₁)) : FDist (PacketVec V P.k P.t) :=
  (bobPrivateLinearAnswers P G proposed (x.1, x.2.2)
    (sigmaAdv (critOne x.2.1.1) s₁ x.2.1.2)).map (fun b => coeffVec (extendFun b))

/-- Claim 6.58 of TR26-179: on every question pair `(x, y)` in the support of the Game2c question
distribution whose tuple is excellent, the answer distributions `game2cBobAnswers` and
`game2cAliceAnswers` are accepted with probability at least `exp(-3C q₀² ℓ₁)`. The inclusion
`𝒱(ℰ') ≤ 𝒱(ℰ)` and the bound `dim Q ≤ q₀` are read off the support of the question
distribution. -/
theorem prob_game2c_answers_accept_ge {C : ℝ} (P : Condition39 C)
    {H : Hypergraph3 V} [NeZero P.t] [Nonempty (EdgeChoice H P.k)]
    (σ : Strategy (BobQ3 V P.k P.t) (AliceQ3 H P.k P.t)
      (PacketVec V P.k P.t) (PacketVec V P.k P.t))
    (F : AliceTable3 H P.k P.t) (G : BobTable3 V P.k P.t)
    (proposed : BobChoice V P.k P.t)
    (hrows : ∀ y, F y ≠ none →
      SNRSatisfying (packetOf y.1 y.2.1)
        ((funOfCoeff (σ.2 (foldAlice y))).domRestrict (packetOf y.1 y.2.1).packetN) ∧
      F y = some ((funOfCoeff (σ.2 (foldAlice y))).domRestrict y.2.2))
    (s₁ : ℕ) (x : BobQ2c V P.k P.t P.q₀ (advLength P.q₀ s₁))
    (y : AliceQ2c H P.k P.t P.q₀ (advLength P.q₀ s₁))
    (hsupport : (game2cQuestions H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P)).p
      (x, y) ≠ 0)
    (hexc : IsExcellent3 P.ell₁ P.q₀ P.τ F
      (completeBobChoice P.ell₁ P.s P.q₀ G proposed) (y.1, y.2.2) (x.1, x.2.2)
        (sigmaAdv (critOne y.2.1.1) s₁ y.2.1.2)) :
    Real.exp (-(3 * C * (P.q₀ : ℝ) ^ 2 * P.ell₁)) ≤
      dinProb ((game2cBobAnswers P G proposed s₁ x).prod
        (game2cAliceAnswers P F s₁ y))
        (fun a => (game2c H P.k P.ell₂ P.t s₁ P.q₀ (betaNN P) (betaNN_le_one P)).accept
          x y a.1 a.2) := by
  classical
  unfold game2cQuestions at hsupport
  obtain ⟨Es, _, hsupport⟩ := exists_of_bind_p_ne_zero hsupport
  obtain ⟨w, hw, hsupport⟩ := exists_of_bind_p_ne_zero hsupport
  obtain ⟨adv, hA, heq⟩ := exists_of_map_p_ne_zero hsupport
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hsets : ∀ j, w.2.2.1 j ⊆ (tripledOf (Es j)).carrier := by
    rw [innerJoint] at hw
    obtain ⟨cm, hcm, hw⟩ := exists_of_bind_p_ne_zero hw
    obtain ⟨a, _, hweq⟩ := exists_of_map_p_ne_zero hw
    rw [FDist.prod_apply] at hcm
    have hm := (mul_ne_zero_iff.1 hcm).2
    intro j
    rw [← hweq]
    change (if j = cm.1 then (cm.2 j).1 else (tripledOf (Es j)).carrier) ⊆ _
    split_ifs with hj
    · exact (sub_le_coordSubspace_of_midJoint (tripledOf (Es j))
        (betaNN_le_one P) (ne_zero_of_pi_p_ne_zero hm j)).1
    · exact Finset.Subset.refl _
  have hcrit : CriticalPacketSets w.1 (fun j => (tripledOf (Es j)).carrier) w.2.2.1 :=
    ⟨hsets, (support_innerJoint (fun j => tripledOf (Es j)) (betaNN_le_one P) P.ell₂ hw).1⟩
  have hBA : bobPacketSpace (w.2.2.1, w.2.2.2) ≤ alicePacketSpace (Es, w.2.1) :=
    hcrit.packetSpace_le
  have hadv : IsAdvice (critOne w.1) w.2.2.1 adv := by
    by_contra hn
    apply hA
    change (if adv ∈ adviceFinset (critOne w.1) w.2.2.1 then _ else 0) = 0
    exact ite_eq_right (fun hm => hn (mem_adviceFinset.mp hm))
  have hQA : sigmaAdv (critOne w.1) s₁ adv ≤ alicePacketSpace (Es, w.2.1) :=
    (sigmaAdv_le_packetSpace hadv).trans hBA
  have hQ : Module.finrank F2 (sigmaAdv (critOne w.1) s₁ adv) ≤ P.q₀ := by
    calc
      Module.finrank F2 (sigmaAdv (critOne w.1) s₁ adv) ≤
          Module.finrank F2 (F2Vec (Fin P.q₀)) := LinearMap.finrank_range_le _
      _ = P.q₀ := by simp [F2Vec]
  have h := prob_private_answers_accept_ge P σ F G proposed hrows
    (Es, w.2.1) (w.2.2.1, w.2.2.2) hBA (sigmaAdv (critOne w.1) s₁ adv) hQA hQ
    hexc s₁ w.1 adv
  refine h.trans_eq ?_
  congr 1
  rw [map_prod_swap]
  dsimp only
  exact FDist.prod_map_pair _ _ (fun b => coeffVec (extendFun b)) (fun a => coeffVec (extendFun a))

end
end Hardness.FourToOne.Inner
