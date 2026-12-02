import PCP.MRLowDegree.Section6.Geometry
import PCP.MRLowDegree.SpacePoint.Decoding.Acceptance
import PCP.LDT.PatchedWord
import Probability.Events.ProductConditioning
import Codes.ReedMuller.LowDegreeExtractionAt

/-!
# The raw explanation estimate of Lemma 6.1 of Moshkovitz–Raz

This file proves the raw full-explanation estimate of Lemma 6.1 of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*, used in the step Claim 1 `→` Claim 2
of Lemma 9.1, for the fixed-core plane-point test: the plane-point test built from a space-point
oracle `A` at a fixed parameter `c : PlanePointFixedCore F`. The estimate says that with
probability at least `1 - δ`, `δ = (8m-14)θ_m`, the test rejects or the sampled plane is explained
by a candidate of the canonical raw list (the polynomials of degree at most `2(m-1)d0` that agree
with the point word `B` on at least a `θ_m` fraction of points).

The proof has a finite part and two geometric ingredients. The finite part:

* if the estimate fails, the accepted samples with an unexplained plane have probability above
  `δ`; removing those whose base point is explained leaves accepted samples with an unexplained
  point of probability above `δ - ε₀` (`reject_or_plane_explained_ge_of_point_obstructions`);
* the canonical raw list contains every heavy polynomial of degree at most `2(m-1)d0` and has the
  Plotkin size bound `|list| ≤ 2/θ_m`.

The geometric ingredients:

* the Schwartz–Zippel leak: accepted samples whose base point is explained by a candidate but
  whose plane is not have probability at most `ε₀ = sqrt(2(m-1)d0/|F|)` on nondegenerate samples,
  plus `|list|` times the probability `plowDimSection6FixedCoreDegenerateLoss` of a degenerate
  sample;
* the patched word: Claim 1, applied to the word `B` patched on explained points
  (`ppcptoPatchedWord` with `plowDimSection6PatchingPolynomial`), bounds the accepted samples
  with an unexplained point by `δ - ε₀`, since otherwise it would produce a heavy polynomial
  outside the canonical list.

The Schwartz–Zippel leak is proved by writing the nondegenerate samples as a fiber times a point
of `F²` (`PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient`) and applying bivariate
Schwartz–Zippel on each fiber. No such decomposition exists over all samples
(`not_nonempty_plowDimSection6FixedCoreAffinePlaneFiberQuotient`), which is why the degenerate
samples are charged separately.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9


open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller

noncomputable section

section FiniteBookkeeping

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/--
If the Lemma 6.1 full-explanation event `¬ Accept ∨ Explained` has probability
less than `1 - δ`, then accepted unexplained samples have mass greater than
`δ`.
-/
theorem eventProb_accept_not_explained_gt_of_reject_or_explained_lt
    (Accept Explained : Ω → Prop) {δ : ℝ}
    (hFull_lt :
      eventProb (fun ω : Ω => ¬ Accept ω ∨ Explained ω) < 1 - δ) :
    δ < eventProb (fun ω : Ω => Accept ω ∧ ¬ Explained ω) := by
  classical
  let Good : Ω → Prop := fun ω => ¬ Accept ω ∨ Explained ω
  have hnot :
      eventProb (fun ω : Ω => ¬ Good ω) = 1 - eventProb Good :=
    eventProb_not_eq_one_sub Good
  have hnot_eq :
      (fun ω : Ω => ¬ Good ω) = fun ω : Ω => Accept ω ∧ ¬ Explained ω := by
    funext ω
    by_cases hA : Accept ω <;> by_cases hE : Explained ω <;>
      simp [Good, hA, hE]
  rw [hnot_eq] at hnot
  rw [hnot]
  linarith

omit [Nonempty Ω] in
/--
If accepted unexplained planes have mass greater than `δ`, while accepted
point-explained but plane-unexplained samples have mass at most `ε`, then
accepted point-unexplained samples have mass greater than `δ - ε`.
-/
theorem eventProb_accept_not_point_gt_of_accept_not_plane_gt
    (Accept PointExplained PlaneExplained : Ω → Prop) {δ ε : ℝ}
    (hPlane : δ < eventProb (fun ω : Ω => Accept ω ∧ ¬ PlaneExplained ω))
    (hPointLeak :
      eventProb (fun ω : Ω =>
        Accept ω ∧ PointExplained ω ∧ ¬ PlaneExplained ω) ≤ ε) :
    δ - ε < eventProb (fun ω : Ω => Accept ω ∧ ¬ PointExplained ω) := by
  classical
  let Ideal : Ω → Prop := fun ω => Accept ω ∧ ¬ PlaneExplained ω
  let Actual : Ω → Prop := fun ω => Accept ω ∧ ¬ PointExplained ω
  let Bad : Ω → Prop := fun ω => Accept ω ∧ PointExplained ω ∧ ¬ PlaneExplained ω
  have hcover : ∀ ω : Ω, Ideal ω → Actual ω ∨ Bad ω := by
    intro ω hω
    by_cases hPoint : PointExplained ω
    · exact Or.inr ⟨hω.1, hPoint, hω.2⟩
    · exact Or.inl ⟨hω.1, hPoint⟩
  have hmain : eventProb Ideal - eventProb Bad ≤ eventProb Actual :=
    eventProb_ge_sub_of_event_imp_or hcover
  have hstrict : δ - ε < eventProb Ideal - eventProb Bad := by
    dsimp [Ideal, Bad] at hPlane hPointLeak ⊢
    linarith
  exact hstrict.trans_le (by simpa [Actual] using hmain)

/--
Finite step of Lemma 6.1. If the accepted samples whose point is explained but whose plane is not
have probability at most `pointLoss`, and the accepted samples whose point is unexplained have
probability at most `rawLoss - pointLoss`, then with probability at least `1 - rawLoss` the test
rejects or the plane is explained.
-/
theorem reject_or_plane_explained_ge_of_point_obstructions
    (Accept PointExplained PlaneExplained : Ω → Prop) {rawLoss pointLoss : ℝ}
    (hPointLeak :
      eventProb (fun ω : Ω =>
        Accept ω ∧ PointExplained ω ∧ ¬ PlaneExplained ω) ≤ pointLoss)
    (hPointUnexplained :
      eventProb (fun ω : Ω => Accept ω ∧ ¬ PointExplained ω) ≤
        rawLoss - pointLoss) :
    1 - rawLoss ≤ eventProb (fun ω : Ω => ¬ Accept ω ∨ PlaneExplained ω) := by
  classical
  by_contra hnot
  have hFull_lt :
      eventProb (fun ω : Ω => ¬ Accept ω ∨ PlaneExplained ω) < 1 - rawLoss :=
    not_le.mp hnot
  have hPlane :
      rawLoss < eventProb (fun ω : Ω => Accept ω ∧ ¬ PlaneExplained ω) :=
    eventProb_accept_not_explained_gt_of_reject_or_explained_lt
      Accept PlaneExplained hFull_lt
  have hPoint :
      rawLoss - pointLoss <
        eventProb (fun ω : Ω => Accept ω ∧ ¬ PointExplained ω) :=
    eventProb_accept_not_point_gt_of_accept_not_plane_gt
      Accept PointExplained PlaneExplained hPlane hPointLeak
  linarith

omit [Nonempty Ω] in
/--
For predicates `Q` and `E`, the probability of `E ∧ Q` is at most the probability of `E` under the
uniform distribution on the subtype `{ω // Q ω}`.
-/
theorem eventProb_event_and_subtype_le
    (Q E : Ω → Prop) [DecidablePred Q] :
    eventProb (fun ω : Ω => E ω ∧ Q ω) ≤
      eventProb (fun ω : {ω : Ω // Q ω} => E ω.1) := by
  classical
  by_cases hnonempty : Nonempty {ω : Ω // Q ω}
  · let e :
        {ω : Ω // E ω ∧ Q ω} ≃ {ω : {ω : Ω // Q ω} // E ω.1} :=
      { toFun := fun ω => ⟨⟨ω.1, ω.2.2⟩, ω.2.1⟩
        invFun := fun ω => ⟨ω.1.1, ⟨ω.2, ω.1.2⟩⟩
        left_inv := by
          intro ω
          cases ω
          rfl
        right_inv := by
          intro ω
          cases ω
          rfl }
    have hnum :
        (@Finset.filter Ω (fun ω : Ω => E ω ∧ Q ω)
            (Classical.decPred _) Finset.univ).card =
          (@Finset.filter {ω : Ω // Q ω}
            (fun ω : {ω : Ω // Q ω} => E ω.1)
            (Classical.decPred _) Finset.univ).card := by
      have hleft :
          (@Finset.filter Ω (fun ω : Ω => E ω ∧ Q ω)
              (Classical.decPred _) Finset.univ).card =
            Fintype.card {ω : Ω // E ω ∧ Q ω} := by
        rw [@Fintype.card_subtype Ω _ (fun ω : Ω => E ω ∧ Q ω)
          _ (Classical.decPred _)]
      have hright :
          (@Finset.filter {ω : Ω // Q ω}
              (fun ω : {ω : Ω // Q ω} => E ω.1)
              (Classical.decPred _) Finset.univ).card =
            Fintype.card {ω : {ω : Ω // Q ω} // E ω.1} := by
        rw [@Fintype.card_subtype {ω : Ω // Q ω} _
          (fun ω : {ω : Ω // Q ω} => E ω.1) _ (Classical.decPred _)]
      rw [hleft, hright]
      exact Fintype.card_congr e
    let qEmbedding : {ω : Ω // Q ω} ↪ Ω :=
      { toFun := fun ω => ω.1
        inj' := fun _ω _ω' hω => Subtype.ext hω }
    have hden_nat : Fintype.card {ω : Ω // Q ω} ≤ Fintype.card Ω :=
      Fintype.card_le_of_embedding qEmbedding
    have hden : (Fintype.card {ω : Ω // Q ω} : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast hden_nat
    have hq_pos : 0 < (Fintype.card {ω : Ω // Q ω} : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr hnonempty :
        0 < Fintype.card {ω : Ω // Q ω})
    have hnum_real :
        ((@Finset.filter Ω (fun ω : Ω => E ω ∧ Q ω)
            (Classical.decPred _) Finset.univ).card : ℝ) =
          ((@Finset.filter {ω : Ω // Q ω}
            (fun ω : {ω : Ω // Q ω} => E ω.1)
            (Classical.decPred _) Finset.univ).card : ℝ) := by
      exact_mod_cast hnum
    rw [eventProb_eq_filter_card_div, eventProb_eq_filter_card_div]
    have hle :=
      div_le_div_of_nonneg_left
        (show 0 ≤ ((@Finset.filter Ω (fun ω : Ω => E ω ∧ Q ω)
          (Classical.decPred _) Finset.univ).card : ℝ) by positivity)
        hq_pos hden
    convert hle.trans_eq (congrArg
      (fun x : ℝ => x / (Fintype.card {ω : Ω // Q ω} : ℝ))
      hnum_real) using 1
  · have hfalse :
        (fun ω : Ω => E ω ∧ Q ω) = fun _ω : Ω => False := by
      funext ω
      apply propext
      constructor
      · intro hω
        exact False.elim (hnonempty ⟨ω, hω.2⟩)
      · intro hω
        cases hω
    rw [hfalse, eventProb_false]
    exact eventProb_nonneg _

end FiniteBookkeeping

section FixedCore

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/-- The Claim 1 `→` Claim 2 raw Lemma 6.1 loss `δ = (8m - 14)θ_m`. -/
def plowDimSection6Claim1RawLoss
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  (8 * (m : ℝ) - 14) * mrLemma9DimensionTheta K F m d0

/-- The Schwartz--Zippel leak `ε₀ = sqrt(2(m-1)d/|F|)` in Lemma 6.1. -/
def plowDimSection6SzipLoss
    (F : Type*) [Fintype F] (m d0 : ℕ) : ℝ :=
  Real.sqrt (2 * ((m - 1 : ℕ) : ℝ) *
    ((d0 : ℝ) / (Fintype.card F : ℝ)))

/-- The per-candidate Schwartz--Zippel collision rate `2(m-1)d/|F|`. -/
def plowDimSection6CandidateSzipCollision
    (F : Type*) [Fintype F] (m d0 : ℕ) : ℝ :=
  2 * ((m - 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))

/-- The Plotkin pruning loss obtained from `|Raw| ≤ 2 / θ_m`. -/
def plowDimSection6PlotkinPruneLoss
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  (2 / mrLemma9DimensionTheta K F m d0) *
    mrLemma9RestrictionThreshold K F m d0

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The Section 6 Plotkin pruning loss is at most one theta. -/
theorem plowDimSection6PlotkinPruneLoss_le_theta
    (K F : Type*) [Field K] [Fintype K] [Fintype F] (m d0 : ℕ)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    plowDimSection6PlotkinPruneLoss K F m d0 ≤
      mrLemma9DimensionTheta K F m d0 := by
  let theta := mrLemma9DimensionTheta K F m d0
  have htheta_pos : 0 < theta := by
    dsimp [theta]
    exact mrLemma9DimensionTheta_pos K F m d0
  have hthreshold :
      mrLemma9RestrictionThreshold K F m d0 ≤ theta ^ (2 : ℕ) / 2 := by
    dsimp [theta]
    exact mrLemma9RestrictionThreshold_le_half_theta_sq K F m d0 htheta_le_four
  have hfactor_nonneg : 0 ≤ 2 / theta := by positivity
  calc
    plowDimSection6PlotkinPruneLoss K F m d0
        = (2 / theta) * mrLemma9RestrictionThreshold K F m d0 := by
          simp [plowDimSection6PlotkinPruneLoss, theta]
    _ ≤ (2 / theta) * (theta ^ (2 : ℕ) / 2) :=
          mul_le_mul_of_nonneg_left hthreshold hfactor_nonneg
    _ = theta := by
          field_simp [htheta_pos.ne']

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- For `θ_m ≤ 4`, the raw loss `(8m-14)θ_m` plus the Plotkin pruning loss is at most
`mrLemma9Section6ResidualLoss`. -/
theorem plowDimSection6_total_loss_le_paper
    (K F : Type*) [Field K] [Fintype K] [Fintype F] (m d0 : ℕ)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    plowDimSection6Claim1RawLoss K F m d0 +
        plowDimSection6PlotkinPruneLoss K F m d0 ≤
      mrLemma9Section6ResidualLoss K F m d0 := by
  have hprune :
      plowDimSection6PlotkinPruneLoss K F m d0 ≤
        mrLemma9DimensionTheta K F m d0 :=
    plowDimSection6PlotkinPruneLoss_le_theta K F m d0 htheta_le_four
  unfold plowDimSection6Claim1RawLoss mrLemma9Section6ResidualLoss
  nlinarith

/--
For `θ_m ≤ 4`, the numerical gap of Lemma 6.1:
`θ_m ≤ ((δ - ε₀) - (8m-16)θ_m) - ε₀` with `δ = (8m-14)θ_m`.
-/
theorem plowDimSection6_claim1_rawLoss_gap
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    mrLemma9DimensionTheta K F m d0 ≤
      ((plowDimSection6Claim1RawLoss K F m d0 -
            plowDimSection6SzipLoss F m d0) -
          (8 * (m : ℝ) - 16) * mrLemma9DimensionTheta K F m d0) -
        plowDimSection6SzipLoss F m d0 := by
  simpa [plowDimSection6Claim1RawLoss, plowDimSection6SzipLoss] using
    claimOne_to_claimTwo_mrLemma9Theta_gap_lower_bound_of_le_four
      K F m d0 htheta_le_four

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- For `θ_m ≤ 4`, twice the Schwartz–Zippel leak is at most `θ_m`: `2ε₀ ≤ θ_m`. -/
theorem two_mul_plowDimSection6SzipLoss_le_mrLemma9DimensionTheta
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    2 * plowDimSection6SzipLoss F m d0 ≤ mrLemma9DimensionTheta K F m d0 := by
  simpa [plowDimSection6SzipLoss] using
    two_mul_dimensionInductionEpsilon_le_mrLemma9DimensionTheta_of_le_four
      K F m d0 htheta_le_four

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
For `m ≥ 2` and `0 < θ_m ≤ 4`, the threshold `δ - ε₀ = (8m-14)θ_m - ε₀` of Lemma 6.1 is positive.
-/
theorem plowDimSection6Claim1RawLoss_sub_szipLoss_pos
    (K F : Type*) [Fintype K] [Fintype F] {m d0 : ℕ}
    (hm : 2 ≤ m)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    0 <
      plowDimSection6Claim1RawLoss K F m d0 -
        plowDimSection6SzipLoss F m d0 := by
  let theta := mrLemma9DimensionTheta K F m d0
  let eps := plowDimSection6SzipLoss F m d0
  have htwo_eps : 2 * eps ≤ theta := by
    dsimp [eps, theta]
    exact
      two_mul_plowDimSection6SzipLoss_le_mrLemma9DimensionTheta
        K F m d0 htheta_le_four
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm
  have hcoef : (2 : ℝ) ≤ 8 * (m : ℝ) - 14 := by
    nlinarith
  have hraw_ge :
      2 * theta ≤ plowDimSection6Claim1RawLoss K F m d0 := by
    dsimp [plowDimSection6Claim1RawLoss, theta] at hcoef ⊢
    nlinarith [htheta_pos]
  nlinarith

omit [Field K] [Field F] [Algebra K F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The per-candidate Section 6 Schwartz--Zippel collision rate is nonnegative. -/
theorem plowDimSection6CandidateSzipCollision_nonneg
    (F : Type*) [Fintype F] (m d0 : ℕ) :
    0 ≤ plowDimSection6CandidateSzipCollision F m d0 := by
  unfold plowDimSection6CandidateSzipCollision
  positivity

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
If `N ≤ 2/θ_m` (the Plotkin bound on the size of the raw list) and `0 < θ_m ≤ 4`, then `N` times
the per-candidate collision rate `2(m-1)d0/|F|` is at most `ε₀`.
-/
theorem plowDimSection6_card_mul_candidateSzipCollision_le_szipLoss
    {N : ℝ}
    (hN : N ≤ 2 / mrLemma9DimensionTheta K F m d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4) :
    N * plowDimSection6CandidateSzipCollision F m d0 ≤
      plowDimSection6SzipLoss F m d0 := by
  let theta := mrLemma9DimensionTheta K F m d0
  let eps := plowDimSection6SzipLoss F m d0
  let collision := plowDimSection6CandidateSzipCollision F m d0
  have hcollision_nonneg : 0 ≤ collision := by
    dsimp [collision]
    exact plowDimSection6CandidateSzipCollision_nonneg F m d0
  have heps_nonneg : 0 ≤ eps := by
    dsimp [eps, plowDimSection6SzipLoss]
    positivity
  have hcollision_eq : collision = eps ^ (2 : ℕ) := by
    dsimp [collision, eps, plowDimSection6CandidateSzipCollision,
      plowDimSection6SzipLoss]
    rw [Real.sq_sqrt]
    positivity
  have htwo_eps : 2 * eps ≤ theta := by
    dsimp [eps, theta]
    exact
      two_mul_plowDimSection6SzipLoss_le_mrLemma9DimensionTheta
        K F m d0 htheta_le_four
  have htwo_div_mul :
      (2 / theta) * collision ≤ eps := by
    rw [hcollision_eq]
    calc
      (2 / theta) * eps ^ (2 : ℕ) = (2 * eps ^ (2 : ℕ)) / theta := by ring
      _ ≤ eps := by
        rw [div_le_iff₀ htheta_pos]
        nlinarith [mul_le_mul_of_nonneg_right htwo_eps heps_nonneg]
  calc
    N * collision ≤ (2 / theta) * collision :=
      mul_le_mul_of_nonneg_right hN hcollision_nonneg
    _ ≤ eps := htwo_div_mul

/--
Point-level explanation by a raw list candidate: the sampled base point agrees
with one of the global candidates.
-/
def plowDimSection6FixedCoreRawPointExplained
    (B : ManifoldAmbient F m → F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  ∃ P : MvPolynomial (Fin m) F,
    P ∈ raw.candidates ∧ B sample.1 = MvPolynomial.eval sample.1 P

/--
Plane-level explanation by a raw list candidate: one candidate exactly equals
the patched local bivariate answer on the sampled represented plane.
-/
def plowDimSection6FixedCoreRawPlaneExplained
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  ListSoundness.goodIndexedEvent raw.candidates
    (plowDimSection6FixedCoreExplains
      (K := K) (F := F) (m := m) (d0 := d0) B A c)
    sample

/--
Per-candidate bad event for the Section 6 Schwartz--Zippel leak: the sampled
plane accepts, the candidate agrees with the point oracle at the sampled base
point, but the candidate does not explain the whole represented plane.
-/
def plowDimSection6FixedCoreCandidatePointPlaneLeak
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  plowDimSection6FixedCoreAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
    B sample.1 = MvPolynomial.eval sample.1 P ∧
      ¬ plowDimSection6FixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample

/--
The bivariate discrepancy whose zero at the sampled point is responsible for
the Section 6 Schwartz--Zippel leak for a fixed candidate.
-/
def plowDimSection6FixedCoreCandidateDiscrepancy
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) : MvPolynomial (Fin 2) F :=
  deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample -
    plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
If the fixed-core test accepts a sample, the patched local polynomial takes the value
`B sample.1` at the sampled point; this includes the samples with dependent directions, which are
accepted automatically.
-/
theorem plowDimSection6FixedCoreAccept_eval_base
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (hAccept :
      plowDimSection6FixedCoreAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample) :
    MvPolynomial.eval (plowDimPlanePointParam F)
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample) =
      B sample.1 := by
  classical
  unfold plowDimSection6FixedCoreAccept plowDimPlanePointAccepts at hAccept
  rcases hAccept with hbad | hvalue
  · have hdep :
        spacePointDependent (K := K) (F := F)
          (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
          sample.2.1 sample.2.2 := by
      exact manifoldDirectionPairBad_imp_spacePointDependent
        (K := K) (F := F) (m := m)
        (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2,
          sample.2.1, sample.2.2)
        (by simpa [manifoldDirectionPairBad] using hbad)
    simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep]
  · exact hvalue

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
On the fixed-candidate leak event, the candidate discrepancy vanishes at the
sampled point of the represented plane.
-/
theorem plowDimSection6FixedCoreCandidateDiscrepancy_eval_base_eq_zero_of_leak
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m)
    (hleak :
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample) :
    MvPolynomial.eval (plowDimPlanePointParam F)
        (plowDimSection6FixedCoreCandidateDiscrepancy
          (K := K) (F := F) (m := m) (d0 := d0) B A c P sample) = 0 := by
  classical
  have hlocal :=
    plowDimSection6FixedCoreAccept_eval_base
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample hleak.1
  have hglobal :
      MvPolynomial.eval (plowDimPlanePointParam F)
          (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) =
        B sample.1 := by
    rw [eval_plowDimPlanePointGlobalRestriction_base]
    exact hleak.2.1.symm
  simp [plowDimSection6FixedCoreCandidateDiscrepancy, hlocal, hglobal]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
On the fixed-candidate leak event, the candidate discrepancy is a nonzero
bivariate polynomial.
-/
theorem plowDimSection6FixedCoreCandidateDiscrepancy_ne_zero_of_leak
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m)
    (hleak :
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample) :
    plowDimSection6FixedCoreCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample ≠ 0 := by
  classical
  intro hzero
  exact hleak.2.2 (sub_eq_zero.mp (by
    simpa [plowDimSection6FixedCoreCandidateDiscrepancy,
      plowDimSection6FixedCoreExplains] using hzero))

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
If the candidate `P` has degree at most `2(m-1)d0` and `m ≥ 2`, the candidate discrepancy has
total degree at most `2(m-1)d0`.
-/
theorem plowDimSection6FixedCoreCandidateDiscrepancy_totalDegree_le
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0)
    (sample : PlowDimPlanePointSample K F m) :
    (plowDimSection6FixedCoreCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample).totalDegree ≤
      2 * (m - 1) * d0 := by
  classical
  have hlocal :
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample).totalDegree ≤ d0 :=
    (deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c).degree_le sample
  have hd0_le : d0 ≤ 2 * (m - 1) * d0 := by
    have hcoef : 1 ≤ 2 * (m - 1) := by omega
    simpa using Nat.mul_le_mul_right d0 hcoef
  have hglobal :
      (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample).totalDegree ≤
        2 * (m - 1) * d0 :=
    (plowDimPlanePointGlobalRestriction_totalDegree_le
      (K := K) (F := F) (m := m) P sample).trans hPdeg
  exact
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hlocal.trans hd0_le) hglobal)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
On every leak sample of a candidate `P` of degree at most `2(m-1)d0`, the candidate discrepancy
is a nonzero bivariate polynomial of total degree at most `2(m-1)d0` vanishing at the sampled
point of the represented plane.
-/
theorem plowDimSection6FixedCoreCandidateLeak_imp_discrepancyData
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0)
    (sample : PlowDimPlanePointSample K F m)
    (hleak :
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample) :
    let R :=
      plowDimSection6FixedCoreCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample
    R ≠ 0 ∧ R.totalDegree ≤ 2 * (m - 1) * d0 ∧
      MvPolynomial.eval (plowDimPlanePointParam F) R = 0 := by
  dsimp
  exact
    ⟨plowDimSection6FixedCoreCandidateDiscrepancy_ne_zero_of_leak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample hleak,
      plowDimSection6FixedCoreCandidateDiscrepancy_totalDegree_le
        (K := K) (F := F) (m := m) (d0 := d0) hm B A c P hPdeg sample,
      plowDimSection6FixedCoreCandidateDiscrepancy_eval_base_eq_zero_of_leak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample hleak⟩

/-! ### Stable affine-plane coordinates for the Section 6 fiber quotient -/

/--
The fixed nonzero first coordinate, with the two affine-plane coordinates left
as variables.  For a stable chart `(z,y₁,y₂)`, this parameterizes the plane
`u ↦ c₀ z + u₀ y₁ + u₁ y₂`.
-/
def plowDimSection6FixedCorePlaneOffset
    (c : PlanePointFixedCore F) : ManifoldParam F :=
  fun i => if i = 0 then (c.1 : F) else 0

/--
The point of the stable represented affine plane with bivariate coordinate `u`.
-/
def plowDimSection6FixedCorePlanePoint
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (u : Fin 2 → F) : ManifoldAmbient F m :=
  spacePointLinearCombination (K := K) (F := F) z y₁ y₂
    (spacePointCoordinatePlaneParam (F := F)
      (plowDimSection6FixedCorePlaneOffset (F := F) c)
      (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)

/--
The represented plane-point sample obtained from a stable chart and a
bivariate coordinate.
-/
def plowDimSection6FixedCorePlaneSample
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (u : Fin 2 → F) : PlowDimPlanePointSample K F m :=
  (plowDimSection6FixedCorePlanePoint (K := K) (F := F) (m := m) c z y₁ y₂ u,
    y₁, y₂)

/--
The stable local bivariate polynomial attached to a fixed quotient chart.  It
uses the deterministic subspace-indexed oracle on the stable chart, rather
than the shifted representation of a particular sampled point.
-/
def plowDimSection6FixedCoreStableLocalPlanePolynomial
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (chart : ManifoldLDTView K F m) : MvPolynomial (Fin 2) F :=
  spacePointCoordinatePlanePullback (F := F)
    (plowDimSection6FixedCorePlaneOffset (F := F) c)
    (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
    (A.toLowDegreeManifoldLDTOracle chart)

/--
The stable global candidate restriction on the same fixed represented affine
plane.
-/
def plowDimSection6FixedCoreStableGlobalPlanePolynomial
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (chart : ManifoldLDTView K F m) : MvPolynomial (Fin 2) F :=
  spacePointCoordinatePlanePullback (F := F)
    (plowDimSection6FixedCorePlaneOffset (F := F) c)
    (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
    (manifoldRestrictionPolynomial (F := F) chart.1 chart.2.1 chart.2.2 P)

/--
The candidate discrepancy on a stable chart: the stable local answer minus the stable restriction
of the global candidate. It depends only on the chart, so it is constant on each affine-plane
quotient fiber.
-/
def plowDimSection6FixedCoreStableCandidateDiscrepancy
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (chart : ManifoldLDTView K F m) : MvPolynomial (Fin 2) F :=
  plowDimSection6FixedCoreStableLocalPlanePolynomial
      (K := K) (F := F) (m := m) (d0 := d0) A c chart -
    plowDimSection6FixedCoreStableGlobalPlanePolynomial
      (K := K) (F := F) (m := m) c P chart

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimSection6FixedCorePlaneOffset_zero
    (c : PlanePointFixedCore F) :
    plowDimSection6FixedCorePlaneOffset (F := F) c 0 = (c.1 : F) := by
  simp [plowDimSection6FixedCorePlaneOffset]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimSection6FixedCorePlaneOffset_one
    (c : PlanePointFixedCore F) :
    plowDimSection6FixedCorePlaneOffset (F := F) c 1 = 0 := by
  simp [plowDimSection6FixedCorePlaneOffset]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimSection6FixedCorePlaneOffset_two
    (c : PlanePointFixedCore F) :
    plowDimSection6FixedCorePlaneOffset (F := F) c 2 = 0 := by
  simp [plowDimSection6FixedCorePlaneOffset]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
theorem eval_plowDimSection6FixedCoreStableLocalPlanePolynomial
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (chart : ManifoldLDTView K F m) (u : Fin 2 → F) :
    MvPolynomial.eval u
        (plowDimSection6FixedCoreStableLocalPlanePolynomial
          (K := K) (F := F) (m := m) (d0 := d0) A c chart) =
      A.value (spacePointSubspaceOfView (K := K) (F := F) (m := m) chart)
        ⟨plowDimSection6FixedCorePlanePoint
            (K := K) (F := F) (m := m) c chart.1 chart.2.1 chart.2.2 u,
          spacePointLinearCombination_mem_span (K := K) (F := F)
            chart.1 chart.2.1 chart.2.2
            (spacePointCoordinatePlaneParam (F := F)
              (plowDimSection6FixedCorePlaneOffset (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)⟩ := by
  rw [plowDimSection6FixedCoreStableLocalPlanePolynomial,
    eval_spacePointCoordinatePlanePullback]
  exact DeterministicSpacePointOracle.eval_toLowDegreeManifoldLDTOracle
    (K := K) (F := F) (m := m) A chart
    (spacePointCoordinatePlaneParam (F := F)
      (plowDimSection6FixedCorePlaneOffset (F := F) c)
      (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
theorem eval_plowDimSection6FixedCoreStableGlobalPlanePolynomial
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (chart : ManifoldLDTView K F m) (u : Fin 2 → F) :
    MvPolynomial.eval u
        (plowDimSection6FixedCoreStableGlobalPlanePolynomial
          (K := K) (F := F) (m := m) c P chart) =
      MvPolynomial.eval
        (plowDimSection6FixedCorePlanePoint
          (K := K) (F := F) (m := m) c chart.1 chart.2.1 chart.2.2 u) P := by
  rw [plowDimSection6FixedCoreStableGlobalPlanePolynomial,
    eval_spacePointCoordinatePlanePullback, eval_manifoldRestrictionPolynomial]
  rfl

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
If `P` has degree at most `2(m-1)d0` and `m ≥ 2`, the stable discrepancy has total degree at most
`2(m-1)d0`.
-/
theorem plowDimSection6FixedCoreStableCandidateDiscrepancy_totalDegree_le
    (hm : 2 ≤ m)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0)
    (chart : ManifoldLDTView K F m) :
    (plowDimSection6FixedCoreStableCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) A c P chart).totalDegree ≤
      2 * (m - 1) * d0 := by
  classical
  have hlocal :
      (plowDimSection6FixedCoreStableLocalPlanePolynomial
          (K := K) (F := F) (m := m) (d0 := d0) A c chart).totalDegree ≤ d0 := by
    exact DeterministicSpacePointOracle.coordinatePlanePullback_totalDegree_le
      (K := K) (F := F) (m := m) (d0 := d0) A chart
      (plowDimSection6FixedCorePlaneOffset (F := F) c)
      (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
  have hd0_le : d0 ≤ 2 * (m - 1) * d0 := by
    have hcoef : 1 ≤ 2 * (m - 1) := by omega
    simpa using Nat.mul_le_mul_right d0 hcoef
  have hglobal :
      (plowDimSection6FixedCoreStableGlobalPlanePolynomial
          (K := K) (F := F) (m := m) c P chart).totalDegree ≤
        2 * (m - 1) * d0 := by
    exact
      ((spacePointCoordinatePlanePullback_totalDegree_le (F := F)
        (plowDimSection6FixedCorePlaneOffset (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
        (manifoldRestrictionPolynomial (F := F) chart.1 chart.2.1 chart.2.2 P)).trans
        (manifoldRestrictionPolynomial_totalDegree_le
          (K := K) (F := F) chart.1 chart.2.1 chart.2.2 P)).trans hPdeg
  exact
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hlocal.trans hd0_le) hglobal)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Shifting the SpacePoint base vector by a linear combination of the two plane
directions does not change the generated SpacePoint subspace.
-/
theorem spacePointSpanOfVectors_base_add_direction_combo_eq
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) (a b : F) :
    spacePointSpanOfVectors (K := K) (F := F)
        (z + a • embeddedDirection (F := F) y₁ +
          b • embeddedDirection (F := F) y₂) y₁ y₂ =
      spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ := by
  classical
  let e₁ : ManifoldAmbient F m := embeddedDirection (F := F) y₁
  let e₂ : ManifoldAmbient F m := embeddedDirection (F := F) y₂
  have hz_old : z ∈ spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ := by
    unfold spacePointSpanOfVectors
    exact Submodule.subset_span (by simp)
  have he₁_old : e₁ ∈ spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ := by
    unfold spacePointSpanOfVectors e₁
    exact Submodule.subset_span (by simp)
  have he₂_old : e₂ ∈ spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ := by
    unfold spacePointSpanOfVectors e₂
    exact Submodule.subset_span (by simp)
  have hbase_old :
      z + a • e₁ + b • e₂ ∈
        spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ := by
    exact Submodule.add_mem _
      (Submodule.add_mem _ hz_old (Submodule.smul_mem _ _ he₁_old))
      (Submodule.smul_mem _ _ he₂_old)
  have hbase_new :
      z + a • e₁ + b • e₂ ∈
        spacePointSpanOfVectors (K := K) (F := F)
          (z + a • embeddedDirection (F := F) y₁ +
            b • embeddedDirection (F := F) y₂) y₁ y₂ := by
    unfold spacePointSpanOfVectors e₁ e₂
    exact Submodule.subset_span (by simp)
  have he₁_new :
      e₁ ∈
        spacePointSpanOfVectors (K := K) (F := F)
          (z + a • embeddedDirection (F := F) y₁ +
            b • embeddedDirection (F := F) y₂) y₁ y₂ := by
    unfold spacePointSpanOfVectors e₁
    exact Submodule.subset_span (by simp)
  have he₂_new :
      e₂ ∈
        spacePointSpanOfVectors (K := K) (F := F)
          (z + a • embeddedDirection (F := F) y₁ +
            b • embeddedDirection (F := F) y₂) y₁ y₂ := by
    unfold spacePointSpanOfVectors e₂
    exact Submodule.subset_span (by simp)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · simpa [e₁, e₂] using hbase_old
    · simpa [e₁] using he₁_old
    · simpa [e₂] using he₂_old
  · refine Submodule.span_le.mpr ?_
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · have hmem :
          (v + a • e₁ + b • e₂) - a • e₁ - b • e₂ ∈
            spacePointSpanOfVectors (K := K) (F := F)
              (v + a • embeddedDirection (F := F) y₁ +
                b • embeddedDirection (F := F) y₂) y₁ y₂ :=
        Submodule.sub_mem _
          (Submodule.sub_mem _ hbase_new (Submodule.smul_mem _ _ he₁_new))
          (Submodule.smul_mem _ _ he₂_new)
      have hvec : v + a • e₁ + b • e₂ - a • e₁ - b • e₂ = v := by
        abel
      simpa [hvec] using hmem
    · simpa [e₁] using he₁_new
    · simpa [e₂] using he₂_new

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Recovering the fixed-core SpacePoint base from a stable plane point shifts the
stable chart base only along the two plane directions.
-/
theorem planePointBasePointFromQuery_fixedCorePlanePoint
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (u : Fin 2 → F) :
    planePointBasePointFromQuery (K := K) (F := F) (m := m)
        (plowDimSection6FixedCorePlanePoint
          (K := K) (F := F) (m := m) c z y₁ y₂ u) c y₁ y₂ =
      z + (((c.1 : F)⁻¹ * (u 0 - c.2.1)) • embeddedDirection (F := F) y₁) +
        (((c.1 : F)⁻¹ * (u 1 - c.2.2)) • embeddedDirection (F := F) y₂) := by
  ext i
  simp [plowDimSection6FixedCorePlanePoint, planePointBasePointFromQuery,
    spacePointLinearCombination, spacePointCoordinatePlaneParam,
    plowDimSection6FixedCorePlaneOffset, spacePointPlaneDirOne,
    spacePointPlaneDirTwo, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  field_simp [c.1.ne_zero]
  ring

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The fixed-core recovery of a stable plane point gives the same SpacePoint
subspace as the stable chart.
-/
theorem spacePointSpanOfVectors_planePointBasePointFromQuery_fixedCorePlanePoint_eq
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (u : Fin 2 → F) :
    spacePointSpanOfVectors (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) (m := m)
          (plowDimSection6FixedCorePlanePoint
            (K := K) (F := F) (m := m) c z y₁ y₂ u) c y₁ y₂)
        y₁ y₂ =
      spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ := by
  rw [planePointBasePointFromQuery_fixedCorePlanePoint
    (K := K) (F := F) (m := m) c z y₁ y₂ u]
  exact spacePointSpanOfVectors_base_add_direction_combo_eq
    (K := K) (F := F) (m := m) z y₁ y₂
    ((c.1 : F)⁻¹ * (u 0 - c.2.1))
    ((c.1 : F)⁻¹ * (u 1 - c.2.2))

/--
Affine-plane quotient data for the Section 6 fiber decomposition over all samples.

After applying `sampleEquiv`, a sample is a fiber, carrying a stable chart `(z, y₁, y₂)`, together
with a point parameter `u`, and the sample is `(c₀ z + u₀ y₁ + u₁ y₂, y₁, y₂)`. The last two fields
say that the patched local answer agrees with this stable chart at bad samples, and that a fiber
containing a bad sample has a nonzero stable discrepancy.

This structure is uninhabited (`not_nonempty_plowDimSection6FixedCoreAffinePlaneFiberQuotient`);
the Section 6 argument uses `PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient`.
-/
structure PlowDimSection6FixedCoreAffinePlaneFiberQuotient
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) where
  Fiber : Type
  fiberFintype : Fintype Fiber
  fiberNonempty : Nonempty Fiber
  sampleEquiv : PlowDimPlanePointSample K F m ≃ Fiber × (Fin 2 → F)
  chart : Fiber → ManifoldLDTView K F m
  sample_eq :
    ∀ sample : PlowDimPlanePointSample K F m,
      sample =
        plowDimSection6FixedCorePlaneSample
          (K := K) (F := F) (m := m) c
          (chart (sampleEquiv sample).1).1
          (chart (sampleEquiv sample).1).2.1
          (chart (sampleEquiv sample).1).2.2
          (sampleEquiv sample).2
  local_eval_eq_of_leak :
    ∀ sample : PlowDimPlanePointSample K F m,
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample →
        MvPolynomial.eval (sampleEquiv sample).2
          (plowDimSection6FixedCoreStableLocalPlanePolynomial
            (K := K) (F := F) (m := m) (d0 := d0) A c
            (chart (sampleEquiv sample).1)) =
          B sample.1
  stable_discrepancy_ne_of_leak_fiber :
    ∀ fiber : Fiber,
      (∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (sampleEquiv.symm (fiber, u))) →
        plowDimSection6FixedCoreStableCandidateDiscrepancy
          (K := K) (F := F) (m := m) (d0 := d0) A c P (chart fiber) ≠ 0

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Any element of the all-samples affine-plane quotient structure has
no fiber whose stable first direction is zero.

This is the dependent-direction obstruction: for such a fiber, the
inverse sampler would send `(fiber, 0)` and `(fiber, e₀)` to the same represented
plane sample, contradicting injectivity of `sampleEquiv`.
-/
theorem PlowDimSection6FixedCoreAffinePlaneFiberQuotient.chart_first_direction_ne_zero
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (quot :
      PlowDimSection6FixedCoreAffinePlaneFiberQuotient
        (K := K) (F := F) (m := m) (d0 := d0) B A c P)
    (fiber : quot.Fiber) :
    (quot.chart fiber).2.1 ≠ 0 := by
  classical
  intro hy₁
  let uBase : Fin 2 → F := fun _ => 0
  let uShift : Fin 2 → F := fun i => if i = 0 then 1 else 0
  let sampleBase : PlowDimPlanePointSample K F m :=
    quot.sampleEquiv.symm (fiber, uBase)
  let sampleShift : PlowDimPlanePointSample K F m :=
    quot.sampleEquiv.symm (fiber, uShift)
  have hsampleBase :
      sampleBase =
        plowDimSection6FixedCorePlaneSample
          (K := K) (F := F) (m := m) c
          (quot.chart fiber).1
          (quot.chart fiber).2.1
          (quot.chart fiber).2.2
          uBase := by
    have h := quot.sample_eq sampleBase
    simpa [sampleBase] using h
  have hsampleShift :
      sampleShift =
        plowDimSection6FixedCorePlaneSample
          (K := K) (F := F) (m := m) c
          (quot.chart fiber).1
          (quot.chart fiber).2.1
          (quot.chart fiber).2.2
          uShift := by
    have h := quot.sample_eq sampleShift
    simpa [sampleShift] using h
  have hsamples : sampleBase = sampleShift := by
    rw [hsampleBase, hsampleShift]
    have hembedded_zero :
        embeddedDirection (F := F) (0 : ManifoldDirection K m) = 0 := by
      ext i
      simp [embeddedDirection]
    simp [plowDimSection6FixedCorePlaneSample, plowDimSection6FixedCorePlanePoint,
      plowDimSection6FixedCorePlaneOffset, spacePointLinearCombination,
      spacePointCoordinatePlaneParam, spacePointPlaneDirOne, spacePointPlaneDirTwo,
      uBase, uShift, hy₁, hembedded_zero]
  have hpairs : (fiber, uBase) = (fiber, uShift) := by
    calc
      (fiber, uBase) = quot.sampleEquiv sampleBase := by simp [sampleBase]
      _ = quot.sampleEquiv sampleShift := by rw [hsamples]
      _ = (fiber, uShift) := by simp [sampleShift]
  have hu : uBase = uShift := congrArg Prod.snd hpairs
  have hzero_one : (0 : F) = 1 := by
    have hcoord := congrFun hu 0
    simp [uBase, uShift] at hcoord
  exact zero_ne_one hzero_one

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The all-samples affine-plane quotient structure is uninhabited.

The sampler includes samples with zero first direction. Applying `sample_eq` to such a sample
forces its fiber to have zero first direction, contradicting
`PlowDimSection6FixedCoreAffinePlaneFiberQuotient.chart_first_direction_ne_zero`. Dependent
samples are therefore excluded in `PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient`
and bounded separately.
-/
theorem not_nonempty_plowDimSection6FixedCoreAffinePlaneFiberQuotient
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) :
    ¬ Nonempty (PlowDimSection6FixedCoreAffinePlaneFiberQuotient
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) := by
  classical
  rintro ⟨quot⟩
  let sample : PlowDimPlanePointSample K F m :=
    ((0 : ManifoldAmbient F m),
      (0 : ManifoldDirection K m), (0 : ManifoldDirection K m))
  let fiber : quot.Fiber := (quot.sampleEquiv sample).1
  have hsample := quot.sample_eq sample
  have hdir : (quot.chart fiber).2.1 = 0 := by
    have h := congrArg (fun sample : PlowDimPlanePointSample K F m => sample.2.1) hsample
    simpa [sample, fiber, plowDimSection6FixedCorePlaneSample] using h.symm
  exact
    PlowDimSection6FixedCoreAffinePlaneFiberQuotient.chart_first_direction_ne_zero
      (K := K) (F := F) (m := m) (d0 := d0) B A c P quot fiber hdir

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The stable discrepancy supplied by an affine-plane fiber quotient vanishes at
the coordinate of every fixed-candidate leak sample.
-/
theorem PlowDimSection6FixedCoreAffinePlaneFiberQuotient.stableDiscrepancy_root
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (quot :
      PlowDimSection6FixedCoreAffinePlaneFiberQuotient
        (K := K) (F := F) (m := m) (d0 := d0) B A c P)
    (sample : PlowDimPlanePointSample K F m)
    (hleak :
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample) :
    MvPolynomial.eval (quot.sampleEquiv sample).2
        (plowDimSection6FixedCoreStableCandidateDiscrepancy
          (K := K) (F := F) (m := m) (d0 := d0) A c P
          (quot.chart (quot.sampleEquiv sample).1)) = 0 := by
  classical
  have hlocal := quot.local_eval_eq_of_leak sample hleak
  have hpoint : B sample.1 = MvPolynomial.eval sample.1 P := hleak.2.1
  have hsample := quot.sample_eq sample
  have hsample_point :
      sample.1 =
        plowDimSection6FixedCorePlanePoint
          (K := K) (F := F) (m := m) c
          (quot.chart (quot.sampleEquiv sample).1).1
          (quot.chart (quot.sampleEquiv sample).1).2.1
          (quot.chart (quot.sampleEquiv sample).1).2.2
          (quot.sampleEquiv sample).2 := by
    exact congrArg Prod.fst hsample
  have hglobal :
      MvPolynomial.eval (quot.sampleEquiv sample).2
          (plowDimSection6FixedCoreStableGlobalPlanePolynomial
            (K := K) (F := F) (m := m) c P
            (quot.chart (quot.sampleEquiv sample).1)) =
        MvPolynomial.eval sample.1 P := by
    rw [eval_plowDimSection6FixedCoreStableGlobalPlanePolynomial]
    exact congrArg (fun x : ManifoldAmbient F m => MvPolynomial.eval x P)
      hsample_point.symm
  simp [plowDimSection6FixedCoreStableCandidateDiscrepancy, hlocal, hglobal, hpoint]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
A plane-point sample is nondegenerate when the three space-point generators, with the base point
recovered from the queried point at the fixed parameter `c`, are independent. On nondegenerate
samples the patched plane oracle uses the stable subspace-indexed local polynomial; on dependent
samples it accepts automatically.
-/
def plowDimSection6FixedCoreSampleNondegenerate
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  ¬ spacePointDependent (K := K) (F := F)
      (planePointBasePointFromQuery (K := K) (F := F)
        sample.1 c sample.2.1 sample.2.2)
      sample.2.1 sample.2.2

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The nondegenerate plane-point samples for the fixed parameter `c`. -/
abbrev PlowDimSection6FixedCoreNondegenerateSample
    (c : PlanePointFixedCore F) :=
  {sample : PlowDimPlanePointSample K F m //
    plowDimSection6FixedCoreSampleNondegenerate
      (K := K) (F := F) (m := m) c sample}

omit [Fintype Fˣ] in
instance plowDimSection6FixedCoreNondegenerateSampleFintype
    (c : PlanePointFixedCore F) :
    Fintype (PlowDimSection6FixedCoreNondegenerateSample
      (K := K) (F := F) (m := m) c) := by
  classical
  unfold PlowDimSection6FixedCoreNondegenerateSample
  infer_instance

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Affine-plane fiber quotient on the nondegenerate samples.

As in `PlowDimSection6FixedCoreAffinePlaneFiberQuotient`, a sample is a fiber with a stable chart
together with a point of `F²`, but the equivalence is only required on the subtype of
nondegenerate samples. This structure is inhabited for candidates of the canonical raw list when
`m ≥ 3` (`plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_mem_canonicalRawList`).
-/
structure PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) where
  Fiber : Type*
  fiberFintype : Fintype Fiber
  fiberNonempty : Nonempty Fiber
  sampleEquiv :
    PlowDimSection6FixedCoreNondegenerateSample (K := K) (F := F) (m := m) c ≃
      Fiber × (Fin 2 → F)
  chart : Fiber → ManifoldLDTView K F m
  sample_eq :
    ∀ sample : PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c,
      sample.1 =
        plowDimSection6FixedCorePlaneSample
          (K := K) (F := F) (m := m) c
          (chart (sampleEquiv sample).1).1
          (chart (sampleEquiv sample).1).2.1
          (chart (sampleEquiv sample).1).2.2
          (sampleEquiv sample).2
  local_eval_eq_of_leak :
    ∀ sample : PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c,
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample.1 →
        MvPolynomial.eval (sampleEquiv sample).2
          (plowDimSection6FixedCoreStableLocalPlanePolynomial
            (K := K) (F := F) (m := m) (d0 := d0) A c
            (chart (sampleEquiv sample).1)) =
          B sample.1.1
  stable_discrepancy_ne_of_leak_fiber :
    ∀ fiber : Fiber,
      (∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (sampleEquiv.symm (fiber, u)).1) →
        plowDimSection6FixedCoreStableCandidateDiscrepancy
          (K := K) (F := F) (m := m) (d0 := d0) A c P (chart fiber) ≠ 0

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The stable discrepancy supplied by a nondegenerate affine-plane fiber quotient
vanishes at the coordinate of every nondependent fixed-candidate leak sample.
-/
theorem PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient.stableDiscrepancy_root
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (quot :
      PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
        (K := K) (F := F) (m := m) (d0 := d0) B A c P)
    (sample : PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c)
    (hleak :
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample.1) :
    MvPolynomial.eval (quot.sampleEquiv sample).2
        (plowDimSection6FixedCoreStableCandidateDiscrepancy
          (K := K) (F := F) (m := m) (d0 := d0) A c P
          (quot.chart (quot.sampleEquiv sample).1)) = 0 := by
  classical
  have hlocal := quot.local_eval_eq_of_leak sample hleak
  have hpoint : B sample.1.1 = MvPolynomial.eval sample.1.1 P := hleak.2.1
  have hsample := quot.sample_eq sample
  have hsample_point :
      sample.1.1 =
        plowDimSection6FixedCorePlanePoint
          (K := K) (F := F) (m := m) c
          (quot.chart (quot.sampleEquiv sample).1).1
          (quot.chart (quot.sampleEquiv sample).1).2.1
          (quot.chart (quot.sampleEquiv sample).1).2.2
          (quot.sampleEquiv sample).2 := by
    exact congrArg Prod.fst hsample
  have hglobal :
      MvPolynomial.eval (quot.sampleEquiv sample).2
          (plowDimSection6FixedCoreStableGlobalPlanePolynomial
            (K := K) (F := F) (m := m) c P
            (quot.chart (quot.sampleEquiv sample).1)) =
        MvPolynomial.eval sample.1.1 P := by
    rw [eval_plowDimSection6FixedCoreStableGlobalPlanePolynomial]
    exact congrArg (fun x : ManifoldAmbient F m => MvPolynomial.eval x P)
      hsample_point.symm
  simp [plowDimSection6FixedCoreStableCandidateDiscrepancy, hlocal, hglobal, hpoint]

omit [Field K] [Algebra K F] [Fintype K] [Fintype Fˣ] in
/--
Fiberwise Schwartz–Zippel for a sample space written as `Fiber × F²`. If on each fiber the bad
event is contained in the zero set of a nonzero bivariate polynomial of degree at most `D`, then
the bad event has probability at most `D / |F|`.
-/
theorem eventProb_fiber_bivariate_root_le_degree_div_card
    {Fiber : Type*} [Fintype Fiber] [Nonempty Fiber]
    {D : ℕ}
    (Bad : Fiber × (Fin 2 → F) → Prop)
    (R : Fiber → MvPolynomial (Fin 2) F)
    (hR_ne : ∀ fiber : Fiber, R fiber ≠ 0)
    (hR_degree : ∀ fiber : Fiber, (R fiber).totalDegree ≤ D)
    (hBad :
      ∀ sample : Fiber × (Fin 2 → F),
        Bad sample → MvPolynomial.eval sample.2 (R sample.1) = 0) :
    eventProb Bad ≤ (D : ℝ) / (Fintype.card F : ℝ) := by
  classical
  refine eventProb_prod_le_of_right_fiber_bound
    (A := Fiber) (B := Fin 2 → F) Bad ?_
  intro fiber
  have hmono :
      eventProb (fun u : Fin 2 → F => Bad (fiber, u)) ≤
        eventProb (fun u : Fin 2 → F =>
          MvPolynomial.eval u (R fiber) = 0) := by
    apply eventProb_mono
    intro u hu
    exact hBad (fiber, u) hu
  exact hmono.trans
    (mvPolynomial_zero_eventProb_le_degree_div_card
      (K := F) (n := 2) (d := D) (p := R fiber)
      (hR_ne fiber) (hR_degree fiber))

/--
Fiberwise Schwartz–Zippel data for a candidate on the nondegenerate samples: an equivalence of
the nondegenerate samples with `Fiber × F²`, and on each fiber a nonzero bivariate polynomial of
degree at most `2(m-1)d0` whose zero set contains the leak event.
-/
structure PlowDimSection6FixedCoreNondegenerateCandidateLeakFiberSzipData
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) where
  Fiber : Type*
  fiberFintype : Fintype Fiber
  fiberNonempty : Nonempty Fiber
  sampleEquiv :
    PlowDimSection6FixedCoreNondegenerateSample (K := K) (F := F) (m := m) c ≃
      Fiber × (Fin 2 → F)
  discrepancy : Fiber → MvPolynomial (Fin 2) F
  discrepancy_ne : ∀ fiber : Fiber, discrepancy fiber ≠ 0
  discrepancy_totalDegree_le :
    ∀ fiber : Fiber, (discrepancy fiber).totalDegree ≤ 2 * (m - 1) * d0
  leak_imp_root :
    ∀ sample : PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c,
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample.1 →
        MvPolynomial.eval (sampleEquiv sample).2
          (discrepancy (sampleEquiv sample).1) = 0

omit [DecidableEq F] [Fintype Fˣ] in
/--
The fiberwise Schwartz–Zippel data of a nondegenerate affine-plane fiber quotient. Fibers
containing a leak sample use the stable discrepancy; the others use the constant polynomial `1`.
-/
def PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient.toFiberSzipData
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0)
    (quot :
      PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    PlowDimSection6FixedCoreNondegenerateCandidateLeakFiberSzipData
      (K := K) (F := F) (m := m) (d0 := d0) B A c P where
  Fiber := quot.Fiber
  fiberFintype := quot.fiberFintype
  fiberNonempty := quot.fiberNonempty
  sampleEquiv := quot.sampleEquiv
  discrepancy fiber := by
    classical
    exact if ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (quot.sampleEquiv.symm (fiber, u)).1 then
      plowDimSection6FixedCoreStableCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) A c P (quot.chart fiber)
    else
      1
  discrepancy_ne := by
    classical
    intro fiber
    by_cases hbad :
      ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (quot.sampleEquiv.symm (fiber, u)).1
    · simpa [hbad] using quot.stable_discrepancy_ne_of_leak_fiber fiber hbad
    · simp [hbad]
  discrepancy_totalDegree_le := by
    classical
    intro fiber
    by_cases hbad :
      ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (quot.sampleEquiv.symm (fiber, u)).1
    · simpa [hbad] using
        plowDimSection6FixedCoreStableCandidateDiscrepancy_totalDegree_le
          (K := K) (F := F) (m := m) (d0 := d0) hm A c P hPdeg (quot.chart fiber)
    · simp [hbad]
  leak_imp_root := by
    classical
    intro sample hleak
    have hbad :
        ∃ u : Fin 2 → F,
          plowDimSection6FixedCoreCandidatePointPlaneLeak
            (K := K) (F := F) (m := m) (d0 := d0) B A c P
            (quot.sampleEquiv.symm ((quot.sampleEquiv sample).1, u)).1 := by
      refine ⟨(quot.sampleEquiv sample).2, ?_⟩
      simpa using hleak
    have hroot :=
      quot.stableDiscrepancy_root
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample hleak
    simpa [hbad] using hroot

omit [DecidableEq F] [Fintype Fˣ] in
/--
Given fiberwise Schwartz–Zippel data, the probability of the leak event of a candidate under the
uniform distribution on nondegenerate samples is at most `2(m-1)d0/|F|`.
-/
theorem plowDimSection6FixedCoreNondegenerateCandidatePointPlaneLeak_le_candidateSzipCollision_of_fiberSzipData
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (data :
      PlowDimSection6FixedCoreNondegenerateCandidateLeakFiberSzipData
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    eventProb (fun sample : PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c =>
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample.1) ≤
      plowDimSection6CandidateSzipCollision F m d0 := by
  classical
  let := data.fiberFintype
  let := data.fiberNonempty
  let Bad : data.Fiber × (Fin 2 → F) → Prop := fun sample =>
    plowDimSection6FixedCoreCandidatePointPlaneLeak
      (K := K) (F := F) (m := m) (d0 := d0) B A c P
      (data.sampleEquiv.symm sample).1
  have htransport :
      eventProb (fun sample : PlowDimSection6FixedCoreNondegenerateSample
          (K := K) (F := F) (m := m) c =>
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P sample.1) =
        eventProb Bad := by
    exact eventProb_equiv data.sampleEquiv
      (fun sample : PlowDimSection6FixedCoreNondegenerateSample
          (K := K) (F := F) (m := m) c =>
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P sample.1)
      Bad
      (by
        intro sample
        simp [Bad])
  have hroot :
      ∀ sample : data.Fiber × (Fin 2 → F),
        Bad sample → MvPolynomial.eval sample.2 (data.discrepancy sample.1) = 0 := by
    intro sample hsample
    have h :=
      data.leak_imp_root (data.sampleEquiv.symm sample) hsample
    simpa [Bad] using h
  have hsz :
      eventProb Bad ≤
        (((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
    eventProb_fiber_bivariate_root_le_degree_div_card
      (F := F) (D := 2 * (m - 1) * d0)
      Bad data.discrepancy data.discrepancy_ne
      data.discrepancy_totalDegree_le hroot
  rw [htransport]
  have hcollision :
      (((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) =
        plowDimSection6CandidateSzipCollision F m d0 := by
    simp [plowDimSection6CandidateSzipCollision, Nat.cast_mul]
    ring
  exact hsz.trans_eq hcollision

omit [DecidableEq F] [Fintype Fˣ] in
/--
Given fiberwise Schwartz–Zippel data on the nondegenerate samples, the probability that a sample
is nondegenerate and in the leak event of the candidate is at most `2(m-1)d0/|F|`.
-/
theorem plowDimSection6FixedCoreNondegenerateCandidatePointPlaneLeak_le_candidateSzipCollision
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (data :
      PlowDimSection6FixedCoreNondegenerateCandidateLeakFiberSzipData
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P sample ∧
          plowDimSection6FixedCoreSampleNondegenerate
            (K := K) (F := F) (m := m) c sample) ≤
      plowDimSection6CandidateSzipCollision F m d0 := by
  classical
  exact
    (eventProb_event_and_subtype_le
      (Ω := PlowDimPlanePointSample K F m)
      (Q := plowDimSection6FixedCoreSampleNondegenerate
        (K := K) (F := F) (m := m) c)
      (E := plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P)).trans
      (plowDimSection6FixedCoreNondegenerateCandidatePointPlaneLeak_le_candidateSzipCollision_of_fiberSzipData
        (K := K) (F := F) (m := m) (d0 := d0) B A c P data)

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The bound `2/|K|^(m-1) + |F|²/|F|^m` on the probability of a degenerate sample: two subfield
directions are dependent, or the recovered base point lies in their span over `F`.
-/
def plowDimSection6FixedCoreDegenerateLoss
    (K F : Type*) [Fintype K] [Fintype F] (m : ℕ) : ℝ :=
  2 / (Fintype.card K : ℝ) ^ (m - 1) +
    (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Recovering the fixed-core base point from the query is inverse to evaluating
the corresponding SpacePoint chart at the fixed nonzero core.
-/
theorem planePointBasePointFromQuery_spacePointLinearCombination
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m)
    (y₁ y₂ : ManifoldDirection K m) :
    planePointBasePointFromQuery (K := K) (F := F)
        (spacePointLinearCombination (K := K) (F := F)
          z y₁ y₂ (planePointCoreParam (F := F) c))
        c y₁ y₂ =
      z := by
  ext i
  simp [planePointBasePointFromQuery, spacePointLinearCombination,
    planePointCoreParam, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  field_simp [c.1.ne_zero]
  ring

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The affine change of variables, at the fixed parameter `c`, from plane-point samples to the
space-point samples `ManifoldDegenerateSpanSample` used in the degenerate-span estimate.
-/
def plowDimSection6FixedCoreDegenerateSpanEquiv
    (c : PlanePointFixedCore F) :
    PlowDimPlanePointSample K F m ≃ ManifoldDegenerateSpanSample K F m where
  toFun sample :=
    (planePointBasePointFromQuery (K := K) (F := F)
      sample.1 c sample.2.1 sample.2.2, sample.2.1, sample.2.2)
  invFun sample :=
    (spacePointLinearCombination (K := K) (F := F)
      sample.1 sample.2.1 sample.2.2 (planePointCoreParam (F := F) c),
      sample.2.1, sample.2.2)
  left_inv := by
    intro sample
    rcases sample with ⟨x, y₁, y₂⟩
    apply Prod.ext
    · exact spacePointLinearCombination_planePointBasePointFromQuery
        (K := K) (F := F) (m := m) x c y₁ y₂
    · rfl
  right_inv := by
    intro sample
    rcases sample with ⟨z, y₁, y₂⟩
    apply Prod.ext
    · exact planePointBasePointFromQuery_spacePointLinearCombination
        (K := K) (F := F) (m := m) c z y₁ y₂
    · rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
For `m > 0`, the probability that a plane-point sample is degenerate is at most
`plowDimSection6FixedCoreDegenerateLoss K F m`.
-/
theorem plowDimSection6FixedCoreSampleDegenerate_le_degenerateLoss
    (hm : 0 < m)
    (c : PlanePointFixedCore F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        ¬ plowDimSection6FixedCoreSampleNondegenerate
          (K := K) (F := F) (m := m) c sample) ≤
      plowDimSection6FixedCoreDegenerateLoss K F m := by
  classical
  let := Classical.decEq K
  let equiv :=
    plowDimSection6FixedCoreDegenerateSpanEquiv
      (K := K) (F := F) (m := m) c
  have htransport :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          ¬ plowDimSection6FixedCoreSampleNondegenerate
            (K := K) (F := F) (m := m) c sample) =
        eventProb (fun sample : ManifoldDegenerateSpanSample K F m =>
          spacePointDependent (K := K) (F := F)
            sample.1 sample.2.1 sample.2.2) := by
    exact eventProb_equiv equiv
      (fun sample : PlowDimPlanePointSample K F m =>
        ¬ plowDimSection6FixedCoreSampleNondegenerate
          (K := K) (F := F) (m := m) c sample)
      (fun sample : ManifoldDegenerateSpanSample K F m =>
        spacePointDependent (K := K) (F := F)
          sample.1 sample.2.1 sample.2.2)
      (by
        intro sample
        simp [equiv, plowDimSection6FixedCoreDegenerateSpanEquiv,
          plowDimSection6FixedCoreSampleNondegenerate])
  rw [htransport]
  exact
    (DeterministicSpacePointOracle.eventProb_spacePointDependent_le_manifoldDegenerateSpanSurrogate
      (K := K) (F := F) (m := m)).trans
      (by
        simpa [plowDimSection6FixedCoreDegenerateLoss] using
          eventProb_manifoldDegenerateSpanSurrogate_le_two_div_pred
            (K := K) (F := F) (m := m) hm)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Given fiberwise Schwartz–Zippel data on the nondegenerate samples, the leak event of a candidate
has probability at most `2(m-1)d0/|F|` plus the degenerate loss.
-/
theorem plowDimSection6FixedCoreCandidatePointPlaneLeak_le_candidateSzipCollision_add_degenerateLoss_of_nondegenerateFiberSzipData
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (data :
      PlowDimSection6FixedCoreNondegenerateCandidateLeakFiberSzipData
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    eventProb (plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) ≤
      plowDimSection6CandidateSzipCollision F m d0 +
        plowDimSection6FixedCoreDegenerateLoss K F m := by
  classical
  let Leak : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreCandidatePointPlaneLeak
      (K := K) (F := F) (m := m) (d0 := d0) B A c P
  let Nondeg : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreSampleNondegenerate
      (K := K) (F := F) (m := m) c
  have hsplit :
      eventProb Leak ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Leak sample ∧ Nondeg sample) +
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Leak sample ∧ ¬ Nondeg sample) := by
    have hmono :
        eventProb Leak ≤
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            (Leak sample ∧ Nondeg sample) ∨ (Leak sample ∧ ¬ Nondeg sample)) := by
      apply eventProb_mono
      intro sample hleak
      by_cases hnondeg : Nondeg sample
      · exact Or.inl ⟨hleak, hnondeg⟩
      · exact Or.inr ⟨hleak, hnondeg⟩
    exact hmono.trans (eventProb_or_le _ _)
  have hnondeg :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        Leak sample ∧ Nondeg sample) ≤
        plowDimSection6CandidateSzipCollision F m d0 := by
    dsimp [Leak, Nondeg]
    exact plowDimSection6FixedCoreNondegenerateCandidatePointPlaneLeak_le_candidateSzipCollision
      (K := K) (F := F) (m := m) (d0 := d0) B A c P data
  have hdeg :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        Leak sample ∧ ¬ Nondeg sample) ≤
        plowDimSection6FixedCoreDegenerateLoss K F m := by
    have hmono :
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Leak sample ∧ ¬ Nondeg sample) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          ¬ Nondeg sample) := by
      exact eventProb_mono fun _sample hsample => hsample.2
    have hm_pos : 0 < m := by omega
    exact hmono.trans
      (by
        dsimp [Nondeg]
        exact plowDimSection6FixedCoreSampleDegenerate_le_degenerateLoss
          (K := K) (F := F) (m := m) hm_pos c)
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
Given a nondegenerate affine-plane fiber quotient for a candidate, its leak event has probability
at most `2(m-1)d0/|F|` plus the degenerate loss.
-/
theorem plowDimSection6FixedCoreCandidatePointPlaneLeak_le_candidateSzipCollision_add_degenerateLoss_of_nondegenerateFiberQuotient
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0)
    (quot :
      PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    eventProb (plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) ≤
      plowDimSection6CandidateSzipCollision F m d0 +
        plowDimSection6FixedCoreDegenerateLoss K F m := by
  exact
    plowDimSection6FixedCoreCandidatePointPlaneLeak_le_candidateSzipCollision_add_degenerateLoss_of_nondegenerateFiberSzipData
      (K := K) (F := F) (m := m) (d0 := d0) hm B A c P
      (PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient.toFiberSzipData
        (K := K) (F := F) (m := m) (d0 := d0) hm B A c P hPdeg quot)

/--
Fiberwise Schwartz–Zippel data for a candidate over all samples: an equivalence of the sample
space with `Fiber × F²`, and on each fiber a nonzero bivariate polynomial of degree at most
`2(m-1)d0` whose zero set contains the leak event. It is constructed here only from the uninhabited
`PlowDimSection6FixedCoreAffinePlaneFiberQuotient`; the nondegenerate version is
`PlowDimSection6FixedCoreNondegenerateCandidateLeakFiberSzipData`.
-/
structure PlowDimSection6FixedCoreCandidateLeakFiberSzipData
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) where
  Fiber : Type
  fiberFintype : Fintype Fiber
  fiberNonempty : Nonempty Fiber
  sampleEquiv : PlowDimPlanePointSample K F m ≃ Fiber × (Fin 2 → F)
  discrepancy : Fiber → MvPolynomial (Fin 2) F
  discrepancy_ne : ∀ fiber : Fiber, discrepancy fiber ≠ 0
  discrepancy_totalDegree_le :
    ∀ fiber : Fiber, (discrepancy fiber).totalDegree ≤ 2 * (m - 1) * d0
  leak_imp_root :
    ∀ sample : PlowDimPlanePointSample K F m,
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample →
        MvPolynomial.eval (sampleEquiv sample).2
          (discrepancy (sampleEquiv sample).1) = 0

omit [DecidableEq F] [Fintype Fˣ] in
/--
The fiberwise Schwartz–Zippel data of an all-samples affine-plane fiber quotient: fibers
containing a leak sample use the stable discrepancy, the others the constant polynomial `1`. The
source structure is uninhabited (`not_nonempty_plowDimSection6FixedCoreAffinePlaneFiberQuotient`);
the nondegenerate analogue is
`PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient.toFiberSzipData`.
-/
def PlowDimSection6FixedCoreAffinePlaneFiberQuotient.toFiberSzipData
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0)
    (quot :
      PlowDimSection6FixedCoreAffinePlaneFiberQuotient
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    PlowDimSection6FixedCoreCandidateLeakFiberSzipData
      (K := K) (F := F) (m := m) (d0 := d0) B A c P where
  Fiber := quot.Fiber
  fiberFintype := quot.fiberFintype
  fiberNonempty := quot.fiberNonempty
  sampleEquiv := quot.sampleEquiv
  discrepancy fiber := by
    classical
    exact if ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (quot.sampleEquiv.symm (fiber, u)) then
      plowDimSection6FixedCoreStableCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) A c P (quot.chart fiber)
    else
      1
  discrepancy_ne := by
    classical
    intro fiber
    by_cases hbad :
      ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (quot.sampleEquiv.symm (fiber, u))
    · simpa [hbad] using quot.stable_discrepancy_ne_of_leak_fiber fiber hbad
    · simp [hbad]
  discrepancy_totalDegree_le := by
    classical
    intro fiber
    by_cases hbad :
      ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (quot.sampleEquiv.symm (fiber, u))
    · simpa [hbad] using
        plowDimSection6FixedCoreStableCandidateDiscrepancy_totalDegree_le
          (K := K) (F := F) (m := m) (d0 := d0) hm A c P hPdeg (quot.chart fiber)
    · simp [hbad]
  leak_imp_root := by
    classical
    intro sample hleak
    have hbad :
        ∃ u : Fin 2 → F,
          plowDimSection6FixedCoreCandidatePointPlaneLeak
            (K := K) (F := F) (m := m) (d0 := d0) B A c P
            (quot.sampleEquiv.symm ((quot.sampleEquiv sample).1, u)) := by
      refine ⟨(quot.sampleEquiv sample).2, ?_⟩
      simpa using hleak
    have hroot :=
      quot.stableDiscrepancy_root
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample hleak
    simpa [hbad] using hroot

omit [DecidableEq F] [Fintype Fˣ] in
/--
Given all-samples fiberwise Schwartz–Zippel data, the leak event of a candidate has probability
at most `2(m-1)d0/|F|`.
-/
theorem plowDimSection6FixedCoreCandidatePointPlaneLeak_le_candidateSzipCollision_of_fiberSzipData
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (data :
      PlowDimSection6FixedCoreCandidateLeakFiberSzipData
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    eventProb (plowDimSection6FixedCoreCandidatePointPlaneLeak
      (K := K) (F := F) (m := m) (d0 := d0) B A c P) ≤
      plowDimSection6CandidateSzipCollision F m d0 := by
  classical
  let := data.fiberFintype
  let := data.fiberNonempty
  let Bad : data.Fiber × (Fin 2 → F) → Prop := fun sample =>
    plowDimSection6FixedCoreCandidatePointPlaneLeak
      (K := K) (F := F) (m := m) (d0 := d0) B A c P
      (data.sampleEquiv.symm sample)
  have htransport :
      eventProb (plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P) =
        eventProb Bad := by
    exact eventProb_equiv data.sampleEquiv
      (plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P)
      Bad
      (by
        intro sample
        simp [Bad])
  have hroot :
      ∀ sample : data.Fiber × (Fin 2 → F),
        Bad sample → MvPolynomial.eval sample.2 (data.discrepancy sample.1) = 0 := by
    intro sample hsample
    have h :=
      data.leak_imp_root (data.sampleEquiv.symm sample) hsample
    simpa [Bad] using h
  have hsz :
      eventProb Bad ≤
        (((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
    eventProb_fiber_bivariate_root_le_degree_div_card
      (F := F) (D := 2 * (m - 1) * d0)
      Bad data.discrepancy data.discrepancy_ne
      data.discrepancy_totalDegree_le hroot
  rw [htransport]
  have hcollision :
      (((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) =
        plowDimSection6CandidateSzipCollision F m d0 := by
    simp [plowDimSection6CandidateSzipCollision, Nat.cast_mul]
    ring
  exact hsz.trans_eq hcollision

omit [DecidableEq F] [Fintype Fˣ] in
/--
Accepted plane-level explanation implies point-level explanation at the sampled
base point.
-/
theorem plowDimSection6FixedCoreRawPlaneExplained_imp_rawPointExplained_of_accept
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    (sample : PlowDimPlanePointSample K F m)
    (hAccept :
      plowDimSection6FixedCoreAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample)
    (hPlane :
      plowDimSection6FixedCoreRawPlaneExplained
        (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample) :
    plowDimSection6FixedCoreRawPointExplained
      (K := K) (F := F) (m := m) (d0 := d0) B raw sample := by
  classical
  rcases hPlane with ⟨P, hPmem, hExplain⟩
  refine ⟨P, hPmem, ?_⟩
  exact plowDimPlanePointFixedCoreExplains_accepts_imp_baseAgreement
    (K := K) (F := F) (m := m) (d0 := d0) B A c P sample
    (by simpa [plowDimSection6FixedCoreExplains] using hExplain)
    (by simpa [plowDimSection6FixedCoreAccept] using hAccept)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Probability form of
`plowDimSection6FixedCoreRawPlaneExplained_imp_rawPointExplained_of_accept`.
-/
theorem eventProb_accept_and_rawPlaneExplained_le_rawPointExplained
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0)) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          plowDimSection6FixedCoreRawPlaneExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreRawPointExplained
          (K := K) (F := F) (m := m) (d0 := d0) B raw sample) := by
  classical
  apply eventProb_mono
  intro sample hsample
  exact plowDimSection6FixedCoreRawPlaneExplained_imp_rawPointExplained_of_accept
    (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample hsample.1 hsample.2

omit [DecidableEq F] [Fintype Fˣ] in
/--
Union bound: the probability that the test accepts, the point is explained by the raw list and
the plane is not, is at most the sum over candidates of their leak probabilities.
-/
theorem eventProb_accept_rawPointExplained_not_rawPlaneExplained_le_card_mul_candidateLeak
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    {δ : ℝ}
    (hCandidate :
      ∀ P : MvPolynomial (Fin m) F, P ∈ raw.candidates →
        eventProb (plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P) ≤ δ) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          plowDimSection6FixedCoreRawPointExplained
            (K := K) (F := F) (m := m) (d0 := d0) B raw sample ∧
          ¬ plowDimSection6FixedCoreRawPlaneExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample) ≤
      (raw.candidates.card : ℝ) * δ := by
  classical
  let CandidateLeak : MvPolynomial (Fin m) F → PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreCandidatePointPlaneLeak
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  have hsubset :
      ∀ sample : PlowDimPlanePointSample K F m,
        plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            plowDimSection6FixedCoreRawPointExplained
              (K := K) (F := F) (m := m) (d0 := d0) B raw sample ∧
            ¬ plowDimSection6FixedCoreRawPlaneExplained
              (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample →
          ListSoundness.goodIndexedEvent raw.candidates CandidateLeak sample := by
    intro sample hsample
    rcases hsample.2.1 with ⟨P, hPmem, hPbase⟩
    refine ⟨P, hPmem, ?_⟩
    refine ⟨hsample.1, hPbase, ?_⟩
    intro hExplain
    exact hsample.2.2 ⟨P, hPmem, hExplain⟩
  have hmono :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            plowDimSection6FixedCoreRawPointExplained
              (K := K) (F := F) (m := m) (d0 := d0) B raw sample ∧
            ¬ plowDimSection6FixedCoreRawPlaneExplained
              (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          ListSoundness.goodIndexedEvent raw.candidates CandidateLeak sample) :=
    eventProb_mono hsubset
  have hindexed :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          ListSoundness.goodIndexedEvent raw.candidates CandidateLeak sample) ≤
        (raw.candidates.card : ℝ) * δ :=
    ListSoundness.goodIndexedEvent_prob_le_card_mul raw.candidates CandidateLeak hCandidate
  exact hmono.trans hindexed

omit [DecidableEq F] [Fintype Fˣ] in
/--
Schwartz–Zippel leak for the raw list. Given a nondegenerate affine-plane fiber quotient for each
candidate, the probability that the test accepts, the point is explained by the list and the plane
is not, is at most `ε₀ + |list| · (degenerate loss)`.

Each candidate contributes `2(m-1)d0/|F|` on the nondegenerate samples and the degenerate loss on
the others, and the Plotkin bound `|list| ≤ 2/θ_m` turns the first part into `ε₀`.
-/
theorem plowDimSection6FixedCoreRaw_pointExplained_not_planeExplained_le_szip_add_card_mul_degenerateLoss_of_nondegenerateFiberQuotients
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    (hcard :
      (raw.candidates.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hQuot :
      ∀ P : MvPolynomial (Fin m) F, P ∈ raw.candidates →
        PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
          (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          plowDimSection6FixedCoreRawPointExplained
            (K := K) (F := F) (m := m) (d0 := d0) B raw sample ∧
          ¬ plowDimSection6FixedCoreRawPlaneExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample) ≤
      plowDimSection6SzipLoss F m d0 +
        (raw.candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m := by
  classical
  have hCandidate :
      ∀ P : MvPolynomial (Fin m) F, P ∈ raw.candidates →
        eventProb (plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P) ≤
          plowDimSection6CandidateSzipCollision F m d0 +
            plowDimSection6FixedCoreDegenerateLoss K F m := by
    intro P hPmem
    exact
      plowDimSection6FixedCoreCandidatePointPlaneLeak_le_candidateSzipCollision_add_degenerateLoss_of_nondegenerateFiberQuotient
        (K := K) (F := F) (m := m) (d0 := d0) hm B A c P
        (raw.degree_mem P hPmem) (hQuot P hPmem)
  have hLeak :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            plowDimSection6FixedCoreRawPointExplained
              (K := K) (F := F) (m := m) (d0 := d0) B raw sample ∧
            ¬ plowDimSection6FixedCoreRawPlaneExplained
              (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample) ≤
        (raw.candidates.card : ℝ) *
          (plowDimSection6CandidateSzipCollision F m d0 +
            plowDimSection6FixedCoreDegenerateLoss K F m) :=
    eventProb_accept_rawPointExplained_not_rawPlaneExplained_le_card_mul_candidateLeak
      (K := K) (F := F) (m := m) (d0 := d0) B A c raw hCandidate
  have hbudget :
      (raw.candidates.card : ℝ) *
          plowDimSection6CandidateSzipCollision F m d0 ≤
        plowDimSection6SzipLoss F m d0 :=
    plowDimSection6_card_mul_candidateSzipCollision_le_szipLoss
      (K := K) (F := F) (m := m) (d0 := d0)
      hcard htheta_pos htheta_le_four
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          plowDimSection6FixedCoreRawPointExplained
            (K := K) (F := F) (m := m) (d0 := d0) B raw sample ∧
          ¬ plowDimSection6FixedCoreRawPlaneExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample)
        ≤ (raw.candidates.card : ℝ) *
            (plowDimSection6CandidateSzipCollision F m d0 +
              plowDimSection6FixedCoreDegenerateLoss K F m) := hLeak
    _ = (raw.candidates.card : ℝ) *
          plowDimSection6CandidateSzipCollision F m d0 +
        (raw.candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m := by
      ring
    _ ≤ plowDimSection6SzipLoss F m d0 +
        (raw.candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m :=
      by nlinarith

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
A sample's point is not explained by the raw list exactly when it lies in the
`outsideLowDegreeList` event at the sampled base point.
-/
theorem not_plowDimSection6FixedCoreRawPointExplained_iff_outsideLowDegreeList
    (B : ManifoldAmbient F m → F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    (sample : PlowDimPlanePointSample K F m) :
    ¬ plowDimSection6FixedCoreRawPointExplained
        (K := K) (F := F) (m := m) (d0 := d0) B raw sample ↔
      outsideLowDegreeList
        (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
        (fun sample : PlowDimPlanePointSample K F m => sample.1)
        B raw.candidates sample := by
  constructor
  · intro hnot P hPmem hPbase
    exact hnot ⟨P, hPmem, hPbase⟩
  · intro hout hpoint
    rcases hpoint with ⟨P, hPmem, hPbase⟩
    exact hout P hPmem hPbase

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
Probability form of
`not_plowDimSection6FixedCoreRawPointExplained_iff_outsideLowDegreeList`.
-/
theorem eventProb_accept_not_rawPointExplained_eq_outsideLowDegreeList
    (B : ManifoldAmbient F m → F)
    (Accept : PlowDimPlanePointSample K F m → Prop)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0)) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        Accept sample ∧
          ¬ plowDimSection6FixedCoreRawPointExplained
            (K := K) (F := F) (m := m) (d0 := d0) B raw sample) =
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        Accept sample ∧
          outsideLowDegreeList
            (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
            (fun sample : PlowDimPlanePointSample K F m => sample.1)
            B raw.candidates sample) := by
  apply congrArg eventProb
  funext sample
  apply propext
  constructor
  · intro hsample
    exact ⟨hsample.1,
      (not_plowDimSection6FixedCoreRawPointExplained_iff_outsideLowDegreeList
        (K := K) (F := F) (m := m) (d0 := d0) B raw sample).1 hsample.2⟩
  · intro hsample
    exact ⟨hsample.1,
      (not_plowDimSection6FixedCoreRawPointExplained_iff_outsideLowDegreeList
        (K := K) (F := F) (m := m) (d0 := d0) B raw sample).2 hsample.2⟩

omit [Field K] [Algebra K F] [Fintype Fˣ] in
/--
Membership in the canonical raw fixed-core list is exactly the heavy
degree-`≤ 2(m-1)d₀` condition.
-/
theorem mem_plowDimSection6FixedCoreCanonicalRawList_iff
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (P : MvPolynomial (Fin m) F) :
    P ∈ (plowDimSection6FixedCoreCanonicalRawList
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates ↔
      P.totalDegree ≤ 2 * (m - 1) * d0 ∧
        mrLemma9DimensionTheta K F m d0 ≤ lowDegreeAgreementProb B P := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  change P ∈ raw.candidates ↔
    P.totalDegree ≤ 2 * (m - 1) * d0 ∧
      mrLemma9DimensionTheta K F m d0 ≤ lowDegreeAgreementProb B P
  constructor
  · intro hP
    exact ⟨raw.degree_mem P hP, raw.heavy_mem P hP⟩
  · intro hP
    exact raw.complete P hP.1 hP.2

omit [Field K] [Algebra K F] [Fintype Fˣ] in
/--
The canonical raw list admits no new heavy degree-`≤ 2(m-1)d₀` polynomial
outside it.
-/
theorem plowDimSection6FixedCoreCanonicalRawList_no_new_heavy
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    ¬ ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ 2 * (m - 1) * d0 ∧
        mrLemma9DimensionTheta K F m d0 ≤ lowDegreeAgreementProb B P ∧
          P ∉ (plowDimSection6FixedCoreCanonicalRawList
            (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates := by
  rintro ⟨P, hPdeg, hPheavy, hPnot⟩
  exact hPnot
    ((mem_plowDimSection6FixedCoreCanonicalRawList_iff
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one P).2
      ⟨hPdeg, hPheavy⟩)

omit [Algebra K F] [Fintype Fˣ] in
/--
The canonical raw list satisfies the Plotkin pruning bound with loss
`plowDimSection6PlotkinPruneLoss`.
-/
theorem plowDimSection6FixedCoreCanonicalRawList_prune_budget
    (B : ManifoldAmbient F m → F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4) :
    (((plowDimSection6FixedCoreCanonicalRawList
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
        mrLemma9RestrictionThreshold K F m d0) ≤
      plowDimSection6PlotkinPruneLoss K F m d0 := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  have hcard :
      (raw.candidates.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0 :=
    LowDegreeHeavyList.card_le_two_div_tau
      (K := F) (n := m) (d := 2 * (m - 1) * d0) (B := B)
      (H := raw) (mrLemma9DimensionTheta_pos K F m d0) hplotkin_field
  have hthreshold_nonneg :
      0 ≤ mrLemma9RestrictionThreshold K F m d0 :=
    mrLemma9RestrictionThreshold_nonneg K F m d0
  exact
    (mul_le_mul_of_nonneg_right hcard hthreshold_nonneg)
      |>.trans_eq (by rfl)

omit [Fintype Fˣ] in
/--
The Schwartz–Zippel leak bound for the canonical raw list: given a nondegenerate affine-plane
fiber quotient for every candidate, the leak probability is at most
`ε₀ + |list| · (degenerate loss)`.
-/
theorem plowDimSection6FixedCoreCanonical_pointExplained_not_planeExplained_le_szip_add_card_mul_degenerateLoss_of_nondegenerateFiberQuotients
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4)
    (hQuot :
      ∀ P : MvPolynomial (Fin m) F,
        P ∈ (plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates →
          PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
            (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          plowDimSection6FixedCoreRawPointExplained
            (K := K) (F := F) (m := m) (d0 := d0) B
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
            sample ∧
          ¬ plowDimSection6FixedCoreRawPlaneExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
            sample) ≤
      plowDimSection6SzipLoss F m d0 +
        (((plowDimSection6FixedCoreCanonicalRawList
            (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m) := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  have hcard :
      (raw.candidates.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F m d0 :=
    LowDegreeHeavyList.card_le_two_div_tau
      (K := F) (n := m) (d := 2 * (m - 1) * d0) (B := B)
      (H := raw) (mrLemma9DimensionTheta_pos K F m d0) hplotkin_field
  change
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          plowDimSection6FixedCoreRawPointExplained
            (K := K) (F := F) (m := m) (d0 := d0) B raw sample ∧
          ¬ plowDimSection6FixedCoreRawPlaneExplained
            (K := K) (F := F) (m := m) (d0 := d0) B A c raw sample) ≤
        plowDimSection6SzipLoss F m d0 +
          (raw.candidates.card : ℝ) *
            plowDimSection6FixedCoreDegenerateLoss K F m
  exact
    plowDimSection6FixedCoreRaw_pointExplained_not_planeExplained_le_szip_add_card_mul_degenerateLoss_of_nondegenerateFiberQuotients
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A c raw hcard htheta_pos htheta_le_four
      (by
        intro P hPmem
        exact hQuot P (by simpa [raw] using hPmem))

omit [Fintype K] [Algebra K F] [Fintype Fˣ] in
/--
The patching polynomial of Lemma 6.1. Its degree, `2(m-1)d₀ + 1` for `m > 0`, exceeds the raw
candidate degree, so it differs from every raw candidate.
-/
def plowDimSection6PatchingPolynomial
    (F : Type*) [Field F] (m d0 : ℕ) : MvPolynomial (Fin m) F := by
  classical
  exact
    if hm : 0 < m then
      MvPolynomial.X ⟨0, hm⟩ ^ (2 * (m - 1) * d0 + 1)
    else
      0

omit [Fintype F] [Fintype K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
For `m > 0`, the patching polynomial has total degree `2(m-1)d₀ + 1`.
-/
theorem plowDimSection6PatchingPolynomial_totalDegree
    (hm : 0 < m) :
    (plowDimSection6PatchingPolynomial F m d0).totalDegree =
      2 * (m - 1) * d0 + 1 := by
  simp [plowDimSection6PatchingPolynomial, hm, MvPolynomial.totalDegree_X_pow]

omit [Fintype F] [Fintype K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The patching polynomial cannot equal a polynomial of raw candidate degree.
-/
theorem plowDimSection6PatchingPolynomial_ne_lowDegree
    (hm : 0 < m)
    (P : MvPolynomial (Fin m) F)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0) :
    plowDimSection6PatchingPolynomial F m d0 ≠ P := by
  intro hEq
  have hdeg :
      2 * (m - 1) * d0 + 1 = P.totalDegree := by
    rw [← hEq]
    exact (plowDimSection6PatchingPolynomial_totalDegree
      (F := F) (m := m) (d0 := d0) hm).symm
  omega

omit [Field K] [Algebra K F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The Schwartz–Zippel bound `(2(m-1)d0 + 1)/|F|` on the agreement of the patching polynomial with
any raw candidate.
-/
def plowDimSection6PatchCollisionBudget
    (F : Type*) [Fintype F] (m d0 : ℕ) : ℝ :=
  (((2 * (m - 1) * d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ))

omit [Field K] [Algebra K F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The patch-collision inequality `(2(m-1)d+1)/|F| ≤ sqrt (2(m-1)d/|F|)` implies
`2(m-1)d/|F| < 1`, the distance condition for the raw list.
-/
theorem plowDimSection6_degree_lt_one_of_patch_collision
    (F : Type*) [Field F] [Fintype F] (m d0 : ℕ)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0) :
    ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 := by
  let a : ℝ := ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)
  have hcard_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hinv_pos : 0 < 1 / (Fintype.card F : ℝ) := by
    positivity
  have hpatch_eq :
      plowDimSection6PatchCollisionBudget F m d0 =
        a + 1 / (Fintype.card F : ℝ) := by
    dsimp [plowDimSection6PatchCollisionBudget, a]
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have hszip_eq :
      plowDimSection6SzipLoss F m d0 = Real.sqrt a := by
    dsimp [plowDimSection6SzipLoss, a]
    congr 1
    norm_num [Nat.cast_mul]
    ring
  have hstrict : a < Real.sqrt a := by
    calc
      a < a + 1 / (Fintype.card F : ℝ) := by linarith
      _ = plowDimSection6PatchCollisionBudget F m d0 := hpatch_eq.symm
      _ ≤ plowDimSection6SzipLoss F m d0 := hpatch_collision
      _ = Real.sqrt a := hszip_eq
  by_contra hone
  have hone_le : (1 : ℝ) ≤ a := le_of_not_gt hone
  have hsquare_lt : a ^ (2 : ℕ) < a := by
    have hsq := (sq_lt_sq₀ ha_nonneg (Real.sqrt_nonneg a)).2 hstrict
    rw [Real.sq_sqrt ha_nonneg] at hsq
    exact hsq
  nlinarith [hone_le, ha_nonneg, hsquare_lt]

omit [Field K] [Algebra K F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
For `m ≥ 2` and `d₀ > 0`, if `ε₀ ≤ 2/3` then the patch-collision inequality
`plowDimSection6PatchCollisionBudget F m d0 ≤ ε₀` holds: with `a = 2(m-1)d₀/|F|`, the extra term
`1/|F|` is at most `a/2`, and `a + 1/|F| ≤ sqrt a` when `sqrt a ≤ 2/3`.
-/
theorem plowDimSection6PatchCollisionBudget_le_szipLoss_of_szipLoss_le_two_thirds
    (F : Type*) [Field F] [Fintype F] {m d0 : ℕ}
    (hm : 2 ≤ m) (hd0 : 0 < d0)
    (hszip_small : plowDimSection6SzipLoss F m d0 ≤ (2 : ℝ) / 3) :
    plowDimSection6PatchCollisionBudget F m d0 ≤
      plowDimSection6SzipLoss F m d0 := by
  let a : ℝ := ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let eps : ℝ := plowDimSection6SzipLoss F m d0
  have hcard_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have heps_nonneg : 0 ≤ eps := by
    dsimp [eps, plowDimSection6SzipLoss]
    positivity
  have hm_pred_pos : 0 < m - 1 := Nat.sub_pos_of_lt hm
  have hmd_pos : 0 < (m - 1) * d0 := Nat.mul_pos hm_pred_pos hd0
  have hmd_ge_one_nat : 1 ≤ (m - 1) * d0 := Nat.succ_le_of_lt hmd_pos
  have hmd_ge_one : (1 : ℝ) ≤ ((m - 1) * d0 : ℕ) := by
    exact_mod_cast hmd_ge_one_nat
  have hinv_le_half_a :
      1 / (Fintype.card F : ℝ) ≤ a / 2 := by
    have hdiv :
        1 / (Fintype.card F : ℝ) ≤
          (((m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
      div_le_div_of_nonneg_right hmd_ge_one (le_of_lt hcard_pos)
    have ha_half :
        a / 2 =
          (((m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      dsimp [a]
      norm_num [Nat.cast_mul]
      ring
    simpa [ha_half] using hdiv
  have hpatch_eq :
      plowDimSection6PatchCollisionBudget F m d0 =
        a + 1 / (Fintype.card F : ℝ) := by
    dsimp [plowDimSection6PatchCollisionBudget, a]
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have heps_sq : eps ^ (2 : ℕ) = a := by
    dsimp [eps, plowDimSection6SzipLoss, a]
    rw [Real.sq_sqrt]
    ·
      norm_num [Nat.cast_mul]
      ring_nf
    · positivity
  have hthree_halves :
      (3 / 2 : ℝ) * eps ^ (2 : ℕ) ≤ eps := by
    nlinarith [heps_nonneg, hszip_small]
  calc
    plowDimSection6PatchCollisionBudget F m d0
        = a + 1 / (Fintype.card F : ℝ) := hpatch_eq
    _ ≤ a + a / 2 := by
          linarith
    _ = (3 / 2 : ℝ) * eps ^ (2 : ℕ) := by
          rw [heps_sq]
          ring
    _ ≤ eps := hthree_halves
    _ = plowDimSection6SzipLoss F m d0 := rfl

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
For `m > 0`, the smallness hypothesis
`mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound < 1` implies `ε₀ ≤ 2/3`.
-/
theorem plowDimSection6SzipLoss_le_two_thirds_of_subspacePointSoundnessSmall
    (K F : Type*) [Fintype K] [Fintype F] {m d0 : ℕ}
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1) :
    plowDimSection6SzipLoss F m d0 ≤ (2 : ℝ) / 3 := by
  have htheta :
      mrLemma9DimensionTheta K F m d0 ≤
        16 * mrTheorem21DeltaLowerBound K F m d0 :=
    mrLemma9DimensionTheta_le_sixteen_mul_mrTheorem21DeltaLowerBound
      (K := K) (F := F) (m := m) (d := d0) hm
  have hdelta_nonneg :
      0 ≤ mrTheorem21DeltaLowerBound K F m d0 := by
    unfold mrTheorem21DeltaLowerBound
    have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    have hF :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.zero_le m
    nlinarith [hm_nonneg, hK, hF]
  have hsmall' :
      384 * mrTheorem21DeltaLowerBound K F m d0 < 1 := by
    norm_num [mrSubspacePointSoundnessConstant, mrPlanePointSoundnessConstant] at hsmall ⊢
    exact hsmall
  have htheta_le_four :
      mrLemma9DimensionTheta K F m d0 ≤ 4 := by
    nlinarith [htheta, hsmall', hdelta_nonneg]
  have htwo :
      2 * plowDimSection6SzipLoss F m d0 ≤
        mrLemma9DimensionTheta K F m d0 :=
    two_mul_plowDimSection6SzipLoss_le_mrLemma9DimensionTheta
      K F m d0 htheta_le_four
  have htwo_le :
      2 * plowDimSection6SzipLoss F m d0 ≤
        16 * mrTheorem21DeltaLowerBound K F m d0 :=
    htwo.trans htheta
  have htarget :
      16 * mrTheorem21DeltaLowerBound K F m d0 < (4 : ℝ) / 3 := by
    nlinarith [hsmall', hdelta_nonneg]
  nlinarith

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
For `m ≥ 2` and `d₀ > 0`, the smallness hypothesis
`mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound < 1` implies the patch-collision
inequality.
-/
theorem plowDimSection6PatchCollisionBudget_le_szipLoss_of_subspacePointSoundnessSmall
    (K F : Type*) [Fintype K] [Field F] [Fintype F] {m d0 : ℕ}
    (hm : 2 ≤ m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1) :
    plowDimSection6PatchCollisionBudget F m d0 ≤
      plowDimSection6SzipLoss F m d0 :=
  plowDimSection6PatchCollisionBudget_le_szipLoss_of_szipLoss_le_two_thirds
    (F := F) hm hd0
    (plowDimSection6SzipLoss_le_two_thirds_of_subspacePointSoundnessSmall
      (K := K) (F := F) (m := m) (d0 := d0)
      (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hm) hsmall)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Samples accepted with the word `B` whose base point is outside the raw list are still accepted
with the patched word `ppcptoPatchedWord B raw.candidates Q0`, since patching does not change `B`
at unexplained points.
-/
theorem plowDimSection6FixedCoreAcceptOutsideList_le_patchedAccept
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    (Q0 : MvPolynomial (Fin m) F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          outsideLowDegreeList
            (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
            (fun sample : PlowDimPlanePointSample K F m => sample.1)
            B raw.candidates sample) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0)
          (ppcptoPatchedWord (K := F) B raw.candidates Q0) A c sample) := by
  classical
  apply eventProb_mono
  intro sample hsample
  rcases hsample with ⟨hAccept, houtside⟩
  have hnotExplained :
      ¬ ppcptoExplainedBy (K := F) B raw.candidates sample.1 := by
    intro hexplained
    rcases hexplained with ⟨P, hPmem, hPeq⟩
    exact houtside P hPmem hPeq
  unfold plowDimSection6FixedCoreAccept plowDimPlanePointAccepts at hAccept ⊢
  rcases hAccept with hbad | hvalue
  · exact Or.inl hbad
  · right
    by_cases hdep :
      spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F)
          sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2
    · simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep]
    · have hcore :
          MvPolynomial.eval (plowDimPlanePointParam F)
              (deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c sample) =
            B sample.1 := by
        simpa [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep] using hvalue
      simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep,
        ppcptoPatchedWord, hnotExplained, hcore]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The patched-word step of Lemma 6.1. Assume `Claim1` for the surface of the word obtained by
patching `B` to the patching polynomial on the points explained by the raw list,
`0 < θ_m ≤ 4`, and the patch-collision inequality. Then the accepted samples whose point is
outside the raw list have probability at most `δ - ε₀`.

These samples are still accepted with the patched word, so if their probability exceeded
`δ - ε₀`, Claim 1 would give a polynomial of degree at most `2(m-1)d0` with agreement above
`θ_m + ε₀` with the patched word, while Schwartz–Zippel bounds the agreement of every such
polynomial with the patched word by `θ_m + ε₀`.
-/
theorem plowDimSection6FixedCoreAcceptOutsideList_le_of_modifiedClaim1
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    (hClaim1Patched :
      Claim1 K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          (ppcptoPatchedWord (K := F) B raw.candidates
            (plowDimSection6PatchingPolynomial F m d0)) A c) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          outsideLowDegreeList
            (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
            (fun sample : PlowDimPlanePointSample K F m => sample.1)
            B raw.candidates sample) ≤
      plowDimSection6Claim1RawLoss K F m d0 -
        plowDimSection6SzipLoss F m d0 := by
  classical
  let Q0 : MvPolynomial (Fin m) F :=
    plowDimSection6PatchingPolynomial F m d0
  let B' : ManifoldAmbient F m → F :=
    ppcptoPatchedWord (K := F) B raw.candidates Q0
  let Accept' : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreAccept
      (K := K) (F := F) (m := m) (d0 := d0) B' A c
  have htransport :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
              (fun sample : PlowDimPlanePointSample K F m => sample.1)
              B raw.candidates sample) ≤
        eventProb Accept' := by
    dsimp [Accept', B', Q0]
    exact
      plowDimSection6FixedCoreAcceptOutsideList_le_patchedAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c raw
        (plowDimSection6PatchingPolynomial F m d0)
  by_contra hnot
  have houtside_gt :
      plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
              (fun sample : PlowDimPlanePointSample K F m => sample.1)
              B raw.candidates sample) :=
    not_le.mp hnot
  have hpatched_gt :
      plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 <
        eventProb Accept' :=
    houtside_gt.trans_le htransport
  have hthreshold_pos :
      0 <
        plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 :=
    plowDimSection6Claim1RawLoss_sub_szipLoss_pos
      (K := K) (F := F) hm htheta_pos htheta_le_four
  have hγ_pos : 0 < eventProb Accept' :=
    hthreshold_pos.trans hpatched_gt
  have hγ_le :
      eventProb Accept' ≤
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0) B' A c).consistency := by
    rfl
  rcases hClaim1Patched hγ_pos hγ_le with ⟨P, hPdeg, hPagree⟩
  change
      eventProb Accept' - (8 * (m : ℝ) - 16) *
          mrLemma9DimensionTheta K F m d0 ≤
        lowDegreeAgreementProb B' P at hPagree
  have hgap :
      mrLemma9DimensionTheta K F m d0 +
          plowDimSection6SzipLoss F m d0 ≤
        (plowDimSection6Claim1RawLoss K F m d0 -
            plowDimSection6SzipLoss F m d0) -
          (8 * (m : ℝ) - 16) *
            mrLemma9DimensionTheta K F m d0 := by
    have h :=
      plowDimSection6_claim1_rawLoss_gap K F m d0 htheta_le_four
    nlinarith
  have hlower :
      mrLemma9DimensionTheta K F m d0 +
          plowDimSection6SzipLoss F m d0 <
        lowDegreeAgreementProb B' P := by
    have hPagree_low :
        eventProb Accept' -
            (8 * (m : ℝ) - 16) *
              mrLemma9DimensionTheta K F m d0 ≤
          lowDegreeAgreementProb B' P := by
      simpa [plowDimLemma9FixedCorePatchedSurface] using hPagree
    have hstrict :
        mrLemma9DimensionTheta K F m d0 +
            plowDimSection6SzipLoss F m d0 <
          eventProb Accept' -
            (8 * (m : ℝ) - 16) *
              mrLemma9DimensionTheta K F m d0 := by
      nlinarith
    exact hstrict.trans_le hPagree_low
  have hm0 : 0 < m := by omega
  have hQ0_ne :
      Q0 ≠ P :=
    plowDimSection6PatchingPolynomial_ne_lowDegree
      (F := F) (m := m) (d0 := d0) hm0 P hPdeg
  have hPdeg_succ :
      P.totalDegree ≤ 2 * (m - 1) * d0 + 1 := by
    omega
  have hQ0deg :
      Q0.totalDegree ≤ 2 * (m - 1) * d0 + 1 := by
    rw [show Q0 = plowDimSection6PatchingPolynomial F m d0 by rfl]
    rw [plowDimSection6PatchingPolynomial_totalDegree
      (F := F) (m := m) (d0 := d0) hm0]
  have hupper0 :
      lowDegreeAgreementProb B' P ≤
        mrLemma9DimensionTheta K F m d0 +
          (((2 * (m - 1) * d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    simpa [B', Q0] using
      ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_degree_div_card
        (K := F) (n := m) (d := 2 * (m - 1) * d0)
        B raw (mrLemma9DimensionTheta_nonneg K F m d0)
        P Q0 hQ0_ne hPdeg hPdeg_succ hQ0deg
  have hupper :
      lowDegreeAgreementProb B' P ≤
        mrLemma9DimensionTheta K F m d0 +
          plowDimSection6SzipLoss F m d0 := by
    have hbudget :
        (((2 * (m - 1) * d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
          plowDimSection6SzipLoss F m d0 := by
      simpa [plowDimSection6PatchCollisionBudget] using hpatch_collision
    nlinarith
  exact not_lt_of_ge hupper hlower

omit [Fintype Fˣ] in
/--
The patched-word step of Lemma 6.1 with an extra loss. Assume `Claim1` for the patched word,
`0 < θ_m`, the patch-collision inequality and `extraLoss ≤ θ_m - 2ε₀`. Then the accepted samples
whose point is outside the raw list have probability at most `δ - ε₀ - extraLoss`. The extra loss
absorbs the degenerate samples, so the Lemma 9.1 constants are unchanged.
-/
theorem plowDimSection6FixedCoreAcceptOutsideList_le_of_modifiedClaim1_with_margin
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (raw : LowDegreeHeavyList (K := F) (n := m) B (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0))
    (hClaim1Patched :
      Claim1 K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          (ppcptoPatchedWord (K := F) B raw.candidates
            (plowDimSection6PatchingPolynomial F m d0)) A c) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0)
    {extraLoss : ℝ}
    (hmargin :
      extraLoss ≤
        mrLemma9DimensionTheta K F m d0 -
          2 * plowDimSection6SzipLoss F m d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
          outsideLowDegreeList
            (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
            (fun sample : PlowDimPlanePointSample K F m => sample.1)
            B raw.candidates sample) ≤
      plowDimSection6Claim1RawLoss K F m d0 -
        plowDimSection6SzipLoss F m d0 - extraLoss := by
  classical
  let Q0 : MvPolynomial (Fin m) F :=
    plowDimSection6PatchingPolynomial F m d0
  let B' : ManifoldAmbient F m → F :=
    ppcptoPatchedWord (K := F) B raw.candidates Q0
  let Accept' : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreAccept
      (K := K) (F := F) (m := m) (d0 := d0) B' A c
  let theta : ℝ := mrLemma9DimensionTheta K F m d0
  let eps0 : ℝ := plowDimSection6SzipLoss F m d0
  have htransport :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
              (fun sample : PlowDimPlanePointSample K F m => sample.1)
              B raw.candidates sample) ≤
        eventProb Accept' := by
    dsimp [Accept', B', Q0]
    exact
      plowDimSection6FixedCoreAcceptOutsideList_le_patchedAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c raw
        (plowDimSection6PatchingPolynomial F m d0)
  by_contra hnot
  have houtside_gt :
      plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 - extraLoss <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
              (fun sample : PlowDimPlanePointSample K F m => sample.1)
              B raw.candidates sample) :=
    not_le.mp hnot
  have hpatched_gt :
      plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 - extraLoss <
        eventProb Accept' :=
    houtside_gt.trans_le htransport
  have heps0_nonneg : 0 ≤ eps0 := by
    dsimp [eps0, plowDimSection6SzipLoss]
    positivity
  have hthreshold_pos :
      0 <
        plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 - extraLoss := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hm
    have hcoef : 0 < 8 * (m : ℝ) - 15 := by
      nlinarith
    have hlower :
        (8 * (m : ℝ) - 15) * theta + eps0 ≤
          plowDimSection6Claim1RawLoss K F m d0 -
            plowDimSection6SzipLoss F m d0 - extraLoss := by
      dsimp [theta, eps0, plowDimSection6Claim1RawLoss] at hmargin ⊢
      nlinarith
    have hpos :
        0 < (8 * (m : ℝ) - 15) * theta + eps0 := by
      have htheta_pos' : 0 < theta := by
        dsimp [theta]
        exact htheta_pos
      nlinarith
    exact hpos.trans_le hlower
  have hγ_pos : 0 < eventProb Accept' :=
    hthreshold_pos.trans hpatched_gt
  have hγ_le :
      eventProb Accept' ≤
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0) B' A c).consistency := by
    rfl
  rcases hClaim1Patched hγ_pos hγ_le with ⟨P, hPdeg, hPagree⟩
  change
      eventProb Accept' - (8 * (m : ℝ) - 16) *
          mrLemma9DimensionTheta K F m d0 ≤
        lowDegreeAgreementProb B' P at hPagree
  have hgap :
      theta + eps0 ≤
        (plowDimSection6Claim1RawLoss K F m d0 -
            plowDimSection6SzipLoss F m d0 - extraLoss) -
          (8 * (m : ℝ) - 16) * theta := by
    dsimp [theta, eps0, plowDimSection6Claim1RawLoss] at hmargin ⊢
    nlinarith
  have hlower :
      mrLemma9DimensionTheta K F m d0 +
          plowDimSection6SzipLoss F m d0 <
        lowDegreeAgreementProb B' P := by
    have hPagree_low :
        eventProb Accept' -
            (8 * (m : ℝ) - 16) *
              mrLemma9DimensionTheta K F m d0 ≤
          lowDegreeAgreementProb B' P := by
      simpa [plowDimLemma9FixedCorePatchedSurface] using hPagree
    have hstrict :
        theta + eps0 <
          eventProb Accept' -
            (8 * (m : ℝ) - 16) * theta := by
      nlinarith
    dsimp [theta, eps0] at hstrict
    exact hstrict.trans_le hPagree_low
  have hm0 : 0 < m := by omega
  have hQ0_ne :
      Q0 ≠ P :=
    plowDimSection6PatchingPolynomial_ne_lowDegree
      (F := F) (m := m) (d0 := d0) hm0 P hPdeg
  have hPdeg_succ :
      P.totalDegree ≤ 2 * (m - 1) * d0 + 1 := by
    omega
  have hQ0deg :
      Q0.totalDegree ≤ 2 * (m - 1) * d0 + 1 := by
    rw [show Q0 = plowDimSection6PatchingPolynomial F m d0 by rfl]
    rw [plowDimSection6PatchingPolynomial_totalDegree
      (F := F) (m := m) (d0 := d0) hm0]
  have hupper0 :
      lowDegreeAgreementProb B' P ≤
        mrLemma9DimensionTheta K F m d0 +
          (((2 * (m - 1) * d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    simpa [B', Q0] using
      ppcptoPatchedWord_lowDegreeAgreementProb_le_threshold_add_degree_div_card
        (K := F) (n := m) (d := 2 * (m - 1) * d0)
        B raw (mrLemma9DimensionTheta_nonneg K F m d0)
        P Q0 hQ0_ne hPdeg hPdeg_succ hQ0deg
  have hupper :
      lowDegreeAgreementProb B' P ≤
        mrLemma9DimensionTheta K F m d0 +
          plowDimSection6SzipLoss F m d0 := by
    have hbudget :
        (((2 * (m - 1) * d0 + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
          plowDimSection6SzipLoss F m d0 := by
      simpa [plowDimSection6PatchCollisionBudget] using hpatch_collision
    nlinarith
  exact not_lt_of_ge hupper hlower

omit [Fintype Fˣ] in
/--
Low-degree extraction from Claim 1 for the patched word, for the canonical raw list, with the
patched word written out: the fixed-core test satisfies `LowDegreeExtractionAt` for `B` with
degree `2(m-1)d0`, agreement `θ_m` and error `δ - ε₀`.
`plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1` states the same
with the named patched surface.
-/
theorem plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1Raw
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          (ppcptoPatchedWord (K := F) B
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
            (plowDimSection6PatchingPolynomial F m d0)) A c) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0) :
    LowDegreeExtractionAt
      (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
      B
      (fun sample : PlowDimPlanePointSample K F m => sample.1)
      (plowDimSection6FixedCoreAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c)
      (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0)
      (plowDimSection6Claim1RawLoss K F m d0 -
        plowDimSection6SzipLoss F m d0) := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  refine
    LowDegreeExtractionAt.ofOutsideHeavyListBound
      (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
      (B := B)
      (point := fun sample : PlowDimPlanePointSample K F m => sample.1)
      (accepts :=
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c)
      (d := 2 * (m - 1) * d0)
      (τ := mrLemma9DimensionTheta K F m d0)
      (error :=
        plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0)
      raw ?_
  dsimp [raw]
  exact
    plowDimSection6FixedCoreAcceptOutsideList_le_of_modifiedClaim1
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A c
      (plowDimSection6FixedCoreCanonicalRawList
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
      hClaim1Patched htheta_pos htheta_le_four hpatch_collision

omit [Fintype Fˣ] in
/--
The same extraction as
`plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1Raw`, with error
`δ - ε₀ - extraLoss` for any `extraLoss ≤ θ_m - 2ε₀`.
-/
theorem plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1Raw_with_margin
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          (ppcptoPatchedWord (K := F) B
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
            (plowDimSection6PatchingPolynomial F m d0)) A c) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0)
    {extraLoss : ℝ}
    (hmargin :
      extraLoss ≤
        mrLemma9DimensionTheta K F m d0 -
          2 * plowDimSection6SzipLoss F m d0) :
    LowDegreeExtractionAt
      (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
      B
      (fun sample : PlowDimPlanePointSample K F m => sample.1)
      (plowDimSection6FixedCoreAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c)
      (2 * (m - 1) * d0)
      (mrLemma9DimensionTheta K F m d0)
      (plowDimSection6Claim1RawLoss K F m d0 -
        plowDimSection6SzipLoss F m d0 - extraLoss) := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  refine
    LowDegreeExtractionAt.ofOutsideHeavyListBound
      (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
      (B := B)
      (point := fun sample : PlowDimPlanePointSample K F m => sample.1)
      (accepts :=
        plowDimSection6FixedCoreAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c)
      (d := 2 * (m - 1) * d0)
      (τ := mrLemma9DimensionTheta K F m d0)
      (error :=
        plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 - extraLoss)
      raw ?_
  dsimp [raw]
  exact
    plowDimSection6FixedCoreAcceptOutsideList_le_of_modifiedClaim1_with_margin
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A c
      (plowDimSection6FixedCoreCanonicalRawList
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
      hClaim1Patched htheta_pos hpatch_collision hmargin

omit [Fintype Fˣ] in
/--
The raw full-explanation estimate, with the patched word written out: under Claim 1 for the
patched word, `0 < θ_m ≤ 4`, `2(m-1)d0/|F| ≤ θ_m²/4`, the patch-collision inequality, a
nondegenerate fiber quotient for every candidate, and the degenerate margin
`|list| · (degenerate loss) ≤ θ_m - 2ε₀`, with probability at least `1 - δ` the test rejects or
the plane is explained by a candidate of the canonical raw list.
-/
theorem plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1Raw_of_nondegenerateFiberQuotients
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          (ppcptoPatchedWord (K := F) B
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
            (plowDimSection6PatchingPolynomial F m d0)) A c) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0)
    (hQuot :
      ∀ P : MvPolynomial (Fin m) F,
        P ∈ (plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates →
          PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
            (K := K) (F := F) (m := m) (d0 := d0) B A c P)
    (hdegenerate_margin :
      (((plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
          plowDimSection6FixedCoreDegenerateLoss K F m) ≤
        mrLemma9DimensionTheta K F m d0 -
          2 * plowDimSection6SzipLoss F m d0) :
    1 - plowDimSection6Claim1RawLoss K F m d0 ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        ¬ plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∨
          ListSoundness.goodIndexedEvent
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
            (plowDimSection6FixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample) := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  let degenerateListLoss : ℝ :=
    (raw.candidates.card : ℝ) *
      plowDimSection6FixedCoreDegenerateLoss K F m
  let Accept : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  let PointExplained : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreRawPointExplained
      (K := K) (F := F) (m := m) (d0 := d0) B raw
  let PlaneExplained : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreRawPlaneExplained
      (K := K) (F := F) (m := m) (d0 := d0) B A c raw
  have hPointLeak :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ PointExplained sample ∧ ¬ PlaneExplained sample) ≤
        plowDimSection6SzipLoss F m d0 + degenerateListLoss := by
    dsimp [Accept, PointExplained, PlaneExplained, raw, degenerateListLoss]
    exact
      plowDimSection6FixedCoreCanonical_pointExplained_not_planeExplained_le_szip_add_card_mul_degenerateLoss_of_nondegenerateFiberQuotients
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A c hdegree_lt_one htheta_pos htheta_le_four
        hplotkin_field hQuot
  have hNoNew :
      ¬ ∃ P : MvPolynomial (Fin m) F,
        P.totalDegree ≤ 2 * (m - 1) * d0 ∧
          mrLemma9DimensionTheta K F m d0 ≤ lowDegreeAgreementProb B P ∧
            P ∉ raw.candidates := by
    dsimp [raw]
    exact
      plowDimSection6FixedCoreCanonicalRawList_no_new_heavy
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  have hPointUnexplained0 :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ¬ PointExplained sample) ≤
        plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 - degenerateListLoss := by
    by_contra hnot
    have hgt :
        plowDimSection6Claim1RawLoss K F m d0 -
            plowDimSection6SzipLoss F m d0 - degenerateListLoss <
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            Accept sample ∧ ¬ PointExplained sample) :=
      not_le.mp hnot
    have hExtraction :
        LowDegreeExtractionAt
          (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
          B
          (fun sample : PlowDimPlanePointSample K F m => sample.1)
          Accept
          (2 * (m - 1) * d0)
          (mrLemma9DimensionTheta K F m d0)
          (plowDimSection6Claim1RawLoss K F m d0 -
            plowDimSection6SzipLoss F m d0 - degenerateListLoss) := by
      dsimp [Accept, degenerateListLoss, raw]
      exact
        plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1Raw_with_margin
          (K := K) (F := F) (m := m) (d0 := d0)
          hm B A c hdegree_lt_one hClaim1Patched htheta_pos
          hpatch_collision
          (by simpa [raw, degenerateListLoss] using hdegenerate_margin)
    have hOutside :
        plowDimSection6Claim1RawLoss K F m d0 -
            plowDimSection6SzipLoss F m d0 - degenerateListLoss <
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            Accept sample ∧
              outsideLowDegreeList
                (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
                (fun sample : PlowDimPlanePointSample K F m => sample.1)
                B raw.candidates sample) := by
      rw [← eventProb_accept_not_rawPointExplained_eq_outsideLowDegreeList
        (K := K) (F := F) (m := m) (d0 := d0) B Accept raw]
      exact hgt
    apply hNoNew
    exact hExtraction.extracts raw.candidates hOutside
  have hPointUnexplained :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ¬ PointExplained sample) ≤
        plowDimSection6Claim1RawLoss K F m d0 -
          (plowDimSection6SzipLoss F m d0 + degenerateListLoss) := by
    calc
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ¬ PointExplained sample)
          ≤ plowDimSection6Claim1RawLoss K F m d0 -
              plowDimSection6SzipLoss F m d0 - degenerateListLoss :=
            hPointUnexplained0
      _ = plowDimSection6Claim1RawLoss K F m d0 -
          (plowDimSection6SzipLoss F m d0 + degenerateListLoss) := by
        ring
  have hFull :
      1 - plowDimSection6Claim1RawLoss K F m d0 ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          ¬ Accept sample ∨ PlaneExplained sample) :=
    reject_or_plane_explained_ge_of_point_obstructions
      (rawLoss := plowDimSection6Claim1RawLoss K F m d0)
      (pointLoss := plowDimSection6SzipLoss F m d0 + degenerateListLoss)
      Accept PointExplained PlaneExplained hPointLeak hPointUnexplained
  dsimp [Accept, PlaneExplained, raw, degenerateListLoss] at hFull ⊢
  simpa [plowDimSection6FixedCoreRawPlaneExplained] using hFull

omit [Fintype Fˣ] in
/--
Under Claim 1 for the patched word: if the accepted samples whose point is not explained by the
canonical raw list have probability greater than `δ - ε₀`, then some polynomial of degree at most
`2(m-1)d0` outside the canonical raw list agrees with `B` on at least a `θ_m` fraction of points.
-/
theorem plowDimSection6FixedCoreCanonical_newHeavyCandidate_of_unexplainedPointMass_from_modifiedClaim1Raw
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          (ppcptoPatchedWord (K := F) B
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
            (plowDimSection6PatchingPolynomial F m d0)) A c) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0)
    (hunexplained :
      plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∧
            ¬ plowDimSection6FixedCoreRawPointExplained
              (K := K) (F := F) (m := m) (d0 := d0) B
              (plowDimSection6FixedCoreCanonicalRawList
                (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one)
              sample)) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ 2 * (m - 1) * d0 ∧
        mrLemma9DimensionTheta K F m d0 ≤ lowDegreeAgreementProb B P ∧
          P ∉ (plowDimSection6FixedCoreCanonicalRawList
            (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  let Accept : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  have hExtraction :
      LowDegreeExtractionAt
        (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
        B
        (fun sample : PlowDimPlanePointSample K F m => sample.1)
        Accept
        (2 * (m - 1) * d0)
        (mrLemma9DimensionTheta K F m d0)
        (plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0) := by
    exact
      plowDimSection6FixedCoreCanonical_lowDegreeExtractionAt_from_modifiedClaim1Raw
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A c hdegree_lt_one hClaim1Patched htheta_pos
        htheta_le_four hpatch_collision
  have hOutside :
      plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧
            outsideLowDegreeList
              (K := F) (Rand := PlowDimPlanePointSample K F m) (n := m)
              (fun sample : PlowDimPlanePointSample K F m => sample.1)
              B raw.candidates sample) := by
    rw [← eventProb_accept_not_rawPointExplained_eq_outsideLowDegreeList
      (K := K) (F := F) (m := m) (d0 := d0) B Accept raw]
    dsimp [Accept, raw]
    exact hunexplained
  exact hExtraction.extracts raw.candidates hOutside

omit [Fintype Fˣ] in
/--
The raw full-explanation estimate without the degenerate margin: under the hypotheses of
`plowDimSection6FixedCoreCanonical_raw_full_explained_from_modifiedClaim1Raw_of_nondegenerateFiberQuotients`
other than the margin, with probability at least `1 - (δ + |list| · (degenerate loss))` the test
rejects or the plane is explained by a candidate of the canonical raw list.
-/
theorem plowDimSection6FixedCoreCanonical_raw_full_explained_add_card_mul_degenerateLoss_from_modifiedClaim1Raw
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hClaim1Patched :
      Claim1 K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0)
          (ppcptoPatchedWord (K := F) B
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
            (plowDimSection6PatchingPolynomial F m d0)) A c) d0)
    (htheta_pos : 0 < mrLemma9DimensionTheta K F m d0)
    (htheta_le_four : mrLemma9DimensionTheta K F m d0 ≤ 4)
    (hplotkin_field :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (mrLemma9DimensionTheta K F m d0) ^ (2 : ℕ) / 4)
    (hpatch_collision :
      plowDimSection6PatchCollisionBudget F m d0 ≤
        plowDimSection6SzipLoss F m d0)
    (hQuot :
      ∀ P : MvPolynomial (Fin m) F,
        P ∈ (plowDimSection6FixedCoreCanonicalRawList
          (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates →
          PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
            (K := K) (F := F) (m := m) (d0 := d0) B A c P) :
    1 -
        (plowDimSection6Claim1RawLoss K F m d0 +
          (((plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates.card : ℝ) *
            plowDimSection6FixedCoreDegenerateLoss K F m)) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        ¬ plowDimSection6FixedCoreAccept
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample ∨
          ListSoundness.goodIndexedEvent
            (plowDimSection6FixedCoreCanonicalRawList
              (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates
            (plowDimSection6FixedCoreExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A c)
            sample) := by
  classical
  let raw :=
    plowDimSection6FixedCoreCanonicalRawList
      (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  let degenerateListLoss : ℝ :=
    (raw.candidates.card : ℝ) *
      plowDimSection6FixedCoreDegenerateLoss K F m
  let Accept : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  let PointExplained : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreRawPointExplained
      (K := K) (F := F) (m := m) (d0 := d0) B raw
  let PlaneExplained : PlowDimPlanePointSample K F m → Prop :=
    plowDimSection6FixedCoreRawPlaneExplained
      (K := K) (F := F) (m := m) (d0 := d0) B A c raw
  have hPointLeak :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ PointExplained sample ∧ ¬ PlaneExplained sample) ≤
        plowDimSection6SzipLoss F m d0 + degenerateListLoss := by
    dsimp [Accept, PointExplained, PlaneExplained, raw, degenerateListLoss]
    exact
      plowDimSection6FixedCoreCanonical_pointExplained_not_planeExplained_le_szip_add_card_mul_degenerateLoss_of_nondegenerateFiberQuotients
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A c hdegree_lt_one htheta_pos htheta_le_four
        hplotkin_field hQuot
  have hNoNew :
      ¬ ∃ P : MvPolynomial (Fin m) F,
        P.totalDegree ≤ 2 * (m - 1) * d0 ∧
          mrLemma9DimensionTheta K F m d0 ≤ lowDegreeAgreementProb B P ∧
            P ∉ raw.candidates := by
    dsimp [raw]
    exact
      plowDimSection6FixedCoreCanonicalRawList_no_new_heavy
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one
  have hPointUnexplained0 :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ¬ PointExplained sample) ≤
        plowDimSection6Claim1RawLoss K F m d0 -
          plowDimSection6SzipLoss F m d0 := by
    by_contra hnot
    have hgt :
        plowDimSection6Claim1RawLoss K F m d0 -
            plowDimSection6SzipLoss F m d0 <
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            Accept sample ∧ ¬ PointExplained sample) :=
      not_le.mp hnot
    apply hNoNew
    dsimp [Accept, PointExplained, raw] at hgt
    exact
      plowDimSection6FixedCoreCanonical_newHeavyCandidate_of_unexplainedPointMass_from_modifiedClaim1Raw
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A c hdegree_lt_one hClaim1Patched htheta_pos
        htheta_le_four hpatch_collision hgt
  have hPointUnexplained :
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ¬ PointExplained sample) ≤
        (plowDimSection6Claim1RawLoss K F m d0 + degenerateListLoss) -
          (plowDimSection6SzipLoss F m d0 + degenerateListLoss) := by
    calc
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          Accept sample ∧ ¬ PointExplained sample)
          ≤ plowDimSection6Claim1RawLoss K F m d0 -
              plowDimSection6SzipLoss F m d0 := hPointUnexplained0
      _ = (plowDimSection6Claim1RawLoss K F m d0 + degenerateListLoss) -
          (plowDimSection6SzipLoss F m d0 + degenerateListLoss) := by
        ring
  have hFull :
      1 - (plowDimSection6Claim1RawLoss K F m d0 + degenerateListLoss) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          ¬ Accept sample ∨ PlaneExplained sample) :=
    reject_or_plane_explained_ge_of_point_obstructions
      (rawLoss := plowDimSection6Claim1RawLoss K F m d0 + degenerateListLoss)
      (pointLoss := plowDimSection6SzipLoss F m d0 + degenerateListLoss)
      Accept PointExplained PlaneExplained hPointLeak hPointUnexplained
  dsimp [Accept, PlaneExplained, raw, degenerateListLoss] at hFull ⊢
  simpa [plowDimSection6FixedCoreRawPlaneExplained] using hFull

end FixedCore

end

end
end PCP.MRLowDegree
