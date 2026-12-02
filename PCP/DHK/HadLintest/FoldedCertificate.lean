import PCP.DHK.HadLintest.FoldedEndpoint
import PCP.DHK.Hadamard.DistributionalSoundness

/-!
# Folded concrete Had-lintest certificate

This module turns the concrete folded list bound for DHK Lemma 6.11 (subspace vs. point
linearity testing, list-decoding soundness) into the certificate form used in the DHK
Hadamard distributional-soundness argument. The candidate set is the canonical heavy linear
list at threshold `δ^3`; the folded BLR inverse and the homogeneous coordinate random filler
are constructed here, not assumed.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest
open Probability Codes

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

/--
Canonical-heavy-list folded Had-lintest bound under the two field-loss
hypotheses that the probability proof uses: the raw conditioning
budget and the homogeneous random-filler square-root budget.

This is the same concrete folded BLR/random-filler bound as the
`fieldPowerBudget` theorem below, but without collapsing the hypotheses to the
stronger `1 / |F| ≤ δ^8 / 16` sufficient condition.
-/
theorem linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (A : LinTestOracle F m) :
    linTestOutsideListAcceptProb f A (heavyLinearCandidates f (δ ^ (3 : ℕ))) ≤
      2 * δ := by
  classical
  rcases exists_homogeneousHadamardFillerData_of_coordinate_inv_sqrt_field_card_bound
      (F := F) (m := m) hm hDir with
    ⟨Fill, hfill, hFill⟩
  refine
    linTestOutside_heavyLinearCandidates_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler
      (Inv := foldedLinTestInverseBLRContract (F := F) m)
      (Fill := Fill) (f := f)
      hf hfill hδ_pos ?_ A
  rw [hFill]
  have hInv_loss :
      (foldedLinTestInverseBLRContract (F := F) m).loss ≤
        2 / (Fintype.card F : ℝ) := by
    dsimp [foldedLinTestInverseBLRContract,
      foldedLinTestInverseBLRContractOfLocalLower,
      foldedLinTestInverseBLRContractOfFoldedBLRLinearityBounds]
    rfl
  calc
    (foldedLinTestInverseBLRContract (F := F) m).loss +
        (1 / (Fintype.card (HadAmbient F m) : ℝ) +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ)))
        ≤
          2 / (Fintype.card F : ℝ) +
            (1 / (Fintype.card (HadAmbient F m) : ℝ) +
              (1 / (Fintype.card F : ℝ) +
                1 / Real.sqrt (Fintype.card F : ℝ))) := by
          nlinarith
    _ ≤ 7 * δ ^ (3 : ℕ) :=
          foldedHomogeneousCoordinateRandomFiller_loss_le_seven_delta_cube
            (F := F) (m := m) hm hcard_delta hsqrt_delta

/--
Canonical-heavy-list version of the final folded concrete Had-lintest bound.

Unlike the list-valued statement in `PCP.DHK.HadLintest.FoldedEndpoint`, this
keeps the canonical heavy finset visible so it can be turned into a
`HadLintestCertificate`.
-/
theorem linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (A : LinTestOracle F m) :
    linTestOutsideListAcceptProb f A (heavyLinearCandidates f (δ ^ (3 : ℕ))) ≤
      2 * δ := by
  classical
  rcases fieldLosses_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hfield_power with
    ⟨_hfield_delta, hcard_delta, hsqrt_delta⟩
  rcases exists_homogeneousHadamardFillerData_of_coordinate_inv_sqrt_field_card_bound
      (F := F) (m := m) hm hDir with
    ⟨Fill, hfill, hFill⟩
  refine
    linTestOutside_heavyLinearCandidates_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler
      (Inv := foldedLinTestInverseBLRContract (F := F) m)
      (Fill := Fill) (f := f)
      hf hfill hδ_pos ?_ A
  rw [hFill]
  have hInv_loss :
      (foldedLinTestInverseBLRContract (F := F) m).loss ≤
        2 / (Fintype.card F : ℝ) := by
    dsimp [foldedLinTestInverseBLRContract,
      foldedLinTestInverseBLRContractOfLocalLower,
      foldedLinTestInverseBLRContractOfFoldedBLRLinearityBounds]
    rfl
  calc
    (foldedLinTestInverseBLRContract (F := F) m).loss +
        (1 / (Fintype.card (HadAmbient F m) : ℝ) +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ)))
        ≤
          2 / (Fintype.card F : ℝ) +
            (1 / (Fintype.card (HadAmbient F m) : ℝ) +
              (1 / (Fintype.card F : ℝ) +
                1 / Real.sqrt (Fintype.card F : ℝ))) := by
            nlinarith
    _ ≤ 7 * δ ^ (3 : ℕ) :=
          foldedHomogeneousCoordinateRandomFiller_loss_le_seven_delta_cube
            (F := F) (m := m) hm hcard_delta hsqrt_delta

omit [Fintype Fˣ] in
/--
Concrete heavy-list cardinality bound `|heavy list| ≤ 2 / δ³` under the Plotkin
field-size condition `1 / |F| ≤ δ⁶ / 4`.
-/
theorem heavyLinearCandidates_card_le_two_div_delta_cube_foldedConcrete
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4) :
    ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤ 2 / δ ^ (3 : ℕ) := by
  exact heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
    (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta

omit [Fintype Fˣ] in
/--
Concrete heavy-list cardinality bound under the single folded Had-lintest
field-power budget.
-/
theorem heavyLinearCandidates_card_le_two_div_delta_cube_foldedConcrete_fieldPowerBudget
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16) :
    ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤ 2 / δ ^ (3 : ℕ) := by
  rcases fieldLosses_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hfield_power with
    ⟨hfield_delta, _hcard_delta, _hsqrt_delta⟩
  exact heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
    (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta

/--
Concrete certificate form of DHK Lemma 6.11 for homogeneous folded Hadamard words.

The folded BLR inverse and the homogeneous filler are constructed here rather than
assumed. The side conditions are the folded input word,
positive dimension, the single field-power budget, and the coordinate
representative-space bound for the homogeneous random filler.
-/
def hadLintestCertificate_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
    (f : HadAmbient F m → F)
    (A : LinTestOracle F m)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    HadLintestCertificate
      (K := F) (V := HadAmbient F m) (Rand := LinTestSample F m) where
  delta := δ
  constant := 2
  point := LinTestSample.query
  accepts := linTestAccepts f A
  B := f
  candidates := heavyLinearCandidates f (δ ^ (3 : ℕ))
  delta_pos := hδ_pos
  constant_nonneg := by norm_num
  outsideListBound := by
    change
      eventProb (fun R : LinTestSample F m =>
        linTestOutsideListAccepts f A (heavyLinearCandidates f (δ ^ (3 : ℕ))) R) ≤
          2 * δ
    exact
      linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
        (F := F) (m := m) f hf hm hδ_pos hδ_le_one hfield_power hDir A
  card_bound := by
    exact heavyLinearCandidates_card_le_two_div_delta_cube_foldedConcrete_fieldPowerBudget
      (F := F) (m := m) f hδ_pos hδ_le_one hfield_power

/--
The folded concrete Had-lintest certificate, repackaged as an
`ExternalIngredients.ParametricHadamardLinearityListCertificate`, the form taken by
`PCP.DHK.Hadamard.DistributionalSoundness`.
-/
def parametricHadamardLinearityListCertificate_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
    (f : HadAmbient F m → F)
    (A : LinTestOracle F m)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    ExternalIngredients.ParametricHadamardLinearityListCertificate
      (LinTestSample F m)
      {L : HadAmbient F m →ₗ[F] F // L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
      F :=
  (hadLintestCertificate_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
    (F := F) (m := m) f A hf hm hδ_pos hδ_le_one hfield_power hDir).toParametricListCertificate

/--
Concrete bottom event for the folded Had-lintest heavy-list decoder.

This is the event called `fakeΠ = ⊥` in the DHK Hadamard soundness argument: either
the accepted sampled point misses the selected good sublist, or it matches
more than one selected good candidate.
-/
def foldedConcreteHadamardBottomCandidateEvent
    (f : HadAmbient F m → F)
    (A : LinTestOracle F m)
    {δ : ℝ}
    (Good :
      Finset {L : HadAmbient F m →ₗ[F] F //
        L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))})
    (R : LinTestSample F m) : Prop :=
  (linTestAccepts f A R ∧
      ListSoundness.missesGood Good
        (fun R : LinTestSample F m => f (LinTestSample.query R))
        (fun i :
            {L : HadAmbient F m →ₗ[F] F //
              L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))} =>
          fun R : LinTestSample F m => i.1 (LinTestSample.query R))
        R) ∨
    ListSoundness.multipleGoodMatch Good
      (fun R : LinTestSample F m => f (LinTestSample.query R))
      (fun i :
          {L : HadAmbient F m →ₗ[F] F //
            L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))} =>
        fun R : LinTestSample F m => i.1 (LinTestSample.query R))
      R

/--
Concrete folded Had-lintest error bound for DHK distributional soundness.

The statement uses the canonical heavy linear candidates and constructs the
folded concrete certificate for DHK Lemma 6.11 internally. It does not take an
`ExternalIngredients.ParametricHadamardLinearityListCertificate` as input; the remaining
hypotheses are the bad-candidate, pair-collision and local-error estimates for the concrete
heavy list.
-/
theorem foldedConcreteHadamardError_bound_of_budget_fieldPower
    (f : HadAmbient F m → F)
    (A : LinTestOracle F m)
    {δ δBad μ δLocal : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (Good :
      Finset {L : HadAmbient F m →ₗ[F] F //
        L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))})
    (LocalBad :
      {L : HadAmbient F m →ₗ[F] F //
        L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))} →
        LinTestSample F m → Prop)
    (hBad : ∀ i :
        {L : HadAmbient F m →ₗ[F] F //
          L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))},
      i ∉ Good →
        eventProb
          (fun R : LinTestSample F m =>
            linTestAccepts f A R ∧ f (LinTestSample.query R) =
              i.1 (LinTestSample.query R)) ≤
          δBad)
    (hAgree : ∀ i j :
        {L : HadAmbient F m →ₗ[F] F //
          L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))},
      i ∈ Good → j ∈ Good → i ≠ j →
        eventProb
          (fun R : LinTestSample F m =>
            i.1 (LinTestSample.query R) = j.1 (LinTestSample.query R)) ≤
          μ)
    (hLocal : ∀ i, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hδBad_nonneg : 0 ≤ δBad)
    (hμ_nonneg : 0 ≤ μ)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun R : LinTestSample F m =>
        foldedConcreteHadamardBottomCandidateEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) * μ +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  classical
  let Candidate :=
    {L : HadAmbient F m →ₗ[F] F // L ∈ heavyLinearCandidates f (δ ^ (3 : ℕ))}
  let C :=
    parametricHadamardLinearityListCertificate_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
      (F := F) (m := m) f A hf hm hδ_pos hδ_le_one hfield_power hDir
  let L : ℝ := 2 / δ ^ (3 : ℕ)
  have hBadC : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : LinTestSample F m =>
        C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ δBad := by
    intro i hi
    change
      eventProb
          (fun R : LinTestSample F m =>
            linTestAccepts f A R ∧ f (LinTestSample.query R) =
              i.1 (LinTestSample.query R)) ≤
        δBad
    exact hBad i hi
  have hAgreeC : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : LinTestSample F m =>
        C.candidateValue i R = C.candidateValue j R) ≤ μ := by
    intro i j hi hj hij
    change
      eventProb
          (fun R : LinTestSample F m =>
            i.1 (LinTestSample.query R) = j.1 (LinTestSample.query R)) ≤
        μ
    exact hAgree i j hi hj hij
  have hCard : (Fintype.card Candidate : ℝ) ≤ L := by
    have hheavy :
        ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤ 2 / δ ^ (3 : ℕ) :=
      heavyLinearCandidates_card_le_two_div_delta_cube_foldedConcrete_fieldPowerBudget
        (F := F) (m := m) f hδ_pos hδ_le_one hfield_power
    have hcard_eq :
        Fintype.card Candidate = (heavyLinearCandidates f (δ ^ (3 : ℕ))).card := by
      dsimp [Candidate]
      exact Fintype.card_coe (heavyLinearCandidates f (δ ^ (3 : ℕ)))
    simpa [L, hcard_eq] using hheavy
  have hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ L := by
    have hsub : Fintype.card {i : Candidate // i ∉ Good} ≤ Fintype.card Candidate :=
      Fintype.card_subtype_le (fun i : Candidate => i ∉ Good)
    exact le_trans (by exact_mod_cast hsub) hCard
  have hGoodCard : (Good.card : ℝ) ≤ L := by
    have hsub : Good.card ≤ Fintype.card Candidate := Finset.card_le_univ Good
    exact le_trans (by exact_mod_cast hsub) hCard
  have hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ (2 : ℕ) := by
    have hpair_nat : Good.offDiag.card ≤ Good.card * Good.card := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le (Good.card * Good.card) Good.card
    have hpair_real : (Good.offDiag.card : ℝ) ≤ (Good.card : ℝ) * (Good.card : ℝ) := by
      exact_mod_cast hpair_nat
    have hpair_sq : (Good.offDiag.card : ℝ) ≤ (Good.card : ℝ) ^ (2 : ℕ) := by
      nlinarith
    have hL_nonneg : 0 ≤ L := by
      dsimp [L]
      positivity
    nlinarith
  have hmain := C.hadamardError_bound_of_budget Good LocalBad hBadC hAgreeC hLocal
    hBadCard hGoodCard hPairCard hδBad_nonneg hμ_nonneg hδLocal_nonneg
  change
    eventProb (fun R : LinTestSample F m =>
        foldedConcreteHadamardBottomCandidateEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ + L * δBad + L ^ (2 : ℕ) * μ + L * δLocal
  simpa [C, L, foldedConcreteHadamardBottomCandidateEvent,
    ExternalIngredients.ParametricHadamardLinearityListCertificate.bottomCandidateEvent,
    parametricHadamardLinearityListCertificate_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget,
    hadLintestCertificate_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget,
    HadLintestCertificate.toParametricListCertificate]
    using hmain

end HadLintest

end

end PCP.DHK
