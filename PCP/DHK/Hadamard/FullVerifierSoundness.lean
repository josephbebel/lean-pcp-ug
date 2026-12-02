import PCP.DHK.Hadamard.VerifierEndpoint

/-!
# Hadamard soundness on the full verifier randomness

The union bound in the proof of DHK Lemma 6.10 (Dinur–Harsha–Kindler, distributional soundness of
the Hadamard decoder), on the full randomness of the verifier: a plane-vs-point sample, the
multiplication-test vectors and the initial-verifier randomness. The list is the heavy linear list
of the folded list bound (DHK Lemma 6.11) and `Good` is the sublist `L*`.

A candidate outside `L*` is charged only on the event that the full verifier accepts and the
candidate explains the sampled point. A bound by the plane-vs-point acceptance alone,
`Pr[the test accepts and B(x) = g_i(x)]`, would be stronger than Lemma 6.10 needs and is not what
DHK Lemma 6.12 provides. On the full-verifier event, the multiplication or initial-verifier case of
Lemma 6.12 bounds it by `2 / |F|`, up to the event that the local view disagrees with the
candidate at a query point
(`foldedConcreteBadCandidateAccept_prob_le_two_div_card_add_viewDisagreement`).
-/

namespace PCP.DHK
namespace Hadamard
open Codes Probability Codes.Hadamard

open scoped BigOperators

noncomputable section

variable {ι F Rand : Type*} {m : ℕ}

/-- The value of the point table `f` at the queried point of the plane-vs-point component of a
verifier sample. -/
def foldedConcreteFullVerifierObserved
    [Field F] [Fintype F]
    (f : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : F :=
  f (HadLintest.LinTestSample.query R.lintest)

/-- The value of a heavy linear candidate at the queried point of the plane-vs-point component of a
verifier sample. -/
def foldedConcreteFullVerifierCandidateValue
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : F :=
  i.1 (HadLintest.LinTestSample.query R.lintest)

/--
The bad event of DHK Lemma 6.10 for the full verifier:

* the full verifier accepts but the observed point value matches no good candidate;
* or two good candidates both match the observed point value;
* or some good candidate's local-bad event occurs.
-/
def foldedConcreteFullVerifierPaperBadEvent
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (f : HadLintest.HadAmbient F m → F)
    {δ : ℝ}
    (FullAccept : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  (FullAccept R ∧
      ListSoundness.missesGood Good
        (foldedConcreteFullVerifierObserved (m := m) f)
        (foldedConcreteFullVerifierCandidateValue (m := m) (f := f))
        R) ∨
    ListSoundness.multipleGoodMatch Good
      (foldedConcreteFullVerifierObserved (m := m) f)
      (foldedConcreteFullVerifierCandidateValue (m := m) (f := f))
      R ∨
    ListSoundness.goodIndexedEvent Good LocalBad R

/--
The bad event of DHK Lemma 6.10 has probability at most

`2δ + (2 / δ³) δBad + (2 / δ³)² · 2 / |F| + (2 / δ³) δLocal`,

under the hypotheses of the folded list bound, if full acceptance implies plane-vs-point
acceptance, every accepting sample on which a bad candidate `i` explains the point value lies in
`BadLocal i` (`hBadSubset`), and `BadLocal i` and `LocalBad i` have probability at most `δBad`
and `δLocal`.
-/
theorem foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidateBounds
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δBad δLocal : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (FullAccept : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (BadLocal LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hBadSubset :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            BadLocal i R)
    (hBad :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good → eventProb (BadLocal i) ≤ δBad)
    (hLocal : ∀ i, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Rand) f FullAccept Good LocalBad)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  classical
  let Candidate := FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ
  let observed : FoldedConcreteQFVerifierSample ι F m Rand → F :=
    foldedConcreteFullVerifierObserved (m := m) f
  let candidateValue : Candidate → FoldedConcreteQFVerifierSample ι F m Rand → F :=
    foldedConcreteFullVerifierCandidateValue (m := m) (f := f)
  let lineOutside : HadLintest.LinTestSample F m → Prop :=
    fun R =>
      HadLintest.linTestAccepts f A R ∧
        ListSoundness.missesAll
          (fun R : HadLintest.LinTestSample F m =>
            f (HadLintest.LinTestSample.query R))
          (fun i : Candidate =>
            fun R : HadLintest.LinTestSample F m =>
              i.1 (HadLintest.LinTestSample.query R))
          R
  have hlineOutside :
      eventProb lineOutside ≤ 2 * δ := by
    have hmain :=
      HadLintest.linTestOutside_heavyLinearCandidates_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
        (F := F) (m := m) f hf hm hδ_pos hδ_le_one hfield_power hDir A
    have hevent :
        lineOutside =
          fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestOutsideListAccepts f A
              (HadLintest.heavyLinearCandidates f (δ ^ (3 : ℕ))) R := by
      funext R
      apply propext
      constructor
      · intro hR
        rcases hR with ⟨haccept, hall⟩
        refine ⟨haccept, ?_⟩
        intro L hL
        exact hall ⟨L, hL⟩
      · intro hR
        rcases hR with ⟨haccept, hall⟩
        refine ⟨haccept, ?_⟩
        intro i
        exact hall i.1 i.2
    simpa [HadLintest.linTestOutsideListAcceptProb, hevent] using hmain
  have hList :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          FullAccept R ∧ ListSoundness.missesAll observed candidateValue R)
        ≤ 2 * δ := by
    have hsubset :
        ∀ R : FoldedConcreteQFVerifierSample ι F m Rand,
          FullAccept R ∧ ListSoundness.missesAll observed candidateValue R →
            lineOutside R.lintest := by
      intro R hR
      refine ⟨hFullAccept_lintest R hR.1, ?_⟩
      intro i
      exact hR.2 i
    have hmono :
        eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
            FullAccept R ∧ ListSoundness.missesAll observed candidateValue R) ≤
          eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
            lineOutside R.lintest) :=
      eventProb_mono hsubset
    have hproj :
        eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
            lineOutside R.lintest) =
          eventProb lineOutside := by
      simpa [FoldedConcreteQFVerifierSample, FoldedConcreteQFVerifierSample.lintest]
        using
          eventProb_prod_fst_eq
            (A := HadLintest.LinTestSample F m)
            (B := ((ι → F) × (ι → F)) × Rand)
            lineOutside
    exact hmono.trans (hproj.trans_le hlineOutside)
  have hBadFull :
      ∀ i : Candidate, i ∉ Good →
        eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          FullAccept R ∧ observed R = candidateValue i R) ≤ δBad := by
    intro i hi
    exact
      (eventProb_mono
        (fun R hR => hBadSubset i hi R hR.1 hR.2)).trans
        (hBad i hi)
  have hAgree :
      ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
        eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          candidateValue i R = candidateValue j R) ≤
          2 / (Fintype.card F : ℝ) := by
    intro i j _hi _hj hij
    have hijLinear : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    have hline :
        eventProb (fun R : HadLintest.LinTestSample F m =>
            i.1 (HadLintest.LinTestSample.query R) =
              j.1 (HadLintest.LinTestSample.query R)) ≤
          2 / (Fintype.card F : ℝ) :=
      linTestSample_query_linearMap_agreement_eventProb_le_two_div_card
        (F := F) (m := m) i.1 j.1 hijLinear
    have hproj :
        eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
            candidateValue i R = candidateValue j R) =
          eventProb (fun R : HadLintest.LinTestSample F m =>
            i.1 (HadLintest.LinTestSample.query R) =
              j.1 (HadLintest.LinTestSample.query R)) := by
      simpa [candidateValue, foldedConcreteFullVerifierCandidateValue,
        FoldedConcreteQFVerifierSample, FoldedConcreteQFVerifierSample.lintest]
        using
          eventProb_prod_fst_eq
            (A := HadLintest.LinTestSample F m)
            (B := ((ι → F) × (ι → F)) × Rand)
            (fun R : HadLintest.LinTestSample F m =>
              i.1 (HadLintest.LinTestSample.query R) =
                j.1 (HadLintest.LinTestSample.query R))
    exact hproj.trans_le hline
  let L : ℝ := 2 / δ ^ (3 : ℕ)
  have hCard : (Fintype.card Candidate : ℝ) ≤ L := by
    have hheavy :
        ((HadLintest.heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤ L := by
      dsimp [L]
      exact
        HadLintest.heavyLinearCandidates_card_le_two_div_delta_cube_foldedConcrete_fieldPowerBudget
          (F := F) (m := m) f hδ_pos hδ_le_one hfield_power
    have hcard_eq :
        Fintype.card Candidate =
          (HadLintest.heavyLinearCandidates f (δ ^ (3 : ℕ))).card := by
      dsimp [Candidate, FoldedConcreteQuadraticCandidate]
      exact Fintype.card_coe (HadLintest.heavyLinearCandidates f (δ ^ (3 : ℕ)))
    simpa [hcard_eq] using hheavy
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
  have hbottom :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          (FullAccept R ∧ ListSoundness.missesGood Good observed candidateValue R) ∨
            ListSoundness.multipleGoodMatch Good observed candidateValue R)
        ≤ 2 * δ + L * δBad + L ^ (2 : ℕ) * (2 / (Fintype.card F : ℝ)) := by
    have hmain :=
      ListSoundness.accepting_missesGood_or_multipleGoodMatch_prob_le
        FullAccept Good observed candidateValue hList hBadFull hAgree
    have hbad :
        (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad ≤ L * δBad :=
      mul_le_mul_of_nonneg_right hBadCard hδBad_nonneg
    have hpair :
        (Good.offDiag.card : ℝ) * (2 / (Fintype.card F : ℝ)) ≤
          L ^ (2 : ℕ) * (2 / (Fintype.card F : ℝ)) :=
      mul_le_mul_of_nonneg_right hPairCard
        (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    nlinarith
  have hlocal :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          ListSoundness.goodIndexedEvent Good LocalBad R) ≤
        L * δLocal := by
    have hlocal0 :=
      ListSoundness.goodIndexedEvent_prob_le_card_mul Good LocalBad hLocal
    have hlocalBudget : (Good.card : ℝ) * δLocal ≤ L * δLocal :=
      mul_le_mul_of_nonneg_right hGoodCard hδLocal_nonneg
    exact hlocal0.trans hlocalBudget
  have hor :=
    eventProb_or_le
      (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        (FullAccept R ∧ ListSoundness.missesGood Good observed candidateValue R) ∨
          ListSoundness.multipleGoodMatch Good observed candidateValue R)
      (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        ListSoundness.goodIndexedEvent Good LocalBad R)
  have hevent :
      (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Rand) f FullAccept Good LocalBad R) =
        fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          ((FullAccept R ∧ ListSoundness.missesGood Good observed candidateValue R) ∨
            ListSoundness.multipleGoodMatch Good observed candidateValue R) ∨
            ListSoundness.goodIndexedEvent Good LocalBad R := by
    funext R
    apply propext
    constructor
    · intro hR
      rcases hR with hmiss | hmulti | hlocal
      · exact Or.inl (Or.inl hmiss)
      · exact Or.inl (Or.inr hmulti)
      · exact Or.inr hlocal
    · intro hR
      rcases hR with hbottom | hlocal
      · rcases hbottom with hmiss | hmulti
        · exact Or.inl hmiss
        · exact Or.inr (Or.inl hmulti)
      · exact Or.inr (Or.inr hlocal)
  change
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Rand) f FullAccept Good LocalBad R)
      ≤ 2 * δ + (2 / δ ^ (3 : ℕ)) * δBad +
        (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) * (2 / (Fintype.card F : ℝ)) +
          (2 / δ ^ (3 : ℕ)) * δLocal
  rw [hevent]
  change
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        ((FullAccept R ∧ ListSoundness.missesGood Good observed candidateValue R) ∨
          ListSoundness.multipleGoodMatch Good observed candidateValue R) ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ + L * δBad +
        L ^ (2 : ℕ) * (2 / (Fintype.card F : ℝ)) + L * δLocal
  exact hor.trans (by nlinarith)

/--
The bound on the bad event of DHK Lemma 6.10 with bad-candidate term `2 / |F|`, when each bad
candidate is in the multiplication or the initial-verifier case of DHK Lemma 6.12 for its event
`BadLocal i`, and `BadLocal i` contains the accepting samples on which `i` explains the point
value.
-/
theorem foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidateQFBranch
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δLocal : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (FullAccept : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (BadLocal LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hBadSubset :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            BadLocal i R)
    (hBadBranch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          foldedConcreteCandidateUsesMulBranch coord i (BadLocal i) ∨
            foldedConcreteCandidateUsesInitialBranch coord i V inst (BadLocal i))
    (hLocal : ∀ i, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Rand) f FullAccept Good LocalBad)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  refine
    foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidateBounds
      (F := F) (m := m) (Rand := Rand) f A hf hm hδ_pos hδ_le_one
      hfield_power hDir FullAccept Good BadLocal LocalBad hFullAccept_lintest
      hBadSubset ?_ hLocal ?_ hδLocal_nonneg
  · intro i hi
    exact
      fullVerifierLocalBad_le_two_div_card_of_candidateQFBranch
        (F := F) (m := m) (Rand := Rand) (coord := coord) i V inst
        (BadLocal i) (hBadBranch i hi)
  · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)

/--
The bound on the bad event of DHK Lemma 6.10 with bad-candidate term `2 / |F|`, when each bad
candidate is not a quadratic-Hadamard codeword or encodes an invalid proof, and on every accepting
sample on which it explains the point value the local view passes both checks and agrees with it
at `u₁, u₂, u₃, z`.
-/
theorem foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidateActualQFView
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δLocal : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (FullAccept : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hBadCandidateView :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteQFViewAccepts coord (localView i R) V inst R ∧
              foldedConcreteCandidateMatchesQFView coord i (localView i R) V inst R)
    (hBadCandidateBranch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          foldedConcreteCandidateVector coord i ≠
              quadraticHadamardVector
                (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
            ∃ π : Proof,
              ¬ V.validProof inst π ∧
                foldedConcreteCandidateVector coord i =
                  quadraticHadamardVector (V.proofVector π))
    (hLocal : ∀ i, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Rand) f FullAccept Good LocalBad)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  classical
  let Candidate := FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ
  let BadLocal : Candidate → FoldedConcreteQFVerifierSample ι F m Rand → Prop :=
    fun i R => foldedConcreteActualQFLocalBad coord A i V inst (localView i) R
  refine
    foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidateQFBranch
      (F := F) (m := m) (Rand := Rand) coord V inst f A hf hm hδ_pos
      hδ_le_one hfield_power hDir FullAccept Good BadLocal LocalBad
      hFullAccept_lintest ?_ ?_ hLocal hδLocal_nonneg
  · intro i hi R haccept hmatch
    refine ⟨hFullAccept_lintest R haccept, ?_, ?_⟩
    · simpa [foldedConcreteFullVerifierObserved,
        foldedConcreteFullVerifierCandidateValue] using hmatch
    · exact hBadCandidateView i hi R haccept hmatch
  · intro i hi
    rcases hBadCandidateBranch i hi with hmul | hinit
    · exact Or.inl
        (foldedConcreteCandidateUsesMulBranch_of_viewMulCheck
          (F := F) (m := m) (Rand := Rand) coord i (BadLocal i) (localView i)
          hmul (fun R hR => ⟨hR.2.2.1.1, hR.2.2.2.1⟩))
    · rcases hinit with ⟨π, hinvalid, hvec⟩
      exact Or.inr
        (foldedConcreteCandidateUsesInitialBranch_of_viewInitialCheck
          (F := F) (m := m) coord i V inst (BadLocal i) (localView i)
          π hinvalid hvec (fun R hR => ⟨hR.2.2.1.2, hR.2.2.2.2⟩))

/--
The local view disagrees with the candidate `i` at one of the query points `u₁, u₂, u₃, z`.

In the proof of DHK Lemma 6.12, when a check on the candidate's values fails but the local view
passes it, the local linear answer differs from the candidate's restriction to the sampled
subspace; this is the formal version of that event.
-/
def foldedConcreteCandidateQFViewDisagrees
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (localView :
      FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  ¬ foldedConcreteCandidateMatchesQFView coord i (localView R) V inst R

/--
The case split of DHK Lemma 6.12 for one bad candidate: if the candidate is not a
quadratic-Hadamard codeword or encodes an invalid proof, and the local view passes both checks
whenever the full verifier accepts and the candidate explains the point value, then that event has
probability at most `2 / |F| + δDisagree`, where `δDisagree` bounds the same event intersected with
a disagreement of the local view with the candidate. In the paper the disagreement term is bounded
by the consistency of the local view with the point table.
-/
theorem foldedConcreteBadCandidateAccept_prob_le_two_div_card_add_viewDisagreement
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    {δ δDisagree : ℝ}
    {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (FullAccept : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hViewAccepts :
      ∀ R, FullAccept R →
        foldedConcreteFullVerifierObserved (m := m) f R =
          foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
        foldedConcreteQFViewAccepts coord (localView R) V inst R)
    (hBranch :
      foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
        ∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i =
              quadraticHadamardVector (V.proofVector π))
    (hDisagree :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          FullAccept R ∧
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R ∧
            foldedConcreteCandidateQFViewDisagrees
              (F := F) (m := m) (Rand := Rand) coord i V inst localView R)
        ≤ δDisagree) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        FullAccept R ∧
          foldedConcreteFullVerifierObserved (m := m) f R =
            foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R)
      ≤ 2 / (Fintype.card F : ℝ) + δDisagree := by
  classical
  let E : FoldedConcreteQFVerifierSample ι F m Rand → Prop :=
    fun R =>
      FullAccept R ∧
        foldedConcreteFullVerifierObserved (m := m) f R =
          foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R
  let D : FoldedConcreteQFVerifierSample ι F m Rand → Prop :=
    fun R =>
      FullAccept R ∧
        foldedConcreteFullVerifierObserved (m := m) f R =
          foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R ∧
        foldedConcreteCandidateQFViewDisagrees
          (F := F) (m := m) (Rand := Rand) coord i V inst localView R
  have hD : eventProb D ≤ δDisagree := by
    simpa [D] using hDisagree
  rcases hBranch with hmul | hinit
  · have hsubset :
        ∀ R, E R →
          foldedConcreteCandidateMulZeroEvent coord i R ∨ D R := by
      intro R hR
      by_cases hmatch : foldedConcreteCandidateMatchesQFView coord i (localView R) V inst R
      · exact Or.inl
          (foldedConcreteCandidateMulZeroEvent_of_viewMulCheck
            (F := F) (m := m) (Rand := Rand) coord i (localView R) R
            (hViewAccepts R hR.1 hR.2).1 hmatch.1)
      · exact Or.inr ⟨hR.1, hR.2, hmatch⟩
    have hzero :
        eventProb (foldedConcreteCandidateMulZeroEvent (Rand := Rand) coord i) ≤
          2 / (Fintype.card F : ℝ) :=
      foldedConcreteCandidate_mulZero_fullVerifier_eventProb_le_two_div_card_of_ne
        (F := F) (m := m) (Rand := Rand) coord i hmul
    have hmain :=
      (eventProb_mono hsubset).trans
        ((eventProb_or_le
          (foldedConcreteCandidateMulZeroEvent (Rand := Rand) coord i)
          D).trans (add_le_add hzero hD))
    simpa [E] using hmain
  · rcases hinit with ⟨π, hinvalid, hvec⟩
    have hsubset :
        ∀ R, E R →
          foldedConcreteCandidateInitialZeroEvent coord i V inst R ∨ D R := by
      intro R hR
      by_cases hmatch : foldedConcreteCandidateMatchesQFView coord i (localView R) V inst R
      · exact Or.inl
          (foldedConcreteCandidateInitialZeroEvent_of_viewInitialCheck
            (F := F) (m := m) coord i (localView R) V inst R
            (hViewAccepts R hR.1 hR.2).2 hmatch.2)
      · exact Or.inr ⟨hR.1, hR.2, hmatch⟩
    have hzero :
        eventProb (foldedConcreteCandidateInitialZeroEvent (m := m) coord i V inst) ≤
          2 / (Fintype.card F : ℝ) :=
      foldedConcreteCandidate_initialZero_fullVerifier_eventProb_le_two_div_card
        (F := F) (m := m) (coord := coord) i V hinvalid hvec
    have hmain :=
      (eventProb_mono hsubset).trans
        ((eventProb_or_le
          (foldedConcreteCandidateInitialZeroEvent (m := m) coord i V inst)
          D).trans (add_le_add hzero hD))
    simpa [E] using hmain

/--
The bound on the bad event of DHK Lemma 6.10 with bad-candidate term `2 / |F| + δDisagree`, from
the case split of DHK Lemma 6.12 for each candidate outside `L*`:

`2δ + (2 / δ³)(2 / |F| + δDisagree) + (2 / δ³)² · 2 / |F| + (2 / δ³) δLocal`.
-/
theorem foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidateQFLinearSoundness
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δDisagree δLocal : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (FullAccept : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hBadCandidateViewAccepts :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteQFViewAccepts coord (localView i R) V inst R)
    (hBadCandidateBranch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          foldedConcreteCandidateVector coord i ≠
              quadraticHadamardVector
                (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
            ∃ π : Proof,
              ¬ V.validProof inst π ∧
                foldedConcreteCandidateVector coord i =
                  quadraticHadamardVector (V.proofVector π))
    (hBadCandidateDisagree :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ Good →
          eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
              FullAccept R ∧
                foldedConcreteFullVerifierObserved (m := m) f R =
                  foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R ∧
                foldedConcreteCandidateQFViewDisagrees
                  (F := F) (m := m) (Rand := Rand) coord i V inst (localView i) R)
            ≤ δDisagree)
    (hLocal : ∀ i, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hδDisagree_nonneg : 0 ≤ δDisagree)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Rand) f FullAccept Good LocalBad)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) *
          (2 / (Fintype.card F : ℝ) + δDisagree) +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  classical
  let Candidate := FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ
  let BadLocal : Candidate → FoldedConcreteQFVerifierSample ι F m Rand → Prop :=
    fun i R =>
      FullAccept R ∧
        foldedConcreteFullVerifierObserved (m := m) f R =
          foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R
  refine
    foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidateBounds
      (F := F) (m := m) (Rand := Rand) f A
      (δBad := 2 / (Fintype.card F : ℝ) + δDisagree)
      (δLocal := δLocal)
      hf hm hδ_pos hδ_le_one hfield_power hDir FullAccept Good BadLocal
      LocalBad hFullAccept_lintest ?_ ?_ hLocal ?_ hδLocal_nonneg
  · intro i _hi R haccept hmatch
    exact ⟨haccept, hmatch⟩
  · intro i hi
    exact
      foldedConcreteBadCandidateAccept_prob_le_two_div_card_add_viewDisagreement
        (F := F) (m := m) (Rand := Rand) (coord := coord) V inst i FullAccept
        (localView i) (hBadCandidateViewAccepts i hi)
        (hBadCandidateBranch i hi) (hBadCandidateDisagree i hi)
  · exact add_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) hδDisagree_nonneg

end

end Hadamard
end PCP.DHK
