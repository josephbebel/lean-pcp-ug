import PCP.Verifier.Query
import PCP.ABSSW.Algorithm8.Corrected.Completeness
import PCP.ABSSW.Algorithm8.Corrected.ConstantSoundness
import PCP.ABSSW.Algorithm8.Corrected.QuerySchedule

/-!
# The corrected Algorithm 8 as a finite query PCP verifier

This file presents the corrected Algorithm 8 (Section 7 of
Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic proof of the PCP theorem*,
ECCC TR26-134) as a `QueryPCPVerifier`: proofs are bit strings of length
`algorithm8CorrectedProofSize`, the verifier makes `20c + 131` one-bit queries given by the query
schedule `Algorithm8CorrectedGlobalAccess`, and it accepts a string of answers when the answers
agree with some binary proof that the verifier does not reject. Since the rejection decision
depends only on the scheduled positions, this is the same as not rejecting the queried proof
(`algorithm8CorrectedLocalAccept_localView_iff`). The main results are completeness
(`exists_algorithm8CorrectedFiniteVerifier_accepts_of_coloring_data`) and soundness
(`exists_pos_algorithm8CorrectedFiniteVerifier_soundness_of_not_gridThreeColorable`).
-/

namespace PCP.ABSSW
section

open PCP

noncomputable section

variable {F : Type*} [Field F]

/-- The number of bits in a binary proof for the corrected Algorithm 8 (the cardinality of
`Algorithm8CorrectedProofIndex`). -/
noncomputable def algorithm8CorrectedProofSize (m m1 c t : ℕ) [Fintype F] : ℕ := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    algorithm8CorrectedProofIndexFintype m m1 c t
  exact Fintype.card (Algorithm8CorrectedProofIndex (F := F) m m1 c t)

/-- An enumeration of the proof positions `Algorithm8CorrectedProofIndex` by
`Fin (algorithm8CorrectedProofSize m m1 c t)`. -/
noncomputable def algorithm8CorrectedProofIndexEquivFin (m m1 c t : ℕ) [Fintype F] :
    Algorithm8CorrectedProofIndex (F := F) m m1 c t ≃
      Fin (algorithm8CorrectedProofSize (F := F) m m1 c t) := by
  letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  letI : Fintype (DegreeHadamardQuery t 3) := degreeHadamardQueryFintype t 3
  letI : Fintype (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    algorithm8CorrectedProofIndexFintype m m1 c t
  exact Fintype.equivFin _

/-- An enumeration of the `20c + 131` entries of the query schedule
`Algorithm8CorrectedGlobalAccess c t`. -/
noncomputable def algorithm8CorrectedGlobalAccessEquivFin (c t : ℕ) :
    Algorithm8CorrectedGlobalAccess c t ≃ Fin (20 * c + 131) :=
  (Fintype.equivFin _).trans
    (Fin.castOrderIso (card_algorithm8CorrectedGlobalAccess c t)).toEquiv

/-- A bit of `ZMod 2` as an element of the one-bit answer alphabet `Fin (2 ^ 1)`. -/
def algorithm8CorrectedBitToAnswer (b : ZMod 2) : Fin (2 ^ 1) :=
  ⟨b.val, by simpa using b.val_lt⟩

/-- An element of the one-bit answer alphabet `Fin (2 ^ 1)` as a bit of `ZMod 2`. -/
def algorithm8CorrectedBitOfAnswer (b : Fin (2 ^ 1)) : ZMod 2 :=
  (b.val : ZMod 2)

theorem algorithm8CorrectedBitToAnswer_injective :
    Function.Injective algorithm8CorrectedBitToAnswer := by
  intro a b hab
  apply ZMod.val_injective 2
  simpa [algorithm8CorrectedBitToAnswer] using congrArg Fin.val hab

theorem algorithm8CorrectedBitToAnswer_ofAnswer (b : Fin (2 ^ 1)) :
    algorithm8CorrectedBitToAnswer (algorithm8CorrectedBitOfAnswer b) = b := by
  fin_cases b <;> rfl

theorem algorithm8CorrectedBitOfAnswer_toAnswer (b : ZMod 2) :
    algorithm8CorrectedBitOfAnswer (algorithm8CorrectedBitToAnswer b) = b := by
  apply ZMod.val_injective 2
  change b.val % 2 = b.val
  exact Nat.mod_eq_of_lt b.val_lt

/-- The binary proof for the corrected Algorithm 8 encoded by a one-bit `QueryProof`. -/
noncomputable def algorithm8CorrectedProofOfQueryProof {m m1 c t : ℕ} [Fintype F]
    (proof : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1) :
    Algorithm8CorrectedProof (F := F) m m1 c t :=
  fun i => algorithm8CorrectedBitOfAnswer
    (proof (algorithm8CorrectedProofIndexEquivFin (F := F) m m1 c t i))

/-- The one-bit `QueryProof` encoding a binary proof for the corrected Algorithm 8. -/
noncomputable def algorithm8CorrectedQueryProofOfLiteralProof {m m1 c t : ℕ} [Fintype F]
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1 :=
  fun i => algorithm8CorrectedBitToAnswer
    (proof ((algorithm8CorrectedProofIndexEquivFin (F := F) m m1 c t).symm i))

theorem algorithm8CorrectedProofOfQueryProof_queryProofOfLiteralProof
    {m m1 c t : ℕ} [Fintype F]
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    algorithm8CorrectedProofOfQueryProof
      (algorithm8CorrectedQueryProofOfLiteralProof proof) = proof := by
  funext i
  simp [algorithm8CorrectedProofOfQueryProof,
    algorithm8CorrectedQueryProofOfLiteralProof,
    algorithm8CorrectedBitOfAnswer_toAnswer]

/-- The proof position read by the `q`-th entry of the query schedule on the random tape `s`. -/
noncomputable def algorithm8CorrectedQueryPosition {m m1 c t : ℕ} [Fintype F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (s : Algorithm8Sample (F := F) m m1 c t)
    (q : Fin (20 * c + 131)) :
    Fin (algorithm8CorrectedProofSize (F := F) m m1 c t) :=
  algorithm8CorrectedProofIndexEquivFin (F := F) m m1 c t
    (Algorithm8CorrectedGlobalAccess.eval H basis zeta edgeIndicator s
      ((algorithm8CorrectedGlobalAccessEquivFin c t).symm q))

/-- The local decision: the answers to the scheduled queries on the tape `s` are accepted when
they agree with some binary proof at every scheduled position and the corrected verifier does not
reject that proof on `s`. -/
def algorithm8CorrectedLocalAccept {m m1 c t : ℕ} [Fintype F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (s : Algorithm8Sample (F := F) m m1 c t)
    (answers : Fin (20 * c + 131) → Fin (2 ^ 1)) : Prop :=
  ∃ proof : Algorithm8CorrectedProof (F := F) m m1 c t,
    (∀ q : Algorithm8CorrectedGlobalAccess c t,
      algorithm8CorrectedBitToAnswer
        (proof (q.eval H basis zeta edgeIndicator s)) =
        answers (algorithm8CorrectedGlobalAccessEquivFin c t q)) ∧
    ¬ algorithm8CorrectedGlobalRejectOfProof H basis zeta edgeIndicator proof s

/-- On the answers a `QueryProof` gives to the scheduled queries, the local decision accepts if and
only if the corrected Algorithm 8 does not reject the decoded binary proof. -/
theorem algorithm8CorrectedLocalAccept_localView_iff
    {m m1 c t : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (s : Algorithm8Sample (F := F) m m1 c t)
    (pi : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1) :
    algorithm8CorrectedLocalAccept H basis zeta edgeIndicator s
      (fun q => pi (algorithm8CorrectedQueryPosition H basis zeta edgeIndicator s q)) ↔
      ¬ algorithm8CorrectedGlobalRejectOfProof H basis zeta edgeIndicator
        (algorithm8CorrectedProofOfQueryProof pi) s := by
  constructor
  · rintro ⟨proof, hbits, haccept⟩ hreject
    have hagree : ∀ q : Algorithm8CorrectedGlobalAccess c t,
        proof (q.eval H basis zeta edgeIndicator s) =
          algorithm8CorrectedProofOfQueryProof pi (q.eval H basis zeta edgeIndicator s) := by
      intro q
      apply algorithm8CorrectedBitToAnswer_injective
      rw [hbits q]
      symm
      simpa [algorithm8CorrectedProofOfQueryProof, algorithm8CorrectedQueryPosition] using
        algorithm8CorrectedBitToAnswer_ofAnswer
          (pi (algorithm8CorrectedQueryPosition H basis zeta edgeIndicator s
            (algorithm8CorrectedGlobalAccessEquivFin c t q)))
    exact haccept ((algorithm8CorrectedGlobalRejectOfProof_eq_of_schedule H basis zeta
      edgeIndicator proof (algorithm8CorrectedProofOfQueryProof pi) s hagree).mpr hreject)
  · intro haccept
    refine ⟨algorithm8CorrectedProofOfQueryProof pi, ?_, haccept⟩
    intro q
    simpa [algorithm8CorrectedProofOfQueryProof, algorithm8CorrectedQueryPosition] using
      algorithm8CorrectedBitToAnswer_ofAnswer
        (pi (algorithm8CorrectedQueryPosition H basis zeta edgeIndicator s
          (algorithm8CorrectedGlobalAccessEquivFin c t q)))

/-- The corrected Algorithm 8 verifier for a family of statements: statement `phi` has edge
indicator `edgeIndicator phi`, and it has a valid proof exactly when `valid phi` holds. The
queries and the local decision are those of `algorithm8CorrectedQueryPosition` and
`algorithm8CorrectedLocalAccept`. -/
noncomputable def algorithm8CorrectedFiniteVerifierFamily
    {Stmt : Type*} {m m1 c t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : Stmt → MvPolynomial (Fin (m + m)) F)
    (valid : Stmt → Prop) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    QueryPCPVerifier Stmt (algorithm8CorrectedProofSize (F := F) m m1 c t)
      1 (20 * c + 131) (Algorithm8Sample (F := F) m m1 c t) := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  exact {
    query := fun phi s q =>
      algorithm8CorrectedQueryPosition H basis zeta (edgeIndicator phi) s q
    acceptLocal := fun phi s answers =>
      algorithm8CorrectedLocalAccept H basis zeta (edgeIndicator phi) s answers
    validProof := fun phi _ => valid phi
  }

/-- The verifier family accepts on a tape exactly when the corrected Algorithm 8 does not reject
the decoded proof for that statement's edge indicator. -/
theorem algorithm8CorrectedFiniteVerifierFamily_accepts_iff
    {Stmt : Type*} {m m1 c t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : Stmt → MvPolynomial (Fin (m + m)) F)
    (valid : Stmt → Prop) (phi : Stmt)
    (s : Algorithm8Sample (F := F) m m1 c t)
    (pi : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (algorithm8CorrectedFiniteVerifierFamily H basis zeta edgeIndicator valid).accepts
      phi pi s ↔
      ¬ algorithm8CorrectedGlobalRejectOfProof H basis zeta (edgeIndicator phi)
        (algorithm8CorrectedProofOfQueryProof pi) s := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  exact algorithm8CorrectedLocalAccept_localView_iff H basis zeta
    (edgeIndicator phi) s pi

/-- The acceptance probability of the verifier family is one minus the rejection probability of
the corrected Algorithm 8 on the decoded proof, for that statement's edge indicator. -/
theorem algorithm8CorrectedFiniteVerifierFamily_acceptanceProb_eq
    {Stmt : Type*} {m m1 c t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : Stmt → MvPolynomial (Fin (m + m)) F)
    (valid : Stmt → Prop) (phi : Stmt)
    (hroom : c + 1 < Fintype.card F)
    (pi : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (algorithm8CorrectedFiniteVerifierFamily H basis zeta edgeIndicator valid).acceptanceProb
      phi pi =
      1 - (algorithm8CorrectedOracleDataOfProof (edgeIndicator phi)
        (algorithm8CorrectedProofOfQueryProof pi)).finiteGlobalRate H basis zeta := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  letI : Nonempty (Algorithm8Sample (F := F) m m1 c t) := by
    have hcard : c + 2 ≤ Fintype.card F := by omega
    let alpha : Fin (c + 2) ↪ F :=
      (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
    let zeroSample : zeroGridSample (F := F) m m1 c t 1 :=
      (0, (0, ⟨0, 0, 0, alpha, 1, default⟩))
    obtain ⟨other⟩ := algorithm8OtherSample_nonempty (F := F) hroom
    exact ⟨(0, (zeroSample, other))⟩
  rw [show (algorithm8CorrectedFiniteVerifierFamily H basis zeta edgeIndicator valid).acceptanceProb
      phi pi = Probability.eventProb (fun s =>
        ¬ algorithm8CorrectedGlobalRejectOfProof H basis zeta (edgeIndicator phi)
          (algorithm8CorrectedProofOfQueryProof pi) s) by
    unfold QueryPCPVerifier.acceptanceProb
    apply congrArg Probability.eventProb
    funext s
    apply propext
    exact algorithm8CorrectedFiniteVerifierFamily_accepts_iff H basis zeta
      edgeIndicator valid phi s pi]
  rw [Algorithm8CorrectedOracleData.finiteGlobalRate,
    Algorithm8CorrectedOracleData.globalRate]
  exact Probability.eventProb_not_eq_one_sub _

/-- If `c + 1 < |F|`, the random tape `Algorithm8Sample` of Algorithm 8 is nonempty. -/
theorem algorithm8CorrectedSample_nonempty
    {m m1 c t : ℕ} [Fintype F]
    (hroom : c + 1 < Fintype.card F) :
    Nonempty (Algorithm8Sample (F := F) m m1 c t) := by
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let zeroSample : zeroGridSample (F := F) m m1 c t 1 :=
    (0, (0, ⟨0, 0, 0, alpha, 1, default⟩))
  obtain ⟨other⟩ := algorithm8OtherSample_nonempty (F := F) hroom
  exact ⟨(0, (zeroSample, other))⟩

/-- The corrected Algorithm 8 as a finite PCP verifier with one-bit queries for a single statement:
the graph on `H^m` given by `edgeIndicator`. A proof is valid exactly when that graph is
three-colourable (`Algorithm8CorrectedGridThreeColorable`), whatever the proof bits are. -/
noncomputable def algorithm8CorrectedFiniteVerifier
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta omega : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    QueryPCPVerifier PUnit.{1} (algorithm8CorrectedProofSize (F := F) m m1 c t)
      1 (20 * c + 131) (Algorithm8Sample (F := F) m m1 c t) := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  exact {
    query := fun _ s q => algorithm8CorrectedQueryPosition H basis zeta edgeIndicator s q
    acceptLocal := fun _ s answers =>
      algorithm8CorrectedLocalAccept H basis zeta edgeIndicator s answers
    validProof := fun _ _ => Algorithm8CorrectedGridThreeColorable H edgeIndicator omega
  }

/-- The finite verifier accepts on a tape exactly when the corrected Algorithm 8 does not reject the
decoded binary proof. -/
theorem algorithm8CorrectedFiniteVerifier_accepts_iff
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta omega : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (s : Algorithm8Sample (F := F) m m1 c t)
    (pi : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (algorithm8CorrectedFiniteVerifier H basis zeta omega edgeIndicator).accepts
      PUnit.unit.{1} pi s ↔
      ¬ algorithm8CorrectedGlobalRejectOfProof H basis zeta edgeIndicator
        (algorithm8CorrectedProofOfQueryProof pi) s := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  exact algorithm8CorrectedLocalAccept_localView_iff H basis zeta edgeIndicator s pi

/-- The acceptance probability of the finite verifier is one minus the rejection probability of the
corrected Algorithm 8 on the decoded binary proof. -/
theorem algorithm8CorrectedFiniteVerifier_acceptanceProb_eq
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta omega : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (hroom : c + 1 < Fintype.card F)
    (pi : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (algorithm8CorrectedFiniteVerifier H basis zeta omega edgeIndicator).acceptanceProb
      PUnit.unit.{1} pi =
      1 - (algorithm8CorrectedOracleDataOfProof edgeIndicator
        (algorithm8CorrectedProofOfQueryProof pi)).finiteGlobalRate H basis zeta := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  letI : Nonempty (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8CorrectedSample_nonempty hroom
  rw [show (algorithm8CorrectedFiniteVerifier H basis zeta omega edgeIndicator).acceptanceProb
      PUnit.unit.{1} pi = Probability.eventProb (fun s =>
        ¬ algorithm8CorrectedGlobalRejectOfProof H basis zeta edgeIndicator
          (algorithm8CorrectedProofOfQueryProof pi) s) by
    unfold QueryPCPVerifier.acceptanceProb
    apply congrArg Probability.eventProb
    funext s
    apply propext
    exact algorithm8CorrectedFiniteVerifier_accepts_iff H basis zeta omega edgeIndicator s pi]
  rw [Algorithm8CorrectedOracleData.finiteGlobalRate,
    Algorithm8CorrectedOracleData.globalRate]
  exact Probability.eventProb_not_eq_one_sub _

/-- The statement has a valid proof for the finite verifier exactly when the graph given by
`edgeIndicator` is three-colourable. -/
theorem algorithm8CorrectedFiniteVerifier_hasValidProof_iff
    {m m1 c t : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta omega : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (algorithm8CorrectedFiniteVerifier (m := m) (m1 := m1) (c := c) (t := t)
      H basis zeta omega edgeIndicator).HasValidProof
      PUnit.unit.{1} ↔ Algorithm8CorrectedGridThreeColorable H edgeIndicator omega := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  constructor
  · rintro ⟨pi, hpi⟩
    exact hpi
  · intro hcolor
    exact ⟨fun _ => 0, hcolor⟩

/-- Soundness of the finite verifier. Under the field-size and grid-size conditions of Section 7,
there is `gamma > 0` such that, if the graph given by `edgeIndicator` is not three-colourable,
every proof is accepted with probability at most `1 - gamma`. -/
theorem exists_pos_algorithm8CorrectedFiniteVerifier_soundness_of_not_gridThreeColorable
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (hedge : edgeIndicator.totalDegree ≤ edgeDegree)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hcard :
      12 * (4 * c * d) +
          4 * max (max (4 * c * d) (12 * c * d))
            (max (4 * c * d) (edgeDegree + 12 * c * d)) * H.card + 2 ≤
        Fintype.card F) :
    ∃ gamma : ℝ, 0 < gamma ∧
      letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
        algorithm8SampleFintype m m1 c t
      (algorithm8CorrectedFiniteVerifier (m := m) (m1 := m1) (c := c) (t := t)
        H basis zeta omega edgeIndicator).Soundness
        (1 - gamma) := by
  obtain ⟨gamma, hgamma, hmargins⟩ :=
    exists_pos_algorithm8CorrectedFiniteExactMargins_of_fieldGridBound
      (F := F) c d edgeDegree H hcard
  refine ⟨gamma, hgamma, ?_⟩
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  intro _ hvalid pi
  have hnoColor : ¬ Algorithm8CorrectedGridThreeColorable H edgeIndicator omega := by
    intro hcolor
    apply hvalid
    exact (algorithm8CorrectedFiniteVerifier_hasValidProof_iff
      (m := m) (m1 := m1) (c := c) (t := t) H basis zeta omega edgeIndicator).mpr hcolor
  have hedgeDecoded :
      (algorithm8CorrectedOracleDataOfProof edgeIndicator
        (algorithm8CorrectedProofOfQueryProof pi)).edgeIndicator.totalDegree ≤ edgeDegree := by
    exact hedge
  have hrate : gamma <
      (algorithm8CorrectedOracleDataOfProof edgeIndicator
        (algorithm8CorrectedProofOfQueryProof pi)).finiteGlobalRate H basis zeta :=
    lt_of_not_ge (by
      intro hrate
      apply hnoColor
      obtain ⟨chi, _hdegree, hcolor, hproper⟩ :=
        algorithm8Corrected_soundness_of_finiteExactMargins hcEven hzeta homega hone
          hroom hfield H hH basis
          (algorithm8CorrectedOracleDataOfProof edgeIndicator
            (algorithm8CorrectedProofOfQueryProof pi)) hedgeDecoded
          hc hcm hd htabfield
          ((algorithm8CorrectedOracleDataOfProof edgeIndicator
            (algorithm8CorrectedProofOfQueryProof pi)).finiteGlobalRate H basis zeta) rfl
          (hmargins _
            ((algorithm8CorrectedOracleDataOfProof edgeIndicator
              (algorithm8CorrectedProofOfQueryProof pi)).finiteGlobalRate_nonneg H basis zeta)
            hrate)
      exact ⟨chi, hcolor, hproper⟩)
  rw [algorithm8CorrectedFiniteVerifier_acceptanceProb_eq H basis zeta omega
    edgeIndicator hroom pi]
  linarith

/-- Completeness of the finite verifier. If `χ` takes values in `{1, ω, ω²}` on `H^m`,
`χ(a) ≠ χ(b)` for `a, b ∈ H^m` whenever the edge indicator is nonzero at `(a, b)`, `χ` and the
edge indicator have total degree at most `h · m` and `2 · h · m`, and `5 · h · m ≤ D < m1 ^ c`,
then there is a proof that the verifier accepts on every random tape. -/
theorem exists_algorithm8CorrectedFiniteVerifier_accepts_of_coloring_data
    {m h m1 c D t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (hH : H.Nonempty)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (chi : MvPolynomial (Fin m) F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hchi : chi.totalDegree ≤ h * m)
    (hedge : edgeIndicator.totalDegree ≤ 2 * h * m)
    (hcolor : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2)
    (hproper : ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
      MvPolynomial.eval (Fin.addCases a b) edgeIndicator = 0 ∨
        MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi)
    (hbudget : 5 * h * m ≤ D) (hD : D < m1 ^ c) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    ∃ pi : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1,
      ∀ s, (algorithm8CorrectedFiniteVerifier (m := m) (m1 := m1) (c := c) (t := t)
        H basis zeta omega edgeIndicator).accepts PUnit.unit.{1} pi s := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  obtain ⟨proof, hproof⟩ := exists_algorithm8CorrectedProofReject_honest_not
    H hH basis hc hzeta hm1 chi edgeIndicator omega homega hone hchi hedge hcolor
    hproper hbudget hD
  refine ⟨algorithm8CorrectedQueryProofOfLiteralProof proof, ?_⟩
  intro s
  rw [algorithm8CorrectedFiniteVerifier_accepts_iff]
  rw [algorithm8CorrectedProofOfQueryProof_queryProofOfLiteralProof]
  intro hreject
  exact hproof s ((algorithm8CorrectedGlobalRejectOfProof_iff_proofReject
    H basis zeta edgeIndicator proof s).mp hreject)

end

end
end PCP.ABSSW
