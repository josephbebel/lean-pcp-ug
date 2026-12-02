import PCP.DHK.Sumcheck.GridSoundness

/-!
# Sumcheck soundness from a single list-size bound

Lemma 6.15 of Dinur–Harsha–Kindler (distributional soundness of the Reed–Muller based dPCP)
uses one bound on the size of the decoded candidate list. The theorems of
`PCP.DHK.Sumcheck.Soundness` take separate bounds on the number of bad candidates, of good
candidates, and of ordered pairs of distinct good candidates, as they enter the union bound.
This file derives all three from the field `ListDecoderCertificate.listSizeBudget` (the list-size
bound of the list decoder) and restates the soundness theorems with the single hypothesis
`listSizeBudget ≤ L`.
-/

namespace PCP.DHK
namespace ReedMuller
open Codes Probability

open scoped BigOperators

noncomputable section

variable {Rand Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

/-- The number of candidates outside `Good` is at most the list-size bound `listSizeBudget`. -/
theorem listDecoderCertificate_badCandidateCard_le_listSizeBudget
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol)
    (Good : Finset Candidate) :
    (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ C.listSizeBudget := by
  have hsub : Fintype.card {i : Candidate // i ∉ Good} ≤ Fintype.card Candidate :=
    Fintype.card_subtype_le _
  exact (Nat.cast_le.mpr hsub).trans C.card_bound

omit [DecidableEq Candidate] in
/-- Every sublist `Good` of candidates has size at most the list-size bound `listSizeBudget`. -/
theorem listDecoderCertificate_goodCard_le_listSizeBudget
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol)
    (Good : Finset Candidate) :
    (Good.card : ℝ) ≤ C.listSizeBudget := by
  have hsub : Good.card ≤ Fintype.card Candidate := by
    simpa using Good.card_le_univ
  exact (Nat.cast_le.mpr hsub).trans C.card_bound

omit [DecidableEq Candidate] in
/-- The number of ordered pairs of distinct candidates in `Good` is at most the square of the
list-size bound `listSizeBudget`. -/
theorem listDecoderCertificate_goodOffDiagCard_le_listSizeBudget_sq
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate Symbol)
    (Good : Finset Candidate) :
    (Good.offDiag.card : ℝ) ≤ C.listSizeBudget ^ (2 : ℕ) := by
  have hcard_nonneg : 0 ≤ (Good.card : ℝ) := by positivity
  have hbudget_nonneg : 0 ≤ C.listSizeBudget := by
    have hzero : (0 : ℝ) ≤ (Fintype.card Candidate : ℝ) := by positivity
    exact hzero.trans C.card_bound
  have hgood : (Good.card : ℝ) ≤ C.listSizeBudget :=
    listDecoderCertificate_goodCard_le_listSizeBudget C Good
  have hoffdiag : (Good.offDiag.card : ℝ) ≤ (Good.card : ℝ) ^ (2 : ℕ) := by
    have hle : Good.card ≤ Good.card * Good.card := Nat.le_mul_self Good.card
    rw [Finset.offDiag_card]
    rw [Nat.cast_sub hle, Nat.cast_mul]
    nlinarith
  have hsq : (Good.card : ℝ) ^ (2 : ℕ) ≤ C.listSizeBudget ^ (2 : ℕ) := by
    nlinarith
  exact hoffdiag.trans hsq

variable {K Stmt Proof Index LocalView Candidate : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Candidate] [DecidableEq Candidate]

/--
Lemma 6.15 of Dinur–Harsha–Kindler, sumcheck-identity form, with the single list-size hypothesis
`(C φ π).listSizeBudget ≤ L`: under it and the sumcheck and degree hypotheses, `D` is
distributionally sound with error `δ`.
-/
theorem dhk_lem_SC_soundness_from_LDT_sumcheckIdentities_listSizeBudget
    {OuterRand : Type*} [Fintype OuterRand] [Nonempty OuterRand]
    {n dRM dCheck mSC : ℕ}
    (D : ProjectionDPCP Stmt Proof (OuterRand × (Fin mSC → K)) Index LocalView)
    (C : Stmt → Proof →
      ExternalIngredients.ListDecoderCertificate
        (OuterRand × (Fin mSC → K)) Candidate K)
    (point : Stmt → Proof → OuterRand × (Fin mSC → K) → Fin n → K)
    (poly : Stmt → Proof → Candidate → MvPolynomial (Fin n) K)
    (Good : Stmt → Proof → Finset Candidate)
    (candidateProof : Stmt → Proof → Candidate → Proof)
    (LocalBad :
      Stmt → Proof → Index → Candidate → OuterRand × (Fin mSC → K) → Prop)
    (Fseq :
      Stmt → Proof → Candidate → OuterRand →
        (r : ℕ) → (Fin r → K) → K)
    (terminal : Stmt → Proof → Candidate → OuterRand → (Fin mSC → K) → K)
    (InitialBad : Stmt → Proof → Candidate → OuterRand → Prop)
    (TerminalCheck : Stmt → Proof → Candidate → OuterRand → (Fin mSC → K) → Prop)
    (StepCheck :
      Stmt → Proof → Candidate → Fin mSC → OuterRand → (Fin mSC → K) → Prop)
    (checkLeft checkRight :
      Stmt → Proof → Candidate → Option (Fin mSC) → OuterRand →
        MvPolynomial (Fin mSC) K)
    {δ δInitial δLocal L : ℝ}
    (hGoodValid :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate),
        i ∈ Good φ π → D.validProof φ (candidateProof φ π i))
    (hAccept :
      ∀ (φ : Stmt) (π : Proof) (R : OuterRand × (Fin mSC → K)) (j : Index),
        D.acceptanceEvent φ π R j → (C φ π).accepts R)
    (hViewDiff :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate)
        (R : OuterRand × (Fin mSC → K)) (j : Index),
        i ∈ Good φ π →
          (C φ π).observed R = (C φ π).candidateValue i R →
            D.acceptanceEvent φ π R j →
              D.localView φ π R j ≠ D.localView φ (candidateProof φ π i) R j →
                LocalBad φ π j i R)
    (hValue :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate)
        (R : OuterRand × (Fin mSC → K)),
        (C φ π).candidateValue i R =
          MvPolynomial.eval (point φ π R) (poly φ π i))
    (hPointMarginal :
      ∀ (φ : Stmt) (π : Proof) (E : (Fin n → K) → Prop),
        eventProb (fun R : OuterRand × (Fin mSC → K) => E (point φ π R)) ≤
          eventProb E)
    (hDegree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate),
        i ∈ Good φ π → (poly φ π i).totalDegree ≤ dRM)
    (hPoly_ne :
      ∀ (φ : Stmt) (π : Proof) (i j : Candidate),
        i ∈ Good φ π → j ∈ Good φ π → i ≠ j →
          poly φ π i ≠ poly φ π j)
    (hSumcheckAcceptChecks :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (ρ : OuterRand) (z : Fin mSC → K),
          (C φ π).accepts (ρ, z) ∧
              (C φ π).observed (ρ, z) = (C φ π).candidateValue i (ρ, z) →
            Fseq φ π i ρ 0 Fin.elim0 = 0 ∧
              TerminalCheck φ π i ρ z ∧
                ∀ t : Fin mSC, StepCheck φ π i t ρ z)
    (hTerminalSum_ne :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand, ¬ InitialBad φ π i ρ →
          (∑ x : Fin mSC → K, terminal φ π i ρ x) ≠ 0)
    (hInitial :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        eventProb (InitialBad φ π i) ≤ δInitial)
    (hTerminalCheck_eval :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (ρ : OuterRand) (z : Fin mSC → K), TerminalCheck φ π i ρ z →
          MvPolynomial.eval z (checkLeft φ π i none ρ) =
            MvPolynomial.eval z (checkRight φ π i none ρ))
    (hTerminal_poly_ne :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand,
          (¬ ∀ x : Fin mSC → K, Fseq φ π i ρ mSC x = terminal φ π i ρ x) →
            checkLeft φ π i none ρ ≠ checkRight φ π i none ρ)
    (hTerminal_degree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand,
          (¬ ∀ x : Fin mSC → K, Fseq φ π i ρ mSC x = terminal φ π i ρ x) →
            (checkLeft φ π i none ρ - checkRight φ π i none ρ).totalDegree ≤ dCheck)
    (hStepCheck_eval :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (t : Fin mSC) (ρ : OuterRand) (z : Fin mSC → K),
          StepCheck φ π i t ρ z →
            MvPolynomial.eval z (checkLeft φ π i (some t) ρ) =
              MvPolynomial.eval z (checkRight φ π i (some t) ρ))
    (hStep_poly_ne :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (t : Fin mSC) (ρ : OuterRand),
          (¬ ∀ x : Fin t.1 → K,
            Fseq φ π i ρ t.1 x = ∑ a : K, Fseq φ π i ρ (t.1 + 1) (Fin.snoc x a)) →
            checkLeft φ π i (some t) ρ ≠ checkRight φ π i (some t) ρ)
    (hStep_degree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (t : Fin mSC) (ρ : OuterRand),
          (¬ ∀ x : Fin t.1 → K,
            Fseq φ π i ρ t.1 x = ∑ a : K, Fseq φ π i ρ (t.1 + 1) (Fin.snoc x a)) →
            (checkLeft φ π i (some t) ρ - checkRight φ π i (some t) ρ).totalDegree ≤
              dCheck)
    (hLocal :
      ∀ (φ : Stmt) (π : Proof) (j : Index) (i : Candidate),
        i ∈ Good φ π →
          eventProb (LocalBad φ π j i) ≤ δLocal)
    (hListSize :
      ∀ (φ : Stmt) (π : Proof), (C φ π).listSizeBudget ≤ L)
    (hδInitial_nonneg : 0 ≤ δInitial)
    (hδLocal_nonneg : 0 ≤ δLocal)
    (hBudget :
      ∀ (φ : Stmt) (π : Proof),
        (C φ π).listError +
            L * (δInitial +
              (Fintype.card (Option (Fin mSC)) : ℝ) *
                ((dCheck : ℝ) / (Fintype.card K : ℝ))) +
              L ^ 2 * ((dRM : ℝ) / (Fintype.card K : ℝ)) + L * δLocal ≤ δ) :
    D.DistributionalSoundness δ := by
  classical
  refine
    dhk_lem_SC_soundness_from_LDT_sumcheckIdentities
      (D := D) (C := C) (point := point) (poly := poly) (Good := Good)
      (candidateProof := candidateProof) (LocalBad := LocalBad) (Fseq := Fseq)
      (terminal := terminal) (InitialBad := InitialBad)
      (TerminalCheck := TerminalCheck) (StepCheck := StepCheck)
      (checkLeft := checkLeft) (checkRight := checkRight)
      (hGoodValid := hGoodValid) (hAccept := hAccept)
      (hViewDiff := hViewDiff) (hValue := hValue)
      (hPointMarginal := hPointMarginal) (hDegree := hDegree)
      (hPoly_ne := hPoly_ne)
      (hSumcheckAcceptChecks := hSumcheckAcceptChecks)
      (hTerminalSum_ne := hTerminalSum_ne) (hInitial := hInitial)
      (hTerminalCheck_eval := hTerminalCheck_eval)
      (hTerminal_poly_ne := hTerminal_poly_ne)
      (hTerminal_degree := hTerminal_degree)
      (hStepCheck_eval := hStepCheck_eval)
      (hStep_poly_ne := hStep_poly_ne)
      (hStep_degree := hStep_degree)
      (hLocal := hLocal)
      (hBadCard := ?_)
      (hGoodCard := ?_)
      (hPairCard := ?_)
      (hδInitial_nonneg := hδInitial_nonneg)
      (hδLocal_nonneg := hδLocal_nonneg)
      (hBudget := hBudget)
  · intro φ π
    exact
      (listDecoderCertificate_badCandidateCard_le_listSizeBudget (C φ π) (Good φ π)).trans
        (hListSize φ π)
  · intro φ π
    exact
      (listDecoderCertificate_goodCard_le_listSizeBudget (C φ π) (Good φ π)).trans
        (hListSize φ π)
  · intro φ π
    have hC_nonneg : 0 ≤ (C φ π).listSizeBudget := by
      have hzero : (0 : ℝ) ≤ (Fintype.card Candidate : ℝ) := by positivity
      exact hzero.trans (C φ π).card_bound
    have hL : (C φ π).listSizeBudget ≤ L := hListSize φ π
    have hpair :
        ((Good φ π).offDiag.card : ℝ) ≤ (C φ π).listSizeBudget ^ (2 : ℕ) :=
      listDecoderCertificate_goodOffDiagCard_le_listSizeBudget_sq (C φ π) (Good φ π)
    have hsquare : (C φ π).listSizeBudget ^ (2 : ℕ) ≤ L ^ (2 : ℕ) := by
      nlinarith
    exact hpair.trans hsquare

/--
Lemma 6.15 of Dinur–Harsha–Kindler, with sums over the interpolation grid `H` and the single
list-size hypothesis `(C φ π).listSizeBudget ≤ L`. This is the version of
`dhk_lem_SC_soundness_from_LDT_gridSumcheckIdentities` with one list-size bound, and the form
closest to the paper's statement.
-/
theorem dhk_lem_SC_soundness_from_LDT_gridSumcheckIdentities_listSizeBudget
    {H OuterRand : Type*} [Fintype H] [Fintype OuterRand] [Nonempty OuterRand]
    {n dRM dCheck mSC : ℕ}
    (embed : H → K)
    (D : ProjectionDPCP Stmt Proof (OuterRand × (Fin mSC → K)) Index LocalView)
    (C : Stmt → Proof →
      ExternalIngredients.ListDecoderCertificate
        (OuterRand × (Fin mSC → K)) Candidate K)
    (point : Stmt → Proof → OuterRand × (Fin mSC → K) → Fin n → K)
    (poly : Stmt → Proof → Candidate → MvPolynomial (Fin n) K)
    (Good : Stmt → Proof → Finset Candidate)
    (candidateProof : Stmt → Proof → Candidate → Proof)
    (LocalBad :
      Stmt → Proof → Index → Candidate → OuterRand × (Fin mSC → K) → Prop)
    (Fseq :
      Stmt → Proof → Candidate → OuterRand →
        (r : ℕ) → (Fin r → K) → K)
    (terminal : Stmt → Proof → Candidate → OuterRand → (Fin mSC → K) → K)
    (InitialBad : Stmt → Proof → Candidate → OuterRand → Prop)
    (TerminalCheck : Stmt → Proof → Candidate → OuterRand → (Fin mSC → K) → Prop)
    (StepCheck :
      Stmt → Proof → Candidate → Fin mSC → OuterRand → (Fin mSC → K) → Prop)
    (checkLeft checkRight :
      Stmt → Proof → Candidate → Option (Fin mSC) → OuterRand →
        MvPolynomial (Fin mSC) K)
    {δ δInitial δLocal L : ℝ}
    (hGoodValid :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate),
        i ∈ Good φ π → D.validProof φ (candidateProof φ π i))
    (hAccept :
      ∀ (φ : Stmt) (π : Proof) (R : OuterRand × (Fin mSC → K)) (j : Index),
        D.acceptanceEvent φ π R j → (C φ π).accepts R)
    (hViewDiff :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate)
        (R : OuterRand × (Fin mSC → K)) (j : Index),
        i ∈ Good φ π →
          (C φ π).observed R = (C φ π).candidateValue i R →
            D.acceptanceEvent φ π R j →
              D.localView φ π R j ≠ D.localView φ (candidateProof φ π i) R j →
                LocalBad φ π j i R)
    (hValue :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate)
        (R : OuterRand × (Fin mSC → K)),
        (C φ π).candidateValue i R =
          MvPolynomial.eval (point φ π R) (poly φ π i))
    (hPointMarginal :
      ∀ (φ : Stmt) (π : Proof) (E : (Fin n → K) → Prop),
        eventProb (fun R : OuterRand × (Fin mSC → K) => E (point φ π R)) ≤
          eventProb E)
    (hDegree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate),
        i ∈ Good φ π → (poly φ π i).totalDegree ≤ dRM)
    (hPoly_ne :
      ∀ (φ : Stmt) (π : Proof) (i j : Candidate),
        i ∈ Good φ π → j ∈ Good φ π → i ≠ j →
          poly φ π i ≠ poly φ π j)
    (hSumcheckAcceptChecks :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (ρ : OuterRand) (z : Fin mSC → K),
          (C φ π).accepts (ρ, z) ∧
              (C φ π).observed (ρ, z) = (C φ π).candidateValue i (ρ, z) →
            Fseq φ π i ρ 0 Fin.elim0 = 0 ∧
              TerminalCheck φ π i ρ z ∧
                ∀ t : Fin mSC, StepCheck φ π i t ρ z)
    (hTerminalGridSum_ne :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand, ¬ InitialBad φ π i ρ →
          (∑ x : Fin mSC → H,
            terminal φ π i ρ (Sumcheck.embeddedPoint embed x)) ≠ 0)
    (hInitial :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        eventProb (InitialBad φ π i) ≤ δInitial)
    (hTerminalCheck_eval :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (ρ : OuterRand) (z : Fin mSC → K), TerminalCheck φ π i ρ z →
          MvPolynomial.eval z (checkLeft φ π i none ρ) =
            MvPolynomial.eval z (checkRight φ π i none ρ))
    (hTerminal_poly_ne :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand,
          (¬ ∀ x : Fin mSC → H,
            Fseq φ π i ρ mSC (Sumcheck.embeddedPoint embed x) =
              terminal φ π i ρ (Sumcheck.embeddedPoint embed x)) →
            checkLeft φ π i none ρ ≠ checkRight φ π i none ρ)
    (hTerminal_degree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand,
          (¬ ∀ x : Fin mSC → H,
            Fseq φ π i ρ mSC (Sumcheck.embeddedPoint embed x) =
              terminal φ π i ρ (Sumcheck.embeddedPoint embed x)) →
            (checkLeft φ π i none ρ - checkRight φ π i none ρ).totalDegree ≤ dCheck)
    (hStepCheck_eval :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (t : Fin mSC) (ρ : OuterRand) (z : Fin mSC → K),
          StepCheck φ π i t ρ z →
            MvPolynomial.eval z (checkLeft φ π i (some t) ρ) =
              MvPolynomial.eval z (checkRight φ π i (some t) ρ))
    (hStep_poly_ne :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (t : Fin mSC) (ρ : OuterRand),
          (¬ ∀ x : Fin t.1 → H,
            Fseq φ π i ρ t.1 (Sumcheck.embeddedPoint embed x) =
              ∑ a : H,
                Fseq φ π i ρ (t.1 + 1)
                  (Sumcheck.embeddedPoint embed (Fin.snoc x a))) →
            checkLeft φ π i (some t) ρ ≠ checkRight φ π i (some t) ρ)
    (hStep_degree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (t : Fin mSC) (ρ : OuterRand),
          (¬ ∀ x : Fin t.1 → H,
            Fseq φ π i ρ t.1 (Sumcheck.embeddedPoint embed x) =
              ∑ a : H,
                Fseq φ π i ρ (t.1 + 1)
                  (Sumcheck.embeddedPoint embed (Fin.snoc x a))) →
            (checkLeft φ π i (some t) ρ - checkRight φ π i (some t) ρ).totalDegree ≤
              dCheck)
    (hLocal :
      ∀ (φ : Stmt) (π : Proof) (j : Index) (i : Candidate),
        i ∈ Good φ π →
          eventProb (LocalBad φ π j i) ≤ δLocal)
    (hListSize :
      ∀ (φ : Stmt) (π : Proof), (C φ π).listSizeBudget ≤ L)
    (hδInitial_nonneg : 0 ≤ δInitial)
    (hδLocal_nonneg : 0 ≤ δLocal)
    (hBudget :
      ∀ (φ : Stmt) (π : Proof),
        (C φ π).listError +
            L * (δInitial +
              (Fintype.card (Option (Fin mSC)) : ℝ) *
                ((dCheck : ℝ) / (Fintype.card K : ℝ))) +
              L ^ 2 * ((dRM : ℝ) / (Fintype.card K : ℝ)) + L * δLocal ≤ δ) :
    D.DistributionalSoundness δ := by
  classical
  refine
    dhk_lem_SC_soundness_from_LDT_gridSumcheckIdentities
      (embed := embed)
      (D := D) (C := C) (point := point) (poly := poly) (Good := Good)
      (candidateProof := candidateProof) (LocalBad := LocalBad) (Fseq := Fseq)
      (terminal := terminal) (InitialBad := InitialBad)
      (TerminalCheck := TerminalCheck) (StepCheck := StepCheck)
      (checkLeft := checkLeft) (checkRight := checkRight)
      (hGoodValid := hGoodValid) (hAccept := hAccept)
      (hViewDiff := hViewDiff) (hValue := hValue)
      (hPointMarginal := hPointMarginal) (hDegree := hDegree)
      (hPoly_ne := hPoly_ne)
      (hSumcheckAcceptChecks := hSumcheckAcceptChecks)
      (hTerminalGridSum_ne := hTerminalGridSum_ne) (hInitial := hInitial)
      (hTerminalCheck_eval := hTerminalCheck_eval)
      (hTerminal_poly_ne := hTerminal_poly_ne)
      (hTerminal_degree := hTerminal_degree)
      (hStepCheck_eval := hStepCheck_eval)
      (hStep_poly_ne := hStep_poly_ne)
      (hStep_degree := hStep_degree)
      (hLocal := hLocal)
      (hBadCard := ?_)
      (hGoodCard := ?_)
      (hPairCard := ?_)
      (hδInitial_nonneg := hδInitial_nonneg)
      (hδLocal_nonneg := hδLocal_nonneg)
      (hBudget := hBudget)
  · intro φ π
    exact
      (listDecoderCertificate_badCandidateCard_le_listSizeBudget (C φ π) (Good φ π)).trans
        (hListSize φ π)
  · intro φ π
    exact
      (listDecoderCertificate_goodCard_le_listSizeBudget (C φ π) (Good φ π)).trans
        (hListSize φ π)
  · intro φ π
    have hC_nonneg : 0 ≤ (C φ π).listSizeBudget := by
      have hzero : (0 : ℝ) ≤ (Fintype.card Candidate : ℝ) := by positivity
      exact hzero.trans (C φ π).card_bound
    have hL : (C φ π).listSizeBudget ≤ L := hListSize φ π
    have hpair :
        ((Good φ π).offDiag.card : ℝ) ≤ (C φ π).listSizeBudget ^ (2 : ℕ) :=
      listDecoderCertificate_goodOffDiagCard_le_listSizeBudget_sq (C φ π) (Good φ π)
    have hsquare : (C φ π).listSizeBudget ^ (2 : ℕ) ≤ L ^ (2 : ℕ) := by
      nlinarith
    exact hpair.trans hsquare

end

end ReedMuller
end PCP.DHK
