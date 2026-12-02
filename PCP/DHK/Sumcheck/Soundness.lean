import Codes.ListDecoding.DPCP
import Codes.ReedMuller.SampledDistributionalSoundness
import PCP.Sumcheck.Soundness

/-!
# Distributional soundness of the Reed–Muller sumcheck dPCP

This file proves Lemma 6.15 of Dinur–Harsha–Kindler, *Polynomially low error PCPs with
polyloglog n queries via modular composition* (arXiv:1505.06362), distributional soundness of the
Reed–Muller based dPCP, with the paper's analytic inputs as hypotheses.

The paper fixes the point prover, obtains a list `Q_1, …, Q_L` of low-degree candidates from
the low-degree test (Lemma 6.7), marks the candidates that are valid Reed–Muller encodings of
satisfying assignments, and defines the substitute proof from the unique matching valid
candidate when it exists. The error terms are:

* the point value lies outside the decoded list;
* the verifier accepts with an invalid candidate, bounded by the sumcheck soundness lemma
  (Lemma 6.16);
* two valid candidates agree at the sampled point, bounded by the Reed–Muller distance;
* the curve answer disagrees with the chosen valid candidate on the local view.

The first, second and fourth bounds are hypotheses; the theorems prove the union bound over
the list and the Reed–Muller collision term.
-/

namespace PCP.DHK
namespace ReedMuller
open Codes Probability Codes.ReedMuller

open scoped BigOperators

noncomputable section

variable {K Stmt Proof Rand Index LocalView Candidate : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

/--
Lemma 6.15 of Dinur–Harsha–Kindler, in list-decoder form: `D` is distributionally sound with
error `δ`.

`C φ π` is the candidate list supplied by the low-degree test for the point prover in the proof
`π`; `Good φ π` is the paper's set `I` of valid candidates; `hInvalidSumcheck` is the acceptance
bound for invalid candidates given by Lemma 6.16; and `hLocal` is the paper's bound on
disagreement with the curve restriction. The term for two valid candidates agreeing at the
sampled point is proved here from the Reed–Muller distance and the point-marginal hypothesis.
-/
theorem dhk_lem_SC_soundness_from_LDT_sumcheck
    (D : ProjectionDPCP Stmt Proof Rand Index LocalView)
    {n d : ℕ}
    (C : Stmt → Proof → ExternalIngredients.ListDecoderCertificate Rand Candidate K)
    (point : Stmt → Proof → Rand → Fin n → K)
    (poly : Stmt → Proof → Candidate → MvPolynomial (Fin n) K)
    (Good : Stmt → Proof → Finset Candidate)
    (candidateProof : Stmt → Proof → Candidate → Proof)
    (LocalBad : Stmt → Proof → Index → Candidate → Rand → Prop)
    {δ δInvalid δLocal L : ℝ}
    (hGoodValid :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate),
        i ∈ Good φ π → D.validProof φ (candidateProof φ π i))
    (hAccept :
      ∀ (φ : Stmt) (π : Proof) (R : Rand) (j : Index),
        D.acceptanceEvent φ π R j → (C φ π).accepts R)
    (hViewDiff :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate) (R : Rand) (j : Index),
        i ∈ Good φ π →
          (C φ π).observed R = (C φ π).candidateValue i R →
            D.acceptanceEvent φ π R j →
              D.localView φ π R j ≠ D.localView φ (candidateProof φ π i) R j →
                LocalBad φ π j i R)
    (hValue :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate) (R : Rand),
        (C φ π).candidateValue i R =
          MvPolynomial.eval (point φ π R) (poly φ π i))
    (hPointMarginal :
      ∀ (φ : Stmt) (π : Proof) (E : (Fin n → K) → Prop),
        eventProb (fun R : Rand => E (point φ π R)) ≤ eventProb E)
    (hDegree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate),
        i ∈ Good φ π → (poly φ π i).totalDegree ≤ d)
    (hPoly_ne :
      ∀ (φ : Stmt) (π : Proof) (i j : Candidate),
        i ∈ Good φ π → j ∈ Good φ π → i ≠ j →
          poly φ π i ≠ poly φ π j)
    (hInvalidSumcheck :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        eventProb (fun R : Rand =>
          (C φ π).accepts R ∧
            (C φ π).observed R = (C φ π).candidateValue i R) ≤ δInvalid)
    (hLocal :
      ∀ (φ : Stmt) (π : Proof) (j : Index) (i : Candidate),
        i ∈ Good φ π → eventProb (LocalBad φ π j i) ≤ δLocal)
    (hBadCard :
      ∀ (φ : Stmt) (π : Proof),
        (Fintype.card {i : Candidate // i ∉ Good φ π} : ℝ) ≤ L)
    (hGoodCard :
      ∀ (φ : Stmt) (π : Proof), ((Good φ π).card : ℝ) ≤ L)
    (hPairCard :
      ∀ (φ : Stmt) (π : Proof), ((Good φ π).offDiag.card : ℝ) ≤ L ^ 2)
    (hδInvalid_nonneg : 0 ≤ δInvalid)
    (hδLocal_nonneg : 0 ≤ δLocal)
    (hBudget :
      ∀ (φ : Stmt) (π : Proof),
        (C φ π).listError + L * δInvalid +
            L ^ 2 * ((d : ℝ) / (Fintype.card K : ℝ)) + L * δLocal ≤ δ) :
    D.DistributionalSoundness δ := by
  classical
  refine
    ExternalIngredients.ListDecoderCertificate.ProjectionDPCP.distributionalSoundness_of_listDecoderCertificate_family_budget
        (D := D)
        (C := C)
        (Good := Good)
        (candidateProof := candidateProof)
        (LocalBad := LocalBad)
        (δBad := δInvalid)
        (μ := (d : ℝ) / (Fintype.card K : ℝ))
        (δLocal := δLocal)
        (L := L)
        (hGoodValid := hGoodValid)
        (hAccept := hAccept)
        (hViewDiff := hViewDiff)
        (hBad := hInvalidSumcheck)
        (hLocal := hLocal)
        (hBadCard := hBadCard)
        (hGoodCard := hGoodCard)
        (hPairCard := hPairCard)
        (hδBad_nonneg := hδInvalid_nonneg)
        (hμ_nonneg := by
          have hd : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.zero_le d
          have hcard : (0 : ℝ) ≤ (Fintype.card K : ℝ) := by
            exact_mod_cast Nat.zero_le (Fintype.card K)
          exact div_nonneg hd hcard)
        (hδLocal_nonneg := hδLocal_nonneg)
        (hBudget := hBudget)
        (hAgree := by
          intro φ π i j hi hj hij
          have hdist := distance_eventProb_le
            (K := K) (n := n) (d := d)
            (P := poly φ π i) (Q := poly φ π j)
            (hPoly_ne φ π i j hi hj hij) (hDegree φ π i hi) (hDegree φ π j hj)
          have hevent :
              (fun R : Rand => (C φ π).candidateValue i R = (C φ π).candidateValue j R) =
                (fun R : Rand =>
                  MvPolynomial.eval (point φ π R) (poly φ π i) =
                    MvPolynomial.eval (point φ π R) (poly φ π j)) := by
            funext R
            rw [hValue φ π i R, hValue φ π j R]
          rw [hevent]
          exact
            (hPointMarginal φ π
              (fun x : Fin n → K =>
                MvPolynomial.eval x (poly φ π i) =
                  MvPolynomial.eval x (poly φ π j))).trans hdist)

/--
Lemma 6.15 of Dinur–Harsha–Kindler, with the acceptance bound for invalid candidates derived from
the sumcheck identity tests.

This combines `dhk_lem_SC_soundness_from_LDT_sumcheck` with
`PCP.Sumcheck.accept_prob_le_initialBad_add_polynomialIdentityChecks`. The random string is split
into the verifier's outer randomness `OuterRand` and the identity-test point `z : K^mSC`. For a
candidate outside the valid set, accepting while matching that candidate must pass the sumcheck
zero, terminal and step checks. The event `InitialBad` is the paper's event where the terminal
full sum may vanish for an invalid assignment; outside it, a false polynomial identity is
caught with the Schwartz–Zippel probability.
-/
theorem dhk_lem_SC_soundness_from_LDT_sumcheckIdentities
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
    (hBadCard :
      ∀ (φ : Stmt) (π : Proof),
        (Fintype.card {i : Candidate // i ∉ Good φ π} : ℝ) ≤ L)
    (hGoodCard :
      ∀ (φ : Stmt) (π : Proof), ((Good φ π).card : ℝ) ≤ L)
    (hPairCard :
      ∀ (φ : Stmt) (π : Proof), ((Good φ π).offDiag.card : ℝ) ≤ L ^ 2)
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
    dhk_lem_SC_soundness_from_LDT_sumcheck
      (D := D)
      (n := n)
      (d := dRM)
      (C := C)
      (point := point)
      (poly := poly)
      (Good := Good)
      (candidateProof := candidateProof)
      (LocalBad := LocalBad)
      (δInvalid := δInitial +
        (Fintype.card (Option (Fin mSC)) : ℝ) *
          ((dCheck : ℝ) / (Fintype.card K : ℝ)))
      (L := L)
      (hGoodValid := hGoodValid)
      (hAccept := hAccept)
      (hViewDiff := hViewDiff)
      (hValue := hValue)
      (hPointMarginal := hPointMarginal)
      (hDegree := hDegree)
      (hPoly_ne := hPoly_ne)
      (hInvalidSumcheck := ?_)
      (hLocal := hLocal)
      (hBadCard := hBadCard)
      (hGoodCard := hGoodCard)
      (hPairCard := hPairCard)
      (hδInvalid_nonneg := ?_)
      (hδLocal_nonneg := hδLocal_nonneg)
      (hBudget := hBudget)
  · intro φ π i hi
    exact
      Sumcheck.accept_prob_le_initialBad_add_polynomialIdentityChecks
        (𝔽 := K)
        (Rand := OuterRand)
        (Fseq := Fseq φ π i)
        (m := mSC)
        (d := dCheck)
        (terminal := terminal φ π i)
        (Accept := fun sample : OuterRand × (Fin mSC → K) =>
          (C φ π).accepts sample ∧
            (C φ π).observed sample = (C φ π).candidateValue i sample)
        (InitialBad := InitialBad φ π i)
        (TerminalCheck := TerminalCheck φ π i)
        (StepCheck := StepCheck φ π i)
        (checkLeft := checkLeft φ π i)
        (checkRight := checkRight φ π i)
        (δInitial := δInitial)
        (haccept_checks := hSumcheckAcceptChecks φ π i hi)
        (hterminal_sum_ne := hTerminalSum_ne φ π i hi)
        (hInitial := hInitial φ π i hi)
        (hTerminalCheck_eval := hTerminalCheck_eval φ π i hi)
        (hTerminal_poly_ne := hTerminal_poly_ne φ π i hi)
        (hTerminal_degree := hTerminal_degree φ π i hi)
        (hStepCheck_eval := hStepCheck_eval φ π i hi)
        (hStep_poly_ne := hStep_poly_ne φ π i hi)
        (hStep_degree := hStep_degree φ π i hi)
  · have hcheck_nonneg :
        0 ≤ (dCheck : ℝ) / (Fintype.card K : ℝ) := by
      have hd : (0 : ℝ) ≤ (dCheck : ℝ) := by exact_mod_cast Nat.zero_le dCheck
      have hcard : (0 : ℝ) ≤ (Fintype.card K : ℝ) := by
        exact_mod_cast Nat.zero_le (Fintype.card K)
      exact div_nonneg hd hcard
    have hnumChecks_nonneg :
        0 ≤ (Fintype.card (Option (Fin mSC)) : ℝ) := by
      exact_mod_cast Nat.zero_le (Fintype.card (Option (Fin mSC)))
    exact add_nonneg hδInitial_nonneg (mul_nonneg hnumChecks_nonneg hcheck_nonneg)

end

end ReedMuller
end PCP.DHK
