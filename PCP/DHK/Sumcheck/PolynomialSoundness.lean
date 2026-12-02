import PCP.DHK.Sumcheck.ListBudget
import PCP.DHK.Sumcheck.IdentityTests

/-!
# Reed–Muller sumcheck soundness from the partial-sum polynomial checks

This file specializes the Reed–Muller soundness theorem (Lemma 6.15 of Dinur–Harsha–Kindler) to
the sumcheck identities of the paper. The acceptance probability of candidates outside the good
list is bounded by the polynomial partial-sum verifier of `PCP.DHK.Sumcheck.IdentityTests`, so
no separate identity-test polynomials or proofs of their nonvanishing are needed.
-/

namespace PCP.DHK
namespace ReedMuller
open Codes Probability

open scoped BigOperators

noncomputable section

variable {K Stmt Proof Rand Index LocalView Candidate : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

/--
Lemma 6.15 of Dinur–Harsha–Kindler, with the candidates outside the good list handled by the
polynomial partial-sum checks for the sumcheck polynomials `s^p_i` of Section 6.3.

The sumcheck polynomials are `sumPoly`, and `terminalPoly` is the polynomial of the terminal
table `p̂ · g_3`. Accepting runs for candidates outside the good list must pass the arity-zero,
terminal and partial-sum checks, the terminal grid sum must be nonzero outside `InitialBad`, and
the uniform degree bounds give the paper's `O(md/|F|)` term via Schwartz–Zippel.
-/
theorem dhk_lem_SC_soundness_from_LDT_partialSumPolynomialChecks
    {OuterRand : Type*} [Fintype OuterRand] [Nonempty OuterRand]
    {n dRM dCheck mSC : ℕ}
    (grid : Finset K)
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
    (sumPoly :
      Stmt → Proof → Candidate → OuterRand →
        (r : ℕ) → MvPolynomial (Fin r) K)
    (terminalPoly :
      Stmt → Proof → Candidate → OuterRand → MvPolynomial (Fin mSC) K)
    (InitialBad : Stmt → Proof → Candidate → OuterRand → Prop)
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
            MvPolynomial.eval Fin.elim0 (sumPoly φ π i ρ 0) = 0 ∧
              Sumcheck.polynomialIdentityCheck grid (sumPoly φ π i)
                (terminalPoly φ π i) none ρ z ∧
                ∀ t : Fin mSC,
                  Sumcheck.polynomialIdentityCheck grid (sumPoly φ π i)
                    (terminalPoly φ π i) (some t) ρ z)
    (hTerminalGridSum_ne :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand, ¬ InitialBad φ π i ρ →
          (∑ x : Fin mSC → grid,
            MvPolynomial.eval (fun j : Fin mSC => (x j : K))
              (terminalPoly φ π i ρ)) ≠ 0)
    (hInitial :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        eventProb (InitialBad φ π i) ≤ δInitial)
    (hSumPolyDegree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (ρ : OuterRand) (r : ℕ), (sumPoly φ π i ρ r).totalDegree ≤ dCheck)
    (hTerminalDegree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand, (terminalPoly φ π i ρ).totalDegree ≤ dCheck)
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
      Sumcheck.accept_prob_le_initialBad_add_partialSumPolynomialChecksOnGrid
        (grid := grid)
        (poly := sumPoly φ π i)
        (terminal := terminalPoly φ π i)
        (Accept := fun sample : OuterRand × (Fin mSC → K) =>
          (C φ π).accepts sample ∧
            (C φ π).observed sample = (C φ π).candidateValue i sample)
        (InitialBad := InitialBad φ π i)
        (δInitial := δInitial)
        (haccept_checks := hSumcheckAcceptChecks φ π i hi)
        (hterminal_grid_sum_ne := hTerminalGridSum_ne φ π i hi)
        (hInitial := hInitial φ π i hi)
        (hpoly_degree := hSumPolyDegree φ π i hi)
        (hterminal_degree := hTerminalDegree φ π i hi)
  · have hcheck_nonneg :
        0 ≤ (dCheck : ℝ) / (Fintype.card K : ℝ) := by
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hnumChecks_nonneg :
        0 ≤ (Fintype.card (Option (Fin mSC)) : ℝ) := by
      exact_mod_cast Nat.zero_le (Fintype.card (Option (Fin mSC)))
    exact add_nonneg hδInitial_nonneg (mul_nonneg hnumChecks_nonneg hcheck_nonneg)

/--
Lemma 6.15 of Dinur–Harsha–Kindler with the partial-sum polynomial checks and the paper's single
list-size hypothesis `(C φ π).listSizeBudget ≤ L`, which bounds the numbers of bad candidates,
good candidates and pairs of good candidates.
-/
theorem dhk_lem_SC_soundness_from_LDT_partialSumPolynomialChecks_listSizeBudget
    {OuterRand : Type*} [Fintype OuterRand] [Nonempty OuterRand]
    {n dRM dCheck mSC : ℕ}
    (grid : Finset K)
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
    (sumPoly :
      Stmt → Proof → Candidate → OuterRand →
        (r : ℕ) → MvPolynomial (Fin r) K)
    (terminalPoly :
      Stmt → Proof → Candidate → OuterRand → MvPolynomial (Fin mSC) K)
    (InitialBad : Stmt → Proof → Candidate → OuterRand → Prop)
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
            MvPolynomial.eval Fin.elim0 (sumPoly φ π i ρ 0) = 0 ∧
              Sumcheck.polynomialIdentityCheck grid (sumPoly φ π i)
                (terminalPoly φ π i) none ρ z ∧
                ∀ t : Fin mSC,
                  Sumcheck.polynomialIdentityCheck grid (sumPoly φ π i)
                    (terminalPoly φ π i) (some t) ρ z)
    (hTerminalGridSum_ne :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand, ¬ InitialBad φ π i ρ →
          (∑ x : Fin mSC → grid,
            MvPolynomial.eval (fun j : Fin mSC => (x j : K))
              (terminalPoly φ π i ρ)) ≠ 0)
    (hInitial :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        eventProb (InitialBad φ π i) ≤ δInitial)
    (hSumPolyDegree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ (ρ : OuterRand) (r : ℕ), (sumPoly φ π i ρ r).totalDegree ≤ dCheck)
    (hTerminalDegree :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        ∀ ρ : OuterRand, (terminalPoly φ π i ρ).totalDegree ≤ dCheck)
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
  refine
    dhk_lem_SC_soundness_from_LDT_partialSumPolynomialChecks
      (grid := grid) (D := D) (C := C) (point := point) (poly := poly)
      (Good := Good) (candidateProof := candidateProof) (LocalBad := LocalBad)
      (sumPoly := sumPoly) (terminalPoly := terminalPoly)
      (InitialBad := InitialBad) (L := L)
      (hGoodValid := hGoodValid) (hAccept := hAccept)
      (hViewDiff := hViewDiff) (hValue := hValue)
      (hPointMarginal := hPointMarginal) (hDegree := hDegree)
      (hPoly_ne := hPoly_ne)
      (hSumcheckAcceptChecks := hSumcheckAcceptChecks)
      (hTerminalGridSum_ne := hTerminalGridSum_ne)
      (hInitial := hInitial)
      (hSumPolyDegree := hSumPolyDegree)
      (hTerminalDegree := hTerminalDegree)
      (hLocal := hLocal)
      (hBadCard := ?_) (hGoodCard := ?_) (hPairCard := ?_)
      (hδInitial_nonneg := hδInitial_nonneg)
      (hδLocal_nonneg := hδLocal_nonneg)
      (hBudget := hBudget)
  · intro φ π
    exact (listDecoderCertificate_badCandidateCard_le_listSizeBudget (C φ π) (Good φ π)).trans
      (hListSize φ π)
  · intro φ π
    exact (listDecoderCertificate_goodCard_le_listSizeBudget (C φ π) (Good φ π)).trans
      (hListSize φ π)
  · intro φ π
    have hpair :=
      listDecoderCertificate_goodOffDiagCard_le_listSizeBudget_sq (C φ π) (Good φ π)
    have hbudget_nonneg : 0 ≤ (C φ π).listSizeBudget := by
      have hzero : (0 : ℝ) ≤ (Fintype.card Candidate : ℝ) := by positivity
      exact hzero.trans (C φ π).card_bound
    have hL_nonneg : 0 ≤ L := hbudget_nonneg.trans (hListSize φ π)
    have hsq : (C φ π).listSizeBudget ^ (2 : ℕ) ≤ L ^ (2 : ℕ) := by
      exact sq_le_sq' (by nlinarith) (hListSize φ π)
    exact hpair.trans hsq

end

end ReedMuller
end PCP.DHK
