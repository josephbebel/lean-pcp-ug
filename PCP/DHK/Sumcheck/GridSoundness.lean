import PCP.DHK.Sumcheck.Soundness
import PCP.Sumcheck.GridSoundness

/-!
# Reed–Muller sumcheck soundness over the interpolation grid

`dhk_lem_SC_soundness_from_LDT_sumcheckIdentities` in `PCP.DHK.Sumcheck.Soundness` states
Lemma 6.15 of Dinur–Harsha–Kindler (distributional soundness of the Reed–Muller based dPCP) with
the terminal sum taken over the whole cube `K^m`. In the paper (the partial sums `s^p_i` in the
construction of Section 6.3) the sums run over the interpolation grid `H^m`. This file states the
same soundness theorem with sums over `H^m`, embedded into `K^m` by `embed`.
-/

namespace PCP.DHK
namespace ReedMuller
open Codes Probability

open scoped BigOperators

noncomputable section

variable {K H Stmt Proof Rand Index LocalView Candidate : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype H]
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

/--
Lemma 6.15 of Dinur–Harsha–Kindler (distributional soundness of the Reed–Muller based dPCP), in
sumcheck-identity form over the interpolation grid `H`: under the list-decoding, degree,
sumcheck and counting hypotheses, `D` is distributionally sound with error `δ`.

The acceptance probability of each candidate outside `Good` is bounded by
`PCP.Sumcheck.accept_prob_le_initialBad_add_polynomialIdentityChecksOnGrid`. Accordingly the
nonvanishing of the terminal sum and the step identities are stated at grid points
`Sumcheck.embeddedPoint embed x`, while the identity tests evaluate at uniformly random points of
`K^mSC`.
-/
theorem dhk_lem_SC_soundness_from_LDT_gridSumcheckIdentities
    {OuterRand : Type*} [Fintype OuterRand] [Nonempty OuterRand]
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
      Sumcheck.accept_prob_le_initialBad_add_polynomialIdentityChecksOnGrid
        (H := H)
        (𝔽 := K)
        (Rand := OuterRand)
        (embed := embed)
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
        (hterminal_grid_sum_ne := hTerminalGridSum_ne φ π i hi)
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
