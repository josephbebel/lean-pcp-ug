import PCP.DHK.Hadamard.VerifierBridge

/-!
# Local-bad bounds for candidates outside `L*` in the Hadamard verifier

In the proof of DHK Lemma 6.10 (Dinur–Harsha–Kindler, distributional soundness of the Hadamard
decoder), the candidates of the linearity-test list that are not encodings of valid proofs are
handled by DHK Lemma 6.12. Such a candidate either is not a quadratic-Hadamard codeword, and then
the multiplication check `A(u₁) A(u₂) = A(u₃)` rarely passes on its values, or encodes an invalid
proof, and then the initial-verifier check `A(z) + α₀ = 0` rarely passes.

This file defines the two checks on the local view of a verifier sample, and the two cases for a
candidate (`foldedConcreteCandidateUsesMulBranch`, `foldedConcreteCandidateUsesInitialBranch`).
It proves that in either case the local-bad event of the candidate has probability at most
`2 / |F|`, and combines this with the list bound for the plane-vs-point test into bounds on the
`⊥` event or a local-bad event. The last theorem,
`foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFLocalBad`, takes as
local-bad event `foldedConcreteActualQFLocalBad`: the test accepts, the candidate explains the
point value, and the local view passes both checks and agrees with the candidate on
`u₁, u₂, u₃, z`.
-/

namespace PCP.DHK
namespace Hadamard
open Codes.Hadamard Probability Codes

open scoped BigOperators

noncomputable section

/--
The multiplication case of DHK Lemma 6.12 for a candidate `i` and an event `LocalBad`: the
coefficient vector of `i` is not a quadratic-Hadamard codeword, and every sample in `LocalBad`
satisfies the multiplication identity on the values of `i`.
-/
def foldedConcreteCandidateUsesMulBranch
    {ι F Rand : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop) : Prop :=
  foldedConcreteCandidateVector coord i ≠
      quadraticHadamardVector (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∧
    ∀ R, LocalBad R → foldedConcreteCandidateMulZeroEvent coord i R

/--
The initial-verifier case of DHK Lemma 6.12 for a candidate `i` and an event `LocalBad`: the
coefficient vector of `i` is the quadratic-Hadamard encoding of the vector of some invalid proof
`π`, and every sample in `LocalBad` passes the initial-verifier check on the values of `i`.
-/
def foldedConcreteCandidateUsesInitialBranch
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop) : Prop :=
  ∃ π : Proof,
    ¬ V.validProof inst π ∧
      foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π) ∧
        ∀ R, LocalBad R → foldedConcreteCandidateInitialZeroEvent coord i V inst R

/--
The multiplication check `view(u₁) view(u₂) - view(u₃) = 0` on a local view, where `view` gives
the local linear answer at the ambient query points of the sample.
-/
def foldedConcreteQFViewMulCheck
    {ι F Rand : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  view (coord (linearQuery R.mul.1)) * view (coord (linearQuery R.mul.2)) -
      view (coord (productQuery R.mul.1 R.mul.2)) = 0

/--
The local view agrees with the candidate `i` at the three multiplication query points
`u₁, u₂, u₃` of the sample.
-/
def foldedConcreteCandidateMatchesMulView
    {ι F Rand : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  view (coord (linearQuery R.mul.1)) = i.1 (coord (linearQuery R.mul.1)) ∧
    view (coord (linearQuery R.mul.2)) = i.1 (coord (linearQuery R.mul.2)) ∧
      view (coord (productQuery R.mul.1 R.mul.2)) =
        i.1 (coord (productQuery R.mul.1 R.mul.2))

/--
The initial-verifier check `α₀ + view(z) = 0` on a local view, for the sampled quadratic
polynomial of the initial verifier.
-/
def foldedConcreteQFViewInitialCheck
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (view : HadLintest.HadAmbient F m → F)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  (V.poly inst R.init).constant + view (coord (V.poly inst R.init).qhQuery) = 0

/--
The local view agrees with the candidate `i` at the initial-verifier query point `z` of the
sample.
-/
def foldedConcreteCandidateMatchesInitialView
    {ι F Rand : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (view : HadLintest.HadAmbient F m → F)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  view (coord (V.poly inst R.init).qhQuery) =
    i.1 (coord (V.poly inst R.init).qhQuery)

/--
The local view passes both checks of the decoder: `A(u₁) A(u₂) = A(u₃)` and `A(z) + α₀ = 0`.
-/
def foldedConcreteQFViewAccepts
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (view : HadLintest.HadAmbient F m → F)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  foldedConcreteQFViewMulCheck coord view R ∧
    foldedConcreteQFViewInitialCheck coord view V inst R

/--
The local view agrees with the candidate `i` at all query points of the two checks: `u₁, u₂, u₃`
and the initial-verifier query `z`.
-/
def foldedConcreteCandidateMatchesQFView
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (view : HadLintest.HadAmbient F m → F)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  foldedConcreteCandidateMatchesMulView coord i view R ∧
    foldedConcreteCandidateMatchesInitialView coord i view V inst R

/--
If the local view passes the multiplication check and agrees with a candidate at `u₁, u₂, u₃`,
the candidate's values satisfy the multiplication identity for this sample.
-/
theorem foldedConcreteCandidateMulZeroEvent_of_viewMulCheck
    {ι F Rand : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (hcheck : foldedConcreteQFViewMulCheck coord view R)
    (hmatch : foldedConcreteCandidateMatchesMulView coord i view R) :
    foldedConcreteCandidateMulZeroEvent coord i R := by
  rcases hmatch with ⟨h₁, h₂, h₃⟩
  simpa [foldedConcreteQFViewMulCheck, foldedConcreteCandidateMulZeroEvent, h₁, h₂, h₃]
    using hcheck

/--
If the local view passes the initial-verifier check and agrees with a candidate at `z`, the
candidate's values pass the initial-verifier check for this sample.
-/
theorem foldedConcreteCandidateInitialZeroEvent_of_viewInitialCheck
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (view : HadLintest.HadAmbient F m → F)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (hcheck : foldedConcreteQFViewInitialCheck coord view V inst R)
    (hmatch : foldedConcreteCandidateMatchesInitialView coord i view V inst R) :
    foldedConcreteCandidateInitialZeroEvent coord i V inst R := by
  dsimp [foldedConcreteQFViewInitialCheck, foldedConcreteCandidateInitialZeroEvent] at hcheck ⊢
  rw [← hmatch]
  exact hcheck

/--
The multiplication case for a candidate whose coefficient vector is not a quadratic-Hadamard
codeword, when every local-bad sample passes the multiplication check on the local view and the
view agrees with the candidate at `u₁, u₂, u₃`.
-/
theorem foldedConcreteCandidateUsesMulBranch_of_viewMulCheck
    {ι F Rand : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView : FoldedConcreteQFVerifierSample ι F m Rand →
      HadLintest.HadAmbient F m → F)
    (hneq : foldedConcreteCandidateVector coord i ≠
      quadraticHadamardVector (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)))
    (hview : ∀ R, LocalBad R →
      foldedConcreteQFViewMulCheck coord (localView R) R ∧
        foldedConcreteCandidateMatchesMulView coord i (localView R) R) :
    foldedConcreteCandidateUsesMulBranch coord i LocalBad := by
  refine ⟨hneq, ?_⟩
  intro R hR
  exact foldedConcreteCandidateMulZeroEvent_of_viewMulCheck
    (F := F) (m := m) (Rand := Rand) coord i (localView R) R
    (hview R hR).1 (hview R hR).2

/--
The initial-verifier case for a candidate encoding an invalid proof, when every local-bad sample
passes the initial-verifier check on the local view and the view agrees with the candidate at `z`.
-/
theorem foldedConcreteCandidateUsesInitialBranch_of_viewInitialCheck
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView : FoldedConcreteQFVerifierSample ι F m Rand →
      HadLintest.HadAmbient F m → F)
    (π : Proof)
    (hinvalid : ¬ V.validProof inst π)
    (hvec : foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π))
    (hview : ∀ R, LocalBad R →
      foldedConcreteQFViewInitialCheck coord (localView R) V inst R ∧
        foldedConcreteCandidateMatchesInitialView coord i (localView R) V inst R) :
    foldedConcreteCandidateUsesInitialBranch coord i V inst LocalBad := by
  refine ⟨π, hinvalid, hvec, ?_⟩
  intro R hR
  exact foldedConcreteCandidateInitialZeroEvent_of_viewInitialCheck
    (F := F) (m := m) coord i (localView R) V inst R
    (hview R hR).1 (hview R hR).2

/--
Every good candidate is in the multiplication or the initial-verifier case, given for each good
candidate one of: it is not a quadratic-Hadamard codeword and on local-bad samples the view passes
the multiplication check and agrees with it at `u₁, u₂, u₃`; or it encodes an invalid proof and on
local-bad samples the view passes the initial-verifier check and agrees with it at `z`.
-/
theorem foldedConcrete_candidateQFBranch_of_localViewBranch
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hviewBranch : ∀ i, i ∈ Good →
      (foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∧
        ∀ R, LocalBad i R →
          foldedConcreteQFViewMulCheck coord (localView i R) R ∧
            foldedConcreteCandidateMatchesMulView coord i (localView i R) R) ∨
        ∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π) ∧
              ∀ R, LocalBad i R →
                foldedConcreteQFViewInitialCheck coord (localView i R) V inst R ∧
                  foldedConcreteCandidateMatchesInitialView coord i (localView i R) V inst R) :
    ∀ i, i ∈ Good →
      foldedConcreteCandidateUsesMulBranch coord i (LocalBad i) ∨
        foldedConcreteCandidateUsesInitialBranch coord i V inst (LocalBad i) := by
  intro i hi
  rcases hviewBranch i hi with hmul | hinit
  · exact Or.inl
      (foldedConcreteCandidateUsesMulBranch_of_viewMulCheck
        (F := F) (m := m) (Rand := Rand) coord i (LocalBad i) (localView i)
        hmul.1 hmul.2)
  · rcases hinit with ⟨π, hinvalid, hvec, hview⟩
    exact Or.inr
      (foldedConcreteCandidateUsesInitialBranch_of_viewInitialCheck
        (F := F) (m := m) coord i V inst (LocalBad i) (localView i)
        π hinvalid hvec hview)

/--
Every good candidate is in the multiplication or the initial-verifier case, given that each good
candidate is not a quadratic-Hadamard codeword or encodes an invalid proof
(`hcandidateBranch`), and that on its local-bad samples the local view passes both checks and
agrees with it at `u₁, u₂, u₃, z` (`hactualLocalBad`).
-/
theorem foldedConcrete_candidateQFBranch_of_actualLocalBadView
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hcandidateBranch : ∀ i, i ∈ Good →
      foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
        ∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π))
    (hactualLocalBad : ∀ i, i ∈ Good → ∀ R, LocalBad i R →
      foldedConcreteQFViewAccepts coord (localView i R) V inst R ∧
        foldedConcreteCandidateMatchesQFView coord i (localView i R) V inst R) :
    ∀ i, i ∈ Good →
      foldedConcreteCandidateUsesMulBranch coord i (LocalBad i) ∨
        foldedConcreteCandidateUsesInitialBranch coord i V inst (LocalBad i) := by
  intro i hi
  rcases hcandidateBranch i hi with hmul | hinit
  · exact Or.inl
      (foldedConcreteCandidateUsesMulBranch_of_viewMulCheck
        (F := F) (m := m) (Rand := Rand) coord i (LocalBad i) (localView i)
        hmul (fun R hR => ⟨(hactualLocalBad i hi R hR).1.1,
          (hactualLocalBad i hi R hR).2.1⟩))
  · rcases hinit with ⟨π, hinvalid, hvec⟩
    exact Or.inr
      (foldedConcreteCandidateUsesInitialBranch_of_viewInitialCheck
        (F := F) (m := m) coord i V inst (LocalBad i) (localView i)
        π hinvalid hvec (fun R hR => ⟨(hactualLocalBad i hi R hR).1.2,
          (hactualLocalBad i hi R hR).2.2⟩))

/--
In the multiplication case or the initial-verifier case, the local-bad event of a candidate has
probability at most `2 / |F|`.
-/
theorem fullVerifierLocalBad_le_two_div_card_of_candidateQFBranch
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hbranch :
      foldedConcreteCandidateUsesMulBranch coord i LocalBad ∨
        foldedConcreteCandidateUsesInitialBranch coord i V inst LocalBad) :
    eventProb LocalBad ≤ 2 / (Fintype.card F : ℝ) := by
  rcases hbranch with hmul | hinit
  · exact
      fullVerifierLocalBad_le_mulZero_of_subset
        (F := F) (m := m) (Rand := Rand) coord i LocalBad hmul.2 hmul.1
  · rcases hinit with ⟨π, hinvalid, hvec, hsubset⟩
    exact
      fullVerifierLocalBad_le_initialZero_of_subset
        (F := F) (m := m) (coord := coord) i V LocalBad hsubset hinvalid hvec

/--
The bound on the `⊥` event or a local-bad event over the verifier randomness, with local-bad
term `4 / |F|` per good candidate, when every local-bad sample of a good candidate satisfies the
multiplication identity or passes the initial-verifier check on the candidate's values.

The hypotheses ask every good candidate both to be a non-codeword (`hneq`) and to encode the
vector of the same invalid proof `π` (`hvec`). These are incompatible, so the theorem applies
only when `Good` is empty;
`foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_candidateQFBranch` asks for one of
the two cases per candidate.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_qfBranchBudget
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    {inst : Instance} {π : Proof}
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δBad : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hLocalBranch : ∀ i, i ∈ Good → ∀ R, LocalBad i R →
      foldedConcreteCandidateMulZeroEvent coord i R ∨
        foldedConcreteCandidateInitialZeroEvent coord i V inst R)
    (hneq : ∀ i, i ∈ Good →
      foldedConcreteCandidateVector coord i ≠
        quadraticHadamardVector (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)))
    (hinvalid : ¬ V.validProof inst π)
    (hvec : ∀ i, i ∈ Good →
      foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π))
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (4 / (Fintype.card F : ℝ)) := by
  have hLocal : ∀ i, i ∈ Good →
      eventProb (LocalBad i) ≤ 4 / (Fintype.card F : ℝ) := by
    intro i hi
    exact
      fullVerifierLocalBad_le_four_div_card_of_mulZero_or_initialZero_subset
        (F := F) (m := m) (Rand := Rand) (coord := coord) i V (LocalBad i)
        (hLocalBranch i hi) (hneq i hi) hinvalid (hvec i hi)
  exact
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_budget
      (F := F) (m := m) (Rand := Rand) f A
      hf hm hδ_pos hδ_le_one hfield_power hDir Good LocalBad
      hBad hLocal hδBad_nonneg (by positivity)

/--
The bound on the `⊥` event or a local-bad event over the verifier randomness when every good
candidate is in the multiplication or the initial-verifier case of DHK Lemma 6.12:

`2δ + (2 / δ³) δBad + (2 / δ³)² · 2 / |F| + (2 / δ³) · 2 / |F|`.

The other hypotheses are those of the folded list bound (homogeneous `f`, `m > 0`, `0 < δ ≤ 1`,
`1 / |F| ≤ δ⁸ / 16`, the coordinate-direction bound) and the bound `δBad` for candidates outside
`Good`. In the proof of DHK Lemma 6.10, Lemma 6.12 is what bounds the candidates of `L \ L*`.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_candidateQFBranch
    {ι F Rand Instance Proof : Type*} {m : ℕ}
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
    {δ δBad : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hLocalBranch : ∀ i, i ∈ Good →
      foldedConcreteCandidateUsesMulBranch coord i (LocalBad i) ∨
        foldedConcreteCandidateUsesInitialBranch coord i V inst (LocalBad i))
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  have hLocal : ∀ i, i ∈ Good →
      eventProb (LocalBad i) ≤ 2 / (Fintype.card F : ℝ) := by
    intro i hi
    exact
      fullVerifierLocalBad_le_two_div_card_of_candidateQFBranch
        (F := F) (m := m) (Rand := Rand) (coord := coord) i V inst
        (LocalBad i) (hLocalBranch i hi)
  exact
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_budget
      (F := F) (m := m) (Rand := Rand) f A
      hf hm hδ_pos hδ_le_one hfield_power hDir Good LocalBad
      hBad hLocal hδBad_nonneg (by positivity)

/--
The bound of
`foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_candidateQFBranch`, with the case
split for each good candidate stated on the local view: in the multiplication case, local-bad
samples pass the multiplication check and the view agrees with the candidate at `u₁, u₂, u₃`; in
the initial-verifier case, they pass the initial-verifier check and the view agrees with the
candidate at `z`.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_localViewBranch
    {ι F Rand Instance Proof : Type*} {m : ℕ}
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
    {δ δBad : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hviewBranch : ∀ i, i ∈ Good →
      (foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∧
        ∀ R, LocalBad i R →
          foldedConcreteQFViewMulCheck coord (localView i R) R ∧
            foldedConcreteCandidateMatchesMulView coord i (localView i R) R) ∨
        ∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π) ∧
              ∀ R, LocalBad i R →
                foldedConcreteQFViewInitialCheck coord (localView i R) V inst R ∧
                  foldedConcreteCandidateMatchesInitialView coord i (localView i R) V inst R)
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  exact
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_candidateQFBranch
      (F := F) (m := m) (Rand := Rand) (coord := coord) V inst f A
      hf hm hδ_pos hδ_le_one hfield_power hDir Good LocalBad
      hBad
      (foldedConcrete_candidateQFBranch_of_localViewBranch
        (F := F) (m := m) (Rand := Rand) (coord := coord) V inst Good LocalBad
        localView hviewBranch)
      hδBad_nonneg

/--
The bound of
`foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_candidateQFBranch`, given that each
good candidate is not a quadratic-Hadamard codeword or encodes an invalid proof, and that on its
local-bad samples the local view passes both checks and agrees with it at `u₁, u₂, u₃, z`.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualLocalBadView
    {ι F Rand Instance Proof : Type*} {m : ℕ}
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
    {δ δBad : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hcandidateBranch : ∀ i, i ∈ Good →
      foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
        ∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π))
    (hactualLocalBad : ∀ i, i ∈ Good → ∀ R, LocalBad i R →
      foldedConcreteQFViewAccepts coord (localView i R) V inst R ∧
        foldedConcreteCandidateMatchesQFView coord i (localView i R) V inst R)
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  exact
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_candidateQFBranch
      (F := F) (m := m) (Rand := Rand) (coord := coord) V inst f A
      hf hm hδ_pos hδ_le_one hfield_power hDir Good LocalBad
      hBad
      (foldedConcrete_candidateQFBranch_of_actualLocalBadView
        (F := F) (m := m) (Rand := Rand) (coord := coord) V inst Good LocalBad
        localView hcandidateBranch hactualLocalBad)
      hδBad_nonneg

/--
The local-bad event of a candidate `i` for the full verifier: the plane-vs-point test accepts,
`i` explains the value of `f` at the queried point, and the local view passes the
multiplication and initial-verifier checks and agrees with `i` at `u₁, u₂, u₃, z`.
-/
def foldedConcreteActualQFLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (localView :
      FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  HadLintest.linTestAccepts f A R.lintest ∧
    f (HadLintest.LinTestSample.query R.lintest) =
      i.1 (HadLintest.LinTestSample.query R.lintest) ∧
      foldedConcreteQFViewAccepts coord (localView R) V inst R ∧
        foldedConcreteCandidateMatchesQFView coord i (localView R) V inst R

/--
On `foldedConcreteActualQFLocalBad`, the local view passes both checks and agrees with the
candidate at `u₁, u₂, u₃, z`.
-/
theorem foldedConcrete_actualLocalBadView_of_actualQFLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (localView :
      FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (hbad : foldedConcreteActualQFLocalBad coord A i V inst localView R) :
    foldedConcreteQFViewAccepts coord (localView R) V inst R ∧
      foldedConcreteCandidateMatchesQFView coord i (localView R) V inst R := by
  exact hbad.2.2

/--
The bound on the `⊥` event or a local-bad event, with local-bad event
`foldedConcreteActualQFLocalBad`, when each good candidate is not a quadratic-Hadamard codeword or
encodes an invalid proof, and every candidate outside `Good` is accepted and matched with
probability at most `δBad`:

`2δ + (2 / δ³) δBad + (2 / δ³)² · 2 / |F| + (2 / δ³) · 2 / |F|`.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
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
    {δ δBad : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hcandidateBranch : ∀ i, i ∈ Good →
      foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
        ∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π))
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good
            (fun i R =>
              foldedConcreteActualQFLocalBad coord A i V inst (localView i) R) R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  exact
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualLocalBadView
      (F := F) (m := m) (Rand := Rand) (coord := coord) V inst f A
      hf hm hδ_pos hδ_le_one hfield_power hDir Good
      (fun i R => foldedConcreteActualQFLocalBad coord A i V inst (localView i) R)
      localView hBad hcandidateBranch
      (fun i _hi R hR =>
        foldedConcrete_actualLocalBadView_of_actualQFLocalBad
          (F := F) (m := m) (Rand := Rand) coord A i V inst (localView i) R hR)
      hδBad_nonneg

end

end Hadamard
end PCP.DHK
