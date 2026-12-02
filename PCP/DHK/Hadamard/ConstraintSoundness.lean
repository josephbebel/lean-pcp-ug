import PCP.DHK.Hadamard.VerifierEndpoint
import PCP.DHK.Hadamard.QuadraticVerifier

/-!
# Hadamard soundness bound for quadratic constraint systems

The bound `foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFLocalBad` of
`PCP.DHK.Hadamard.VerifierEndpoint`, with its `InitialVerifierCertificate` parameter taken to be
the random-linear-combination verifier of a finite quadratic constraint system
(`PCP.DHK.Hadamard.QuadraticVerifier`), as in DHK Lemma 6.8 (Dinur–Harsha–Kindler, the initial
verifier).
-/

namespace PCP.DHK
namespace Hadamard
open Codes.Hadamard Probability Codes

open scoped BigOperators

noncomputable section

/--
The bound on the `⊥` event or a local-bad event of the full verifier, for the initial verifier of
a quadratic constraint system, when every good candidate is not a quadratic-Hadamard codeword or
is the quadratic-Hadamard encoding of a vector that violates a constraint of the instance, and
every candidate outside `Good` is accepted and matched with probability at most `δBad`:

`2δ + (2 / δ³) δBad + (2 / δ³)² · 2 / |F| + (2 / δ³) · 2 / |F|`.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFLocalBad_quadraticConstraints
    {ι F Constraint Instance : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Constraint] [DecidableEq Constraint]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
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
        FoldedConcreteQFVerifierSample ι F m (Constraint → F) →
          HadLintest.HadAmbient F m → F)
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
        ∃ π : ι → F,
          ¬ (system inst).validVector π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector π)
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m (Constraint → F) =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good
            (fun i R =>
              foldedConcreteActualQFLocalBad coord A i
                (ExternalIngredients.QuadraticConstraintSystem.toInitialVerifierCertificate
                  (Constraint := Constraint) (Coord := ι) (K := F)
                  (Instance := Instance) (Proof := ι → F) system
                  (fun inst x => (system inst).validVector x)
                  (fun x => x)
                  (by
                    intro inst x
                    rfl))
                inst (localView i) R) R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  classical
  have : Nonempty (Constraint → F) := ⟨fun _ => 0⟩
  let V :
      ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F)
        Instance (ι → F) :=
    ExternalIngredients.QuadraticConstraintSystem.toInitialVerifierCertificate
      (Constraint := Constraint) (Coord := ι) (K := F)
      (Instance := Instance) (Proof := ι → F) system
      (fun inst x => (system inst).validVector x)
      (fun x => x)
      (by
        intro inst x
        rfl)
  have hcandidateBranchV : ∀ i, i ∈ Good →
      foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
        ∃ π : ι → F,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π) := by
    intro i hi
    rcases hcandidateBranch i hi with hmul | hinit
    · exact Or.inl hmul
    · rcases hinit with ⟨π, hπ, hvec⟩
      exact Or.inr ⟨π, by
        simpa [V, ExternalIngredients.QuadraticConstraintSystem.toInitialVerifierCertificate]
          using hπ, by
        simpa [V, ExternalIngredients.QuadraticConstraintSystem.toInitialVerifierCertificate]
          using hvec⟩
  simpa [V] using
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFLocalBad
      (F := F) (m := m) (Rand := Constraint → F) (Instance := Instance)
      (Proof := ι → F) coord V inst f A hf hm hδ_pos hδ_le_one
      hfield_power hDir Good localView hBad
      hcandidateBranchV hδBad_nonneg

end

end Hadamard
end PCP.DHK
