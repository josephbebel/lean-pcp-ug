import PCP.DHK.Hadamard.VerifierQueries
import PCP.DHK.Hadamard.QuadraticVerifier

/-!
# Transcript bounds for the quadratic-constraint initial verifier

The bounds of `PCP.DHK.Hadamard.VerifierQueries`, where the local-bad event of a candidate is
stated over a tagged transcript of answers at the query points `u₁, u₂, u₃, z`, specialized from an
abstract `InitialVerifierCertificate` to the random-linear-combination verifier of a quadratic
constraint system (`initialVerifier`).
-/

namespace PCP.DHK
namespace Hadamard

open scoped BigOperators

noncomputable section

namespace QuadraticConstraintQueries
open Codes.Hadamard Probability Codes

variable {ι F Constraint Instance : Type*} {m : ℕ}
variable [Fintype ι] [DecidableEq ι]
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [DecidableEq Constraint]
variable [Nonempty (HadLintest.HadAmbient F m)]
variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

/-- The initial verifier certificate of a quadratic constraint system: proofs are coordinate
vectors, valid when they satisfy every constraint of the instance. -/
def initialVerifier
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F) :
    ExternalIngredients.InitialVerifierCertificate ι F (Constraint → F) Instance (ι → F) :=
  ExternalIngredients.QuadraticConstraintSystem.toInitialVerifierCertificate
    (Constraint := Constraint) (Coord := ι) (K := F)
    (Instance := Instance) (Proof := ι → F) system
    (fun inst x => (system inst).validVector x)
    (fun x => x)
    (by
      intro inst x
      rfl)

/--
`foldedConcreteActualQFTranscriptLocalBad` for `initialVerifier system`: the plane-vs-point test
accepts, `f` agrees with `i` at the queried point, and some transcript realized by `view` passes
both checks and agrees with `i` at the four query points.
-/
def actualQFTranscriptLocalBad
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m (Constraint → F)) : Prop :=
  foldedConcreteActualQFTranscriptLocalBad
    coord A i (initialVerifier (F := F) (system := system)) inst view R

/--
`foldedConcreteActualQFViewTranscriptLocalBad` for `initialVerifier system`: as
`actualQFTranscriptLocalBad`, with the transcript read off the local view at the four query points.
-/
def actualQFViewTranscriptLocalBad
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m (Constraint → F)) : Prop :=
  foldedConcreteActualQFViewTranscriptLocalBad
    coord A i (initialVerifier (F := F) (system := system)) inst view R

/--
The bound on the `⊥` event or a transcript local-bad event, for `initialVerifier system`, when every
good candidate is not a quadratic-Hadamard codeword or encodes a vector violating a constraint,
and every candidate outside `Good` is accepted and matched with probability at most `δBad`:

`2δ + (2 / δ³) δBad + (2 / δ³)² · 2 / |F| + (2 / δ³) · 2 / |F|`.
-/
theorem fullVerifier_bound_of_actualQFTranscriptLocalBad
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
              actualQFTranscriptLocalBad
                (F := F) coord A i system inst (localView i R) R) R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  classical
  let V := initialVerifier (F := F) (Constraint := Constraint) system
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
        change ¬ (system inst).validVector π
        exact hπ, by
        change foldedConcreteCandidateVector coord i = quadraticHadamardVector π
        exact hvec⟩
  simpa [actualQFTranscriptLocalBad, V, initialVerifier] using
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFTranscriptLocalBad
      (F := F) (m := m) (Rand := Constraint → F) (Instance := Instance)
      (Proof := ι → F) coord V inst f A hf hm hδ_pos hδ_le_one
      hfield_power hDir Good localView hBad
      hcandidateBranchV hδBad_nonneg

/--
The same bound with the transcript read off the local view at the four query points.
-/
theorem fullVerifier_bound_of_actualQFViewTranscriptLocalBad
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
              actualQFViewTranscriptLocalBad
                (F := F) coord A i system inst (localView i R) R) R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  classical
  let V := initialVerifier (F := F) (Constraint := Constraint) system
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
        change ¬ (system inst).validVector π
        exact hπ, by
        change foldedConcreteCandidateVector coord i = quadraticHadamardVector π
        exact hvec⟩
  simpa [actualQFViewTranscriptLocalBad, V, initialVerifier] using
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFViewTranscriptLocalBad
      (F := F) (m := m) (Rand := Constraint → F) (Instance := Instance)
      (Proof := ι → F) coord V inst f A hf hm hδ_pos hδ_le_one
      hfield_power hDir Good localView hBad
      hcandidateBranchV hδBad_nonneg

end QuadraticConstraintQueries

end

end Hadamard
end PCP.DHK
