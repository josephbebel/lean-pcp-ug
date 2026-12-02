import PCP.DHK.Hadamard.QuadraticSoundness
import Codes.Hadamard.Soundness

/-!
# Heavy linear candidates and the checks of Lemma 6.12

A heavy linear candidate of the plane-vs-point linearity test, a linear map on `F^m`, is
transported along the coordinate equivalence `coord` to the quadratic-Hadamard query space, where
it is the Hadamard encoding of its coefficient vector (`foldedConcreteCandidateVector`). The two
checks in DHK Lemma 6.12 (Dinur–Harsha–Kindler, soundness of the quadratic-function checks against
linear provers) then apply to the candidate's values: the multiplication test, when the candidate
is not a quadratic-Hadamard codeword, and the initial-verifier check, when it encodes an invalid
proof vector. Each passes with probability at most `2 / |F|`.
-/

namespace PCP.DHK
namespace Hadamard
open Codes.Hadamard Probability

open scoped BigOperators

noncomputable section

variable {ι F : Type*} {m : ℕ}

/--
The coefficient vector of a heavy linear candidate in quadratic-Hadamard query coordinates: its
values at the images under `coord` of the coordinate basis vectors.
-/
def foldedConcreteCandidateVector
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ) :
    QuadraticIndex ι → F :=
  fun q => i.1 (coord (basisVector (K := F) q))

/--
A linear functional on a finite coordinate space is the Hadamard encoding of
its values on the coordinate basis.
-/
theorem linearMap_apply_eq_hadamard_basis
    [Fintype ι] [DecidableEq ι] [Field F]
    (L : (ι → F) →ₗ[F] F) (α : ι → F) :
    L α = hadamard (fun i => L (basisVector (K := F) i)) α := by
  have hrepr : Fintype.linearCombination F (fun i : ι => basisVector (K := F) i) α = α := by
    ext i
    rw [Fintype.linearCombination_apply]
    unfold basisVector
    simp
  calc
    L α = L (Fintype.linearCombination F (fun i : ι => basisVector (K := F) i) α) := by
      rw [hrepr]
    _ = ∑ i : ι, α i * L (basisVector (K := F) i) := by
      rw [Fintype.linearCombination_apply]
      rw [map_sum]
      simp
    _ = hadamard (fun i => L (basisVector (K := F) i)) α := by
      rfl

/--
Evaluating a heavy linear candidate at `coord α` is the Hadamard encoding of its coefficient
vector, evaluated at `α`.
-/
theorem foldedConcreteCandidate_eval_eq_hadamard_vector
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (α : QuadraticIndex ι → F) :
    i.1 (coord α) = hadamard (foldedConcreteCandidateVector coord i) α := by
  let L : (QuadraticIndex ι → F) →ₗ[F] F := i.1.comp coord.toLinearMap
  change L α = hadamard (fun q => L (basisVector (K := F) q)) α
  exact linearMap_apply_eq_hadamard_basis (F := F) (L := L) α

/--
The multiplication-test case of DHK Lemma 6.12 for a heavy linear candidate: if its coefficient
vector is not the quadratic-Hadamard encoding of its first-coordinate block, the multiplication
identity for random `β, γ` holds with probability at most `2 / |F|`.
-/
theorem foldedConcreteCandidate_mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (hneq : foldedConcreteCandidateVector coord i ≠
      quadraticHadamardVector (fun k => foldedConcreteCandidateVector coord i (Sum.inl k))) :
    eventProb
        (fun p : (ι → F) × (ι → F) =>
          i.1 (coord (linearQuery p.1)) * i.1 (coord (linearQuery p.2)) -
              i.1 (coord (productQuery p.1 p.2)) = 0)
      ≤ 2 / (Fintype.card F : ℝ) := by
  have hsound :=
    linearHadamard_mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard
      (K := F) (w := foldedConcreteCandidateVector coord i) hneq
  have hevent :
      (fun p : (ι → F) × (ι → F) =>
          i.1 (coord (linearQuery p.1)) * i.1 (coord (linearQuery p.2)) -
              i.1 (coord (productQuery p.1 p.2)) = 0) =
        (fun p : (ι → F) × (ι → F) =>
          hadamard (foldedConcreteCandidateVector coord i) (linearQuery p.1) *
              hadamard (foldedConcreteCandidateVector coord i) (linearQuery p.2) -
                hadamard (foldedConcreteCandidateVector coord i) (productQuery p.1 p.2) = 0) := by
    funext p
    rw [foldedConcreteCandidate_eval_eq_hadamard_vector]
    rw [foldedConcreteCandidate_eval_eq_hadamard_vector]
    rw [foldedConcreteCandidate_eval_eq_hadamard_vector]
  rw [hevent]
  exact hsound

/--
The initial-verifier case of DHK Lemma 6.12 for a heavy linear candidate: if its coefficient
vector is the quadratic-Hadamard encoding of the vector of an invalid proof `π`, the
initial-verifier check on the candidate's values accepts with probability at most `2 / |F|`.
-/
theorem foldedConcreteCandidate_initialVerifier_zero_eventProb_le_two_div_card
    {Rand Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    {inst : Instance} {π : Proof}
    (hinvalid : ¬ V.validProof inst π)
    (hvec : foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π)) :
    eventProb
        (fun R : Rand =>
          (V.poly inst R).constant + i.1 (coord (V.poly inst R).qhQuery) = 0)
      ≤ 2 / (Fintype.card F : ℝ) := by
  have hsound := V.soundness_qhQuery hinvalid
  have hevent :
      (fun R : Rand =>
          (V.poly inst R).constant + i.1 (coord (V.poly inst R).qhQuery) = 0) =
        (fun R : Rand =>
          (V.poly inst R).constant +
              quadraticHadamard (V.proofVector π) (V.poly inst R).qhQuery = 0) := by
    funext R
    rw [foldedConcreteCandidate_eval_eq_hadamard_vector]
    rw [hvec]
    rfl
  rw [hevent]
  exact hsound

end

end Hadamard
end PCP.DHK
