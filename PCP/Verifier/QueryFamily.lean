import PCP.Verifier.QueryPadding
import Probability.Events.RandomFunction
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi

/-!
# Fiberwise query-PCP verifier families

A verifier family in the sense of `QueryPCPVerifier` uses one random-string type for all
statements of a given input size.  Some finite constructions, such as the constraint-graph
verifier, naturally produce a different random type for each statement.  This file carries out
the standard finite construction: take the product of all per-statement random spaces and let
the verifier for statement `φ` read only the `φ` coordinate (`QueryPCPVerifier.fiberwise`).  The
relevant marginal is exactly uniform, so completeness and soundness transfer without loss.

The last section first pads every per-statement verifier to the maximum proof length over the
finite statement type (`QueryPCPVerifier.fiberwisePadded`), so that statements with different
proof lengths can also be combined.
-/

namespace PCP
section
open Probability

noncomputable section

open scoped BigOperators

/-- Marginal of a finite dependent product at one coordinate. -/
theorem eventProb_eval_eq {X : Type*} [Fintype X] [DecidableEq X]
    {Y : X → Type*} [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    (x₀ : X) (E : Y x₀ → Prop) :
    eventProb (fun choice : (x : X) → Y x => E (choice x₀)) = eventProb E := by
  exact eventProb_dependentRandomFunction_fixedIndex_event_eq x₀ E

namespace QueryPCPVerifier

variable {Stmt : Type*} [Fintype Stmt] [DecidableEq Stmt]
variable {proofSize answerBits queryCount : ℕ}
variable (Rand : Stmt → Type*) [∀ φ, Fintype (Rand φ)]

/-- Combine per-statement unit-statement verifiers into one verifier over the
statement type by using product randomness and reading only the current
statement's coordinate. -/
def fiberwise
    (V : ∀ φ : Stmt, QueryPCPVerifier PUnit proofSize answerBits queryCount (Rand φ)) :
    QueryPCPVerifier Stmt proofSize answerBits queryCount ((φ : Stmt) → Rand φ) where
  query := fun φ sample i => (V φ).query PUnit.unit (sample φ) i
  acceptLocal := fun φ sample answers => (V φ).acceptLocal PUnit.unit (sample φ) answers
  validProof := fun φ π => (V φ).validProof PUnit.unit π

@[simp]
theorem fiberwise_accepts
    (V : ∀ φ : Stmt, QueryPCPVerifier PUnit proofSize answerBits queryCount (Rand φ))
    (φ : Stmt) (π : QueryProof proofSize answerBits) (sample : (φ : Stmt) → Rand φ) :
    (fiberwise Rand V).accepts φ π sample ↔ (V φ).accepts PUnit.unit π (sample φ) := by
  rfl

@[simp]
theorem fiberwise_hasValidProof_iff
    (V : ∀ φ : Stmt, QueryPCPVerifier PUnit proofSize answerBits queryCount (Rand φ))
    (φ : Stmt) :
    (fiberwise Rand V).HasValidProof φ ↔ (V φ).HasValidProof PUnit.unit := by
  rfl

/-- The product-randomness verifier has the same acceptance probability as the
per-statement verifier on the selected coordinate. -/
theorem fiberwise_acceptanceProb_eq
    [∀ φ, Nonempty (Rand φ)]
    (V : ∀ φ : Stmt, QueryPCPVerifier PUnit proofSize answerBits queryCount (Rand φ))
    (φ : Stmt) (π : QueryProof proofSize answerBits) :
    (fiberwise Rand V).acceptanceProb φ π = (V φ).acceptanceProb PUnit.unit π := by
  unfold acceptanceProb
  have heq :
      eventProb (fun sample : (φ : Stmt) → Rand φ =>
          (fiberwise Rand V).accepts φ π sample) =
        eventProb (fun sample : (φ : Stmt) → Rand φ =>
          (V φ).accepts PUnit.unit π (sample φ)) := by
    apply congrArg eventProb
    funext sample
    exact propext (fiberwise_accepts Rand V φ π sample)
  rw [heq]
  exact eventProb_eval_eq (Y := Rand) φ
    (fun r : Rand φ => (V φ).accepts PUnit.unit π r)

/-- Perfect completeness transfers from every per-statement verifier to the
fiberwise product-randomness verifier. -/
theorem fiberwise_completenessOne
    (V : ∀ φ : Stmt, QueryPCPVerifier PUnit proofSize answerBits queryCount (Rand φ))
    (hV : ∀ φ : Stmt, (V φ).CompletenessOne) :
    (fiberwise Rand V).CompletenessOne := by
  intro φ hvalid
  have hvalidBase : (V φ).HasValidProof PUnit.unit :=
    (fiberwise_hasValidProof_iff Rand V φ).mp hvalid
  obtain ⟨π, hπ⟩ := hV φ PUnit.unit hvalidBase
  exact ⟨π, fun sample => (fiberwise_accepts Rand V φ π sample).mpr (hπ (sample φ))⟩

/-- Soundness transfers from every per-statement verifier to the fiberwise
product-randomness verifier. -/
theorem fiberwise_soundness
    [∀ φ, Nonempty (Rand φ)]
    (V : ∀ φ : Stmt, QueryPCPVerifier PUnit proofSize answerBits queryCount (Rand φ))
    {ε : ℝ} (hV : ∀ φ : Stmt, (V φ).Soundness ε) :
    (fiberwise Rand V).Soundness ε := by
  intro φ hno π
  have hnoBase : ¬ (V φ).HasValidProof PUnit.unit := by
    intro hvalidBase
    exact hno ((fiberwise_hasValidProof_iff Rand V φ).mpr hvalidBase)
  rw [fiberwise_acceptanceProb_eq Rand V φ π]
  exact hV φ PUnit.unit hnoBase π

/-! ## Uniform proof-size padding over a finite statement family -/

variable {answerBits queryCount : ℕ}

omit [DecidableEq Stmt] in
/-- The finite maximum proof length needed by a statement-indexed verifier
family.  Empty statement types get maximum `0`, which is harmless because there
are no statements to query. -/
def uniformProofSize (proofLen : Stmt → ℕ) : ℕ :=
  Finset.univ.sup proofLen

omit [DecidableEq Stmt] in
/-- Every statement's proof length is bounded by the finite uniform maximum. -/
theorem proofSize_le_uniformProofSize (proofLen : Stmt → ℕ) (φ : Stmt) :
    proofLen φ ≤ uniformProofSize proofLen :=
  Finset.le_sup (f := proofLen) (Finset.mem_univ φ)

/-- First pad every per-statement verifier to the finite maximum proof length,
then combine the resulting family with product randomness. -/
def fiberwisePadded
    (proofLen : Stmt → ℕ)
    (Rand : Stmt → Type*) [∀ φ, Fintype (Rand φ)]
    (V : ∀ φ : Stmt,
      QueryPCPVerifier PUnit (proofLen φ) answerBits queryCount (Rand φ)) :
    QueryPCPVerifier Stmt (uniformProofSize proofLen) answerBits queryCount
      ((φ : Stmt) → Rand φ) :=
  fiberwise Rand fun φ => (V φ).padProofSize (proofSize_le_uniformProofSize proofLen φ)

@[simp]
theorem fiberwisePadded_hasValidProof_iff
    (proofLen : Stmt → ℕ)
    (Rand : Stmt → Type*) [∀ φ, Fintype (Rand φ)]
    (V : ∀ φ : Stmt,
      QueryPCPVerifier PUnit (proofLen φ) answerBits queryCount (Rand φ))
    (φ : Stmt) :
    (fiberwisePadded proofLen Rand V).HasValidProof φ ↔
      (V φ).HasValidProof PUnit.unit := by
  unfold fiberwisePadded
  rw [fiberwise_hasValidProof_iff]
  exact padProofSize_hasValidProof_iff (V φ)
    (proofSize_le_uniformProofSize proofLen φ) PUnit.unit

/-- Perfect completeness transfers through finite proof-size uniformization and
combination with product randomness. -/
theorem fiberwisePadded_completenessOne
    (proofLen : Stmt → ℕ)
    (Rand : Stmt → Type*) [∀ φ, Fintype (Rand φ)]
    (V : ∀ φ : Stmt,
      QueryPCPVerifier PUnit (proofLen φ) answerBits queryCount (Rand φ))
    (hV : ∀ φ : Stmt, (V φ).CompletenessOne) :
    (fiberwisePadded proofLen Rand V).CompletenessOne := by
  unfold fiberwisePadded
  apply fiberwise_completenessOne
  intro φ
  exact padProofSize_completenessOne (V φ)
    (proofSize_le_uniformProofSize proofLen φ) (hV φ)

/-- Soundness transfers through finite proof-size uniformization and
combination with product randomness. -/
theorem fiberwisePadded_soundness
    (proofLen : Stmt → ℕ)
    (Rand : Stmt → Type*) [∀ φ, Fintype (Rand φ)] [∀ φ, Nonempty (Rand φ)]
    (V : ∀ φ : Stmt,
      QueryPCPVerifier PUnit (proofLen φ) answerBits queryCount (Rand φ))
    {ε : ℝ} (hV : ∀ φ : Stmt, (V φ).Soundness ε) :
    (fiberwisePadded proofLen Rand V).Soundness ε := by
  unfold fiberwisePadded
  apply fiberwise_soundness
  intro φ
  exact padProofSize_soundness (V φ)
    (proofSize_le_uniformProofSize proofLen φ) (hV φ)

end QueryPCPVerifier

end

end
end PCP
