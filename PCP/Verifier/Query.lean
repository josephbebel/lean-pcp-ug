import PCP.Verifier.Basic

/-!
# Query-bounded PCP verifiers

Finite PCP verifiers with explicit proof length, answer size and query complexity, as in PCP
theorems that state these parameters. A proof is a table of `proofSize` symbols, each of
`answerBits` bits. On each random string the verifier reads `queryCount` proof locations and
applies a local predicate to the answers. `QueryPCPVerifier.toPCPVerifier` forgets the query
structure and gives a `PCPVerifier`.
-/

namespace PCP
section

noncomputable section

/-- A proof table with `proofSize` locations and `answerBits`-bit symbols. -/
abbrev QueryProof (proofSize answerBits : ℕ) :=
  Fin proofSize → Fin (2 ^ answerBits)

/--
A finite PCP verifier with explicit proof length, answer size and query count: on statement `φ`
and random string `R` it queries the locations `query φ R i` (for `i < queryCount`) and accepts if
`acceptLocal φ R` holds of the answers. `validProof φ π` says that `π` is a valid proof of `φ`.
-/
structure QueryPCPVerifier
    (Stmt : Type*) (proofSize answerBits queryCount : ℕ)
    (Rand : Type*) [Fintype Rand] where
  query : Stmt → Rand → Fin queryCount → Fin proofSize
  acceptLocal : Stmt → Rand → (Fin queryCount → Fin (2 ^ answerBits)) → Prop
  validProof : Stmt → QueryProof proofSize answerBits → Prop

namespace QueryPCPVerifier
open Probability

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ} [Fintype Rand]
variable (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)

/-- The answers of the proof `π` at the locations queried under the random string `R`. -/
def localView (φ : Stmt) (π : QueryProof proofSize answerBits) (R : Rand) :
    Fin queryCount → Fin (2 ^ answerBits) :=
  fun i => π (V.query φ R i)

/-- The verifier accepts the proof table `π` on `φ` and `R`: the local predicate holds of the
local view. -/
def accepts (φ : Stmt) (π : QueryProof proofSize answerBits) (R : Rand) : Prop :=
  V.acceptLocal φ R (V.localView φ π R)

/-- A statement has some valid proof table. -/
def HasValidProof (φ : Stmt) : Prop :=
  ∃ π : QueryProof proofSize answerBits, V.validProof φ π

/-- A fixed proof's acceptance probability. -/
def acceptanceProb (φ : Stmt) (π : QueryProof proofSize answerBits) : ℝ :=
  eventProb fun R : Rand => V.accepts φ π R

/-- Perfect completeness: every statement with a valid proof table has a proof table accepted on
every random string. -/
def CompletenessOne : Prop :=
  ∀ φ : Stmt, V.HasValidProof φ → ∃ π : QueryProof proofSize answerBits,
    ∀ R : Rand, V.accepts φ π R

/-- Soundness with error `ε`: on every statement with no valid proof table, every proof table is
accepted with probability at most `ε`. -/
def Soundness (ε : ℝ) : Prop :=
  ∀ φ : Stmt, ¬ V.HasValidProof φ → ∀ π : QueryProof proofSize answerBits,
    V.acceptanceProb φ π ≤ ε

/-- Forget the query structure and view a query-bounded verifier as an ordinary finite PCP. -/
def toPCPVerifier : PCPVerifier Stmt (QueryProof proofSize answerBits) Rand where
  accepts := V.accepts
  validProof := V.validProof

@[simp]
theorem toPCPVerifier_accepts
    (φ : Stmt) (π : QueryProof proofSize answerBits) (R : Rand) :
    V.toPCPVerifier.accepts φ π R = V.accepts φ π R :=
  rfl

@[simp]
theorem toPCPVerifier_validProof
    (φ : Stmt) (π : QueryProof proofSize answerBits) :
    V.toPCPVerifier.validProof φ π = V.validProof φ π :=
  rfl

end QueryPCPVerifier

end

end
end PCP
