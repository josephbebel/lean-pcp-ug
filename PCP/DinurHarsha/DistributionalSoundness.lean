import PCP.DinurHarsha.Definitions
import PCP.Composition.DistributionalSoundness

/-!
# Distributional soundness for PCP decoders

This file states the distributional soundness of decodable PCPs, from
Dinur–Harsha–Kindler, *Polynomially Low Error PCPs with polyloglog n Queries via Modular
Composition*, for the finite `PCPDecoder` model of this component.  Unlike
`PCPDecoder.Soundness`, which is a joint list-soundness statement over `(j, R)`, one random
ideal proof is selected for each `R` and must explain the queried local view with error at
most `δ` for every fixed decoded index `j` (`DistributionalSoundness`).

`toProjectionDPCP` views a decoder as a `PCP.ProjectionDPCP`, and
`distributionalSoundness_iff_toProjectionDPCP` shows that the two notions of distributional
soundness agree.
-/

namespace PCP.DinurHarsha
section

noncomputable section

namespace PCPDecoder

variable {Stmt Message α β Rand : Type*} {k m q : ℕ} [Fintype Rand]
variable (D : PCPDecoder Stmt α k β m q Rand)

/--
A decoder proof `π` is valid for `x` (with encoding `E`) when there is a message `y` such
that `E y` is a valid witness and, on every random string `R`, the decoder outputs
`E y j` at every index `j`.
-/
def ValidProof (E : Message → Fin k → α) (x : Stmt) (π : Fin m → β) : Prop :=
  ∃ y : Message,
    D.validWitness x (E y) ∧
      ∀ (j : Fin k) (R : Rand),
        D.decode x j R (D.localView x π j R) = some (E y j)

/-- The statement `x` has a valid decoder proof (`ValidProof`) for the encoding `E`. -/
def HasValidProof (E : Message → Fin k → α) (x : Stmt) : Prop :=
  ∃ π : Fin m → β, D.ValidProof E x π

/-- By decoder completeness, every valid witness `E y` has a valid proof. -/
theorem exists_validProof_of_completeness
    (hcomplete : D.Completeness)
    (E : Message → Fin k → α)
    {x : Stmt} {y : Message}
    (hy : D.validWitness x (E y)) :
    ∃ π : Fin m → β,
      D.ValidProof E x π := by
  rcases hcomplete x (E y) hy with ⟨π, hπ⟩
  exact ⟨π, y, hy, hπ⟩

/--
The message encoded by a valid proof (a choice of the `y` in `ValidProof`). On an invalid
proof it is an arbitrary default; it is only used on valid proofs.
-/
noncomputable def decodedMessage [Nonempty Message]
    (E : Message → Fin k → α) (x : Stmt) (π : Fin m → β) : Message := by
  classical
  exact
    if hvalid : D.ValidProof E x π then
      Classical.choose hvalid
    else
      Classical.ofNonempty

/-- For a valid proof, `E (decodedMessage D E x π)` is a valid witness and the decoder outputs
its `j`-th coordinate at every `(j, R)`. -/
theorem decodedMessage_spec [Nonempty Message]
    (E : Message → Fin k → α)
    {x : Stmt} {π : Fin m → β}
    (hvalid : D.ValidProof E x π) :
    D.validWitness x (E (decodedMessage D E x π)) ∧
      ∀ (j : Fin k) (R : Rand),
        D.decode x j R (D.localView x π j R) =
          some (E (decodedMessage D E x π) j) := by
  simpa [decodedMessage, hvalid] using Classical.choose_spec hvalid

/--
A distributional explanation of the proof `π` for `x`, the random ideal proof of
Dinur–Harsha–Kindler distributional soundness: for each random string `R`, an optional
ideal proof `ideal R`, such that every selected ideal proof is a valid decoder proof for the
same statement (`ideal_valid`).
-/
structure DistributionalExplanation
    (E : Message → Fin k → α) (x : Stmt) (π : Fin m → β) where
  ideal : Rand → Option (Fin m → β)
  ideal_valid :
    ∀ (R : Rand) (πIdeal : Fin m → β),
      ideal R = some πIdeal → D.ValidProof E x πIdeal

namespace DistributionalExplanation

variable {D}

/--
At `(R, j)`, either the decoder rejects `π`, or an ideal proof is selected at `R` and the
local view of `π` at `(j, R)` equals that of the ideal proof.
-/
def ExplainsOrRejects {x : Stmt} {π : Fin m → β}
    {E : Message → Fin k → α}
    (explanation : D.DistributionalExplanation E x π)
    (R : Rand) (j : Fin k) : Prop :=
  D.decode x j R (D.localView x π j R) = none ∨
    ∃ πIdeal : Fin m → β,
      explanation.ideal R = some πIdeal ∧
        D.localView x π j R = D.localView x πIdeal j R

end DistributionalExplanation

/--
Dinur–Harsha–Kindler distributional soundness with error `δ`: for every statement `x` and
proof `π` there is a distributional explanation such that, for every index `j`, the
probability over `R` that it neither explains nor rejects (`ExplainsOrRejects`) is at most
`δ`. The ideal proof depends on `R` but not on `j`.
-/
def DistributionalSoundness (E : Message → Fin k → α) (δ : ℝ) : Prop :=
  ∀ (x : Stmt) (π : Fin m → β),
    ∃ explanation : D.DistributionalExplanation E x π,
      ∀ j : Fin k,
        Probability.eventProb
            (fun R : Rand => ¬ explanation.ExplainsOrRejects R j) ≤ δ

/--
The decoder `D` as a `PCP.ProjectionDPCP`: the local view at `(R, j)` is
`(x, R, j, D.localView x π j R)`, accepted iff `D.decode` does not return `none`.
The statement, randomness and index are kept in the view so that acceptance is
definitionally the decoder's test.
-/
def toProjectionDPCP (E : Message → Fin k → α) :
    PCP.ProjectionDPCP Stmt (Fin m → β) Rand (Fin k)
      (Stmt × (Rand × (Fin k × (Fin q → β)))) where
  localView := fun x π R j => (x, (R, (j, D.localView x π j R)))
  accepts := fun _x view =>
    D.decode view.1 view.2.2.1 view.2.1 view.2.2.2 ≠ none
  validProof := D.ValidProof E

/-- The symbol decoded from a local view of `toProjectionDPCP` (a default if `D` rejects). -/
noncomputable def decodedSymbol [Nonempty α]
    (view : Stmt × (Rand × (Fin k × (Fin q → β)))) : α :=
  (D.decode view.1 view.2.2.1 view.2.1 view.2.2.2).getD
    Classical.ofNonempty

/--
The decoded-symbol readout of a valid ideal proof is exactly the requested
coordinate of its encoded message.
-/
theorem toProjectionDPCP_decodedSymbol_eq_of_validProof
    [Nonempty Message] [Nonempty α]
    (E : Message → Fin k → α)
    {x : Stmt} {π : Fin m → β}
    (hvalid : (D.toProjectionDPCP E).validProof x π)
    (R : Rand) (j : Fin k) :
    D.decodedSymbol ((D.toProjectionDPCP E).localView x π R j) =
      E (decodedMessage D E x π) j := by
  have hdecode := (D.decodedMessage_spec E hvalid).2 j R
  simp [decodedSymbol, toProjectionDPCP, hdecode]

/--
`D.DistributionalSoundness E δ` is equivalent to the distributional soundness
`ProjectionDPCP.DistributionalSoundness δ` of `toProjectionDPCP`.
-/
theorem distributionalSoundness_iff_toProjectionDPCP
    (E : Message → Fin k → α)
    {δ : ℝ} :
    D.DistributionalSoundness E δ ↔
      (D.toProjectionDPCP E).DistributionalSoundness δ := by
  classical
  constructor
  · intro hsound x π
    rcases hsound x π with ⟨explanation, hbound⟩
    let genericExplanation :
        (D.toProjectionDPCP E).DistributionalExplanation x π :=
      { ideal := explanation.ideal
        ideal_valid := explanation.ideal_valid }
    refine ⟨genericExplanation, ?_⟩
    intro j
    simpa [DistributionalExplanation.ExplainsOrRejects,
      PCP.ProjectionDPCP.DistributionalExplanation.explainsOrRejects,
      PCP.ProjectionDPCP.acceptanceEvent, toProjectionDPCP,
      genericExplanation] using hbound j
  · intro hsound x π
    rcases hsound x π with ⟨genericExplanation, hbound⟩
    let explanation : D.DistributionalExplanation E x π :=
      { ideal := genericExplanation.ideal
        ideal_valid := genericExplanation.ideal_valid }
    refine ⟨explanation, ?_⟩
    intro j
    simpa [DistributionalExplanation.ExplainsOrRejects,
      PCP.ProjectionDPCP.DistributionalExplanation.explainsOrRejects,
      PCP.ProjectionDPCP.acceptanceEvent, toProjectionDPCP,
      explanation] using hbound j

end PCPDecoder

end

end
end PCP.DinurHarsha
