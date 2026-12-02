import PCP.Verifier.Basic

/-!
# Sequential repetition along a hitter sampler

This file proves the generic step behind the randomness-efficient sequential repetition used in
Dinur–Harsha–Kindler, "Polynomially Low Error PCPs with polyloglog n Queries via Modular
Composition" ("PCP theorem + randomness efficient sequential repetition"). A `HitterSampler`
chooses `t` base random strings from one sample; if every event of base probability at most `s`
contains all `t` chosen strings with probability at most `ε`, then running a verifier on all `t`
strings and accepting when every run accepts keeps perfect completeness and has soundness `ε`.
The samplers are built in `PCP.Repetition.Independent` (independent draws) and
`PCP.Repetition.ExpanderWalkHitter` (expander walks).
-/

namespace PCP
section
open Probability

noncomputable section

/--
A hitter sampler: a map `queries` from samples to `t`-tuples of base random strings such that
for every event `A` of base probability at most `s`, the probability over a uniform sample that
all `t` queried strings lie in `A` is at most `ε` (field `sound`).
-/
structure HitterSampler (Rand Sample : Type*) [Fintype Rand] [Fintype Sample]
    (t : ℕ) (s ε : ℝ) where
  queries : Sample → Fin t → Rand
  sound :
    ∀ A : Rand → Prop,
      eventProb A ≤ s →
        eventProb (fun ω : Sample => ∀ j : Fin t, A (queries ω j)) ≤ ε

namespace HitterSampler

variable {Stmt Proof Rand Sample : Type*} [Fintype Rand] [Fintype Sample]
variable {t : ℕ} {s ε : ℝ}

/-- Sequential repetition of a verifier along a hitter sampler: on sample `ω` it runs `V` on
each of the `t` random strings `H.queries ω j` and accepts iff all runs accept. -/
def sequentialRepeat (V : PCPVerifier Stmt Proof Rand)
    (H : HitterSampler Rand Sample t s ε) :
    PCPVerifier Stmt Proof Sample where
  accepts := fun φ π ω => ∀ j : Fin t, V.accepts φ π (H.queries ω j)
  validProof := V.validProof

/--
Perfect completeness is preserved by sequential repetition along any sampler.
-/
theorem sequentialRepeat_completenessOne
    (V : PCPVerifier Stmt Proof Rand)
    (H : HitterSampler Rand Sample t s ε)
    (hV : V.CompletenessOne) :
    (sequentialRepeat V H).CompletenessOne := by
  intro φ hvalid
  rcases hV φ hvalid with ⟨π, hπ⟩
  refine ⟨π, ?_⟩
  intro ω j
  exact hπ (H.queries ω j)

/--
Soundness of sequential repetition: if `V` has soundness `s`, the repeated verifier has
soundness `ε`.

For an invalid statement and a fixed proof, the base acceptance set has probability at most
`s`, and the repeated verifier accepts only if every queried string lies in that set.
-/
theorem sequentialRepeat_soundness
    (V : PCPVerifier Stmt Proof Rand)
    (H : HitterSampler Rand Sample t s ε)
    (hV : V.Soundness s) :
    (sequentialRepeat V H).Soundness ε := by
  intro φ hno π
  let A : Rand → Prop := fun R => V.accepts φ π R
  have hA : eventProb A ≤ s := by
    simpa [A, PCPVerifier.acceptanceProb] using hV φ hno π
  exact H.sound A hA

/--
Generic sequential repetition, completeness and soundness together: perfect
completeness is preserved and soundness is reduced to the sampler error `ε`.
-/
theorem sequentialRepetition_complete_sound
    (V : PCPVerifier Stmt Proof Rand)
    (H : HitterSampler Rand Sample t s ε)
    (hcomplete : V.CompletenessOne)
    (hsound : V.Soundness s) :
    (sequentialRepeat V H).CompletenessOne ∧
      (sequentialRepeat V H).Soundness ε :=
  ⟨sequentialRepeat_completenessOne V H hcomplete,
    sequentialRepeat_soundness V H hsound⟩

end HitterSampler

end

end
end PCP
