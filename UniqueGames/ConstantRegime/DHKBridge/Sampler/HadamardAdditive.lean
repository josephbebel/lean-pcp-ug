import PCP.DHK.Hadamard.PlaneSupport
import UniqueGames.ConstantRegime.DHKBridge.Selection

/-!
# Additive explained bound for the concrete folded Hadamard/QF verifier

This file composes the abstract DHK additive machinery
(`UniqueGames/ConstantRegime/DHKBridge/Selection.lean`) with the concrete folded Hadamard/QF bad-event bound
`PCP.DHK.Hadamard.QuadraticConstraintGoodCandidates.paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_sharedView_queryPlaneSupport`.

It realizes §3 + §7 of `UniqueGames/ConstantRegime/docs/notes/dhk_chain_full_discharge_attempt.md`: the concrete paper bad
event `foldedConcreteFullVerifierPaperBadEvent` is *definitionally* the raw bad event
`(accept ∧ missesGood) ∨ multipleGoodMatch ∨ goodIndexedEvent`, so the existing `3δ` bound and the
abstract additive union bound combine to give

`eventProb (FullAccept) ≤ eventProb (Explained) + 3·δ`,

where `Explained` selects a good valid-QH candidate (`validQHGoodCandidates`) that matches the
observed value and is not locally bad.

The single remaining input is `hQuerySupport` — the verifier-geometry datum that the four QF query
points lie on the sampled lintest plane (`FoldedConcreteQFQueryPlaneSupport`).  As the discharge
note (§9) explains, this is the only thing standing between the current product-sampler model and a
literally unconditional bound; it is a sampler-geometry obligation, not a common-explanation
hypothesis.  Everything proved here is axiom-clean and sorry-free.
-/

namespace UniqueGames.ConstantRegime
namespace Hadamard

open PCP.DHK
open PCP.DHK.Hadamard
open PCP.DHK.Hadamard.QuadraticConstraintGoodCandidates Codes.Hadamard Probability

noncomputable section

variable {ι F Constraint Instance : Type*} {m : ℕ}
variable [Fintype ι] [DecidableEq ι]
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [DecidableEq Constraint]
variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]

/--
**Additive explained bound for the folded Hadamard/QF verifier (discharge note §7).**

Given the field/dimension budgets and the QF query-plane support datum `hQuerySupport`, the full
verifier's acceptance mass is at most the mass of the *explained* event plus the DHK error `3·δ`:

`eventProb FullAccept ≤ eventProb Explained + 3·δ`.

This is the DHK-faithful additive form; it is **not** the normalized `τ + (1-τ)·mass` form (which a
nonzero `3·δ` error does not yield).  Proof: the concrete paper bad event equals the raw bad event
definitionally, so `accept_le_rawExplained_add_badProb` applies with `ε = 3·δ` supplied by the
existing `paperBadEvent_prob_le_three_delta_..._queryPlaneSupport` theorem. -/
theorem fullAccept_le_explained_add_three_delta_of_queryPlaneSupport
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (view :
      FoldedConcreteQFVerifierSample ι F m (Constraint → F) →
        HadLintest.HadAmbient F m → F)
    (hQuerySupport :
      ∀ R,
        foldedConcreteFullQFViewAccepts coord system inst f A view R →
          FoldedConcreteQFQueryPlaneSupport coord
            (QuadraticConstraintQueries.initialVerifier (F := F) (system := system))
            inst A (view R) R) :
    eventProb (foldedConcreteFullQFViewAccepts coord system inst f A view) ≤
      eventProb
          (rawExplained
            (foldedConcreteFullVerifierObserved (m := m) f)
            (foldedConcreteFullVerifierCandidateValue (m := m) (f := f))
            (validQHGoodCandidates coord system inst f δ)
            (foldedConcreteCandidatePlaneLocalBad coord system inst f A view))
        + 3 * δ := by
  classical
  have hbad :
      eventProb
          (rawBadEvent
            (foldedConcreteFullQFViewAccepts coord system inst f A view)
            (foldedConcreteFullVerifierObserved (m := m) f)
            (foldedConcreteFullVerifierCandidateValue (m := m) (f := f))
            (validQHGoodCandidates coord system inst f δ)
            (foldedConcreteCandidatePlaneLocalBad coord system inst f A view))
        ≤ 3 * δ :=
    paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_sharedView_queryPlaneSupport
      coord system inst f A hf hm hδ_pos hδ_le_one hfield_power hDir view hQuerySupport
  exact
    accept_le_rawExplained_add_badProb
      (foldedConcreteFullQFViewAccepts coord system inst f A view)
      (foldedConcreteFullVerifierObserved (m := m) f)
      (foldedConcreteFullVerifierCandidateValue (m := m) (f := f))
      (validQHGoodCandidates coord system inst f δ)
      (foldedConcreteCandidatePlaneLocalBad coord system inst f A view)
      hbad

end

end Hadamard
end UniqueGames.ConstantRegime
