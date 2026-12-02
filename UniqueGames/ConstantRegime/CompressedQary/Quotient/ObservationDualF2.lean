import UniqueGames.ConstantRegime.CompressedQary.Quotient.PatchDualF2
import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseStitching

/-!
# Binary quotient observation systems as dual-image Grassmann observations

This file lifts the patch-level dual-image equivalence to weighted singleton hit mass for a
`QuotientObservationSystem`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instFactNatPrimeTwo_quotientObservationDual : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_quotientObservationDual : NeZero 2 :=
  ⟨by decide⟩

namespace QuotientObservationSystem

variable {dim r : ℕ} (Obs : QuotientObservationSystem 2 dim r)

/-- A singleton label explains an observation in the dual-image Grassmann sense. -/
def DualImageExplainedBy (lam : AffineLabelSpace 2 dim) (P : Obs.Patch) : Prop :=
  (Obs.patch P).observationFunctionalF2 (Obs.value P) =
    GrassmannAgreement.GrassmannFunctional.globalRestrict
      (GrassmannAgreement.dualEvalLinearF2 lam) (Obs.patch P).dualImageF2

instance instDecidablePred_dualImageExplainedBy
    (lam : AffineLabelSpace 2 dim) :
    DecidablePred (Obs.DualImageExplainedBy lam) := by
  classical
  infer_instance

theorem hitBy_singleton_iff_dualImageExplainedBy
    (lam : AffineLabelSpace 2 dim) (P : Obs.Patch) :
    Obs.HitBy ({lam} : Finset (AffineLabelSpace 2 dim)) P ↔
      Obs.DualImageExplainedBy lam P := by
  constructor
  · intro hhit
    rcases hhit with ⟨lam', hlam', hhit'⟩
    simp at hlam'
    subst lam'
    exact ((Obs.patch P).eval_iff_observationFunctionalF2_eq_globalRestrict
      (Obs.value P) lam).1 hhit'
  · intro hexpl
    refine ⟨lam, by simp, ?_⟩
    exact ((Obs.patch P).eval_iff_observationFunctionalF2_eq_globalRestrict
      (Obs.value P) lam).2 hexpl

/--
Singleton hit mass equals the weighted mass of observations explained by the corresponding
dual-image Grassmann restriction.
-/
theorem hitMass_singleton_eq_dualImageExplainedMass
    (lam : AffineLabelSpace 2 dim) :
    Obs.hitMass ({lam} : Finset (AffineLabelSpace 2 dim)) =
      CompatibleEdgeMass.weightedMass Obs.weight (Obs.DualImageExplainedBy lam) := by
  classical
  unfold hitMass CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue
  apply Finset.sum_congr rfl
  intro P _hP
  have hiff := Obs.hitBy_singleton_iff_dualImageExplainedBy lam P
  by_cases hhit : Obs.HitBy ({lam} : Finset (AffineLabelSpace 2 dim)) P
  · have hexpl : Obs.DualImageExplainedBy lam P := hiff.1 hhit
    simp [hhit, hexpl]
  · have hexpl : ¬ Obs.DualImageExplainedBy lam P := fun h => hhit (hiff.2 h)
    simp [hhit, hexpl]

end QuotientObservationSystem

end

end UniqueGames.ConstantRegime
