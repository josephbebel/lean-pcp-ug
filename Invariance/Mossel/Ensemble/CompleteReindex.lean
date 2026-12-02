import Invariance.Mossel.Ensemble.Complete
import Invariance.Mossel.CorrelatedSpaces.Reindex

/-!
# Reindexing complete finite orthonormal ensembles

This file transports a finite orthonormal ensemble, and a complete one, along an equivalence
`Ω ≃ Ω'` of finite probability spaces, the mass on `Ω'` being the pushforward
`FiniteProbabilityMass.reindexEquiv`. `Invariance.Mossel.LongCode.BlockOneEnsemble` uses it to
move the real long-code Fourier ensemble from `ZMod q` to the one-entry block `Fin 1 → ZMod q`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteOrthonormalEnsemble

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
variable {P : FiniteProbabilityMass Ω} {m : ℕ}

/-- Transport a finite orthonormal ensemble along an equivalence of spaces. -/
def reindexEquiv (e : Ω ≃ Ω') (E : FiniteOrthonormalEnsemble P m) :
    FiniteOrthonormalEnsemble (FiniteProbabilityMass.reindexEquiv e P) m where
  basis a ω' := E.basis a (e.symm ω')
  basis_zero := by
    funext ω'
    exact congrFun E.basis_zero (e.symm ω')
  orthonormal := by
    intro a b
    rw [FiniteProbabilityMass.reindexEquiv_avg]
    simpa using E.orthonormal a b

end FiniteOrthonormalEnsemble

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
variable {P : FiniteProbabilityMass Ω} {m : ℕ}

/-- Transport a complete finite orthonormal ensemble along an equivalence of spaces. -/
def reindexEquiv (e : Ω ≃ Ω') (E : CompleteFiniteOrthonormalEnsemble P m) :
    CompleteFiniteOrthonormalEnsemble (FiniteProbabilityMass.reindexEquiv e P) m where
  ensemble := E.ensemble.reindexEquiv e
  complete := by
    intro f
    funext ω'
    let f₀ : Ω → ℝ := fun ω => f (e ω)
    have hcomplete := congrFun (E.complete f₀) (e.symm ω')
    calc
      (E.ensemble.reindexEquiv e).linearEval
          (fun a : Fin (m + 1) =>
            (FiniteProbabilityMass.reindexEquiv e P).avg
              (fun ω : Ω' => f ω * (E.ensemble.reindexEquiv e).basis a ω))
          ω'
          =
        E.ensemble.linearEval
          (fun a : Fin (m + 1) =>
            P.avg (fun ω : Ω => f₀ ω * E.ensemble.basis a ω))
          (e.symm ω') := by
        unfold FiniteOrthonormalEnsemble.linearEval
        refine Finset.sum_congr rfl ?_
        intro a _ha
        have hcoeff :
            (FiniteProbabilityMass.reindexEquiv e P).avg
                (fun ω : Ω' => f ω * (E.ensemble.reindexEquiv e).basis a ω)
              =
            P.avg (fun ω : Ω => f₀ ω * E.ensemble.basis a ω) := by
          rw [FiniteProbabilityMass.reindexEquiv_avg]
          simp [FiniteOrthonormalEnsemble.reindexEquiv, f₀]
        change
          (FiniteProbabilityMass.reindexEquiv e P).avg
              (fun ω : Ω' => f ω * (E.ensemble.reindexEquiv e).basis a ω) *
            (E.ensemble.reindexEquiv e).basis a ω'
            =
          P.avg (fun ω : Ω => f₀ ω * E.ensemble.basis a ω) *
            E.ensemble.basis a (e.symm ω')
        rw [hcoeff]
        simp [FiniteOrthonormalEnsemble.reindexEquiv]
      _ = f ω' := by
        simpa [f₀] using hcomplete

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
