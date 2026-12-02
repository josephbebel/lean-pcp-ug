import PCP.MRLowDegree.PlanePoint.SubspaceGlobalMean

/-!
# Global agreement as an average over coordinate fibers

This file proves the coordinate-block case of the subspace identity
`lowDegreeAgreementProb_eq_avg_subspace_pointSetAgreementRate`, using the decomposition
`F^(a+b) ≅ F^a × F^b` given by `Fin.appendEquiv`.  For fixed `s : F^a`, the map
`w ↦ Fin.append s w` is a bijection onto the affine subspace of points whose first `a`
coordinates are `s`.  The result: the global agreement `Pr_x[B x = eval x P]` equals the average
over `s` of the agreement rate on the fiber over `s`.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators

noncomputable section

/-- The global agreement probability `Pr_x[B x = eval x P]` over `F^(a+b)` equals the average,
over `s : F^a`, of the agreement rate of `w ↦ eval (Fin.append s w) P` with
`w ↦ B (Fin.append s w)` over `w : F^b`. -/
theorem lowDegreeAgreementProb_eq_avg_coordinateBlock_pointSetAgreementRate
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a b : ℕ}
    (B : (Fin (a + b) → F) → F) (P : MvPolynomial (Fin (a + b)) F) :
    Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := a + b) B P =
      Probability.avg (fun s : (Fin a → F) =>
        pointSetAgreementRate
          (fun w : (Fin b → F) => MvPolynomial.eval (Fin.append s w) P)
          (fun w : (Fin b → F) => B (Fin.append s w))) := by
  classical
  set e : (Fin (a + b) → F) ≃ (Fin a → F) × (Fin b → F) :=
    (Fin.appendEquiv a b).symm with he
  have hsymm : ∀ (s : Fin a → F) (w : Fin b → F), e.symm (s, w) = Fin.append s w := by
    intro s w
    rw [he, Equiv.symm_symm]
    rfl
  rw [lowDegreeAgreementProb_eq_avg_subspace_pointSetAgreementRate B P e]
  apply Probability.avg_eq_of_const
  intro s
  have e1 : (fun w : (Fin b → F) => MvPolynomial.eval (e.symm (s, w)) P) =
      (fun w : (Fin b → F) => MvPolynomial.eval (Fin.append s w) P) := by
    funext w; rw [hsymm]
  have e2 : (fun w : (Fin b → F) => B (e.symm (s, w))) =
      (fun w : (Fin b → F) => B (Fin.append s w)) := by
    funext w; rw [hsymm]
  rw [e1, e2]

end

end
end PCP.MRLowDegree
