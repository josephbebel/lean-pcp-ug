import PCP.MRLowDegree.Theorem21.NonzeroOffDiagonalBridge
import PCP.MRLowDegree.Degree.ManifoldRestriction

/-!
# Restriction agreement for explaining global polynomials

The predicate `manifoldNonzeroBridgeGlobalExplains A P h` (the global polynomial `P` agrees with
the local oracle values of the hyper-view `h`) is phrased in the Section 8 product-sampler
coordinates of Moshkovitz–Raz, "Sub-Constant Error Low Degree Test of Almost Linear Size".
The Section 10 degree consolidation uses ordinary manifold restrictions.  This module proves
the algebraic translation: an explaining global polynomial agrees with the local trivariate
oracle on every parameter whose distinguished coordinate `t₀` is nonzero.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d₀ : ℕ}

/--
An explaining global polynomial agrees with the local oracle along ordinary manifold
restrictions on the nonzero `t₀` slice, in `ManifoldNonzeroCore` coordinates.
-/
theorem eval_manifoldRestrictionPolynomial_eq_local_of_bridgeGlobalExplains_core
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (c : ManifoldNonzeroCore F)
    (hexplains :
      manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m)
        A P (y₁, y₂)) :
    MvPolynomial.eval (manifoldNonzeroCoreParam (F := F) c)
        (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P) =
      MvPolynomial.eval (manifoldNonzeroCoreParam (F := F) c)
        (A (z, y₁, y₂)) := by
  let x : ManifoldAmbient F m :=
    (c.1 : F) • z +
      c.2.1 • embeddedDirection (K := K) (F := F) y₁ +
        c.2.2 • embeddedDirection (K := K) (F := F) y₂
  have hview :
      manifoldNonzeroBridgeView (K := K) (F := F) c (y₁, y₂) x =
        (z, y₁, y₂) := by
    have hbase :
        manifoldNonzeroBridgeBase (K := K) (F := F) c (y₁, y₂) x = z := by
      simpa [x] using
        manifoldNonzeroBridgeBase_of_query
          (K := K) (F := F) (m := m) c (y₁, y₂) z
    simp [manifoldNonzeroBridgeView, hbase]
  have hlocal :
      MvPolynomial.eval (manifoldNonzeroCoreParam (F := F) c)
          (A (z, y₁, y₂)) =
        MvPolynomial.eval x P := by
    simpa [manifoldNonzeroBridgeOracleValue, hview] using
      hexplains c x
  have hrestriction :
      MvPolynomial.eval (manifoldNonzeroCoreParam (F := F) c)
          (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P) =
        MvPolynomial.eval x P := by
    rw [eval_manifoldRestrictionPolynomial]
    apply congrArg (fun point : ManifoldAmbient F m => MvPolynomial.eval point P)
    funext i
    simp [x, manifoldNonzeroCoreParam, embeddedDirection]
  exact hrestriction.trans hlocal.symm

/--
An explaining global polynomial agrees with the local oracle along ordinary manifold
restrictions at every trivariate parameter whose distinguished coordinate is nonzero.
-/
theorem eval_manifoldRestrictionPolynomial_eq_local_of_bridgeGlobalExplains
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (t : ManifoldParam F)
    (ht₀ : t 0 ≠ 0)
    (hexplains :
      manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m)
        A P (y₁, y₂)) :
    MvPolynomial.eval t (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P) =
      MvPolynomial.eval t (A (z, y₁, y₂)) := by
  let c : ManifoldNonzeroCore F := (Units.mk0 (t 0) ht₀, (t 1, t 2))
  have hc : manifoldNonzeroCoreParam (F := F) c = t := by
    funext i
    fin_cases i <;> simp [c]
  rw [← hc]
  exact eval_manifoldRestrictionPolynomial_eq_local_of_bridgeGlobalExplains_core
    (K := K) (F := F) (m := m) (d₀ := d₀) A P z y₁ y₂ c hexplains

end

end
end PCP.MRLowDegree
