import PCP.MRLowDegree.Degree.ManifoldRestriction
import PCP.MRLowDegree.Degree.TopHomogeneousLine
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Radial specialization of manifold restrictions

This file relates the trivariate manifold restriction of a global polynomial `P`, used by the
low-degree test of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, to
the univariate restriction `t ↦ P(t z)` along the line through the base point `z`.  Substituting
`α₀ = X, α₁ = α₂ = 0` into the manifold polynomial gives `P(X z)`
(`radialSpecialization_manifoldRestrictionPolynomial`).  Consequently, if the manifold restriction
has degree at most `d < deg P`, the top homogeneous part of `P` vanishes at `z`
(`topHomogeneous_eval_eq_zero_of_manifoldRestriction_totalDegree_le`).
-/

namespace PCP.MRLowDegree
section


noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}

/-- The radial specialization of the trivariate MR parameters:
`α₀ ↦ X`, `α₁ ↦ 0`, `α₂ ↦ 0`. -/
def radialCoordinatePolynomial (i : Fin 3) : Polynomial F :=
  if i = 0 then Polynomial.X else 0

/-- Restrict a trivariate polynomial to the radial line `(X,0,0)`. -/
def radialSpecializationPolynomial
    (Q : MvPolynomial (Fin 3) F) : Polynomial F :=
  MvPolynomial.aeval (radialCoordinatePolynomial (F := F)) Q

theorem radialCoordinatePolynomial_natDegree_le_one (i : Fin 3) :
    (radialCoordinatePolynomial (F := F) i).natDegree ≤ 1 := by
  by_cases hi : i = 0
  · simp [radialCoordinatePolynomial, hi]
  · simp [radialCoordinatePolynomial, hi]

/--
Radially specializing a monomial cannot produce univariate degree larger than
the original total degree.
-/
theorem radialSpecialization_monomial_natDegree_le_monomialTotalDegree
    (m₀ : Fin 3 →₀ ℕ) (c : F) :
    (MvPolynomial.aeval (radialCoordinatePolynomial (F := F))
        (MvPolynomial.monomial m₀ c)).natDegree ≤
      monomialTotalDegree m₀ := by
  classical
  rw [MvPolynomial.aeval_monomial]
  calc
    (algebraMap F (Polynomial F) c *
        m₀.prod fun i k => radialCoordinatePolynomial (F := F) i ^ k).natDegree
        ≤ (algebraMap F (Polynomial F) c).natDegree +
            (m₀.prod fun i k => radialCoordinatePolynomial (F := F) i ^ k).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 0 + (m₀.prod fun i k => radialCoordinatePolynomial (F := F) i ^ k).natDegree := by
          simp
    _ = (m₀.prod fun i k => radialCoordinatePolynomial (F := F) i ^ k).natDegree := by
          ring
    _ ≤ (∏ i ∈ m₀.support, radialCoordinatePolynomial (F := F) i ^ m₀ i).natDegree := by
          rfl
    _ ≤ ∑ i ∈ m₀.support,
          (radialCoordinatePolynomial (F := F) i ^ m₀ i).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ m₀.support, m₀ i * (radialCoordinatePolynomial (F := F) i).natDegree := by
          exact Finset.sum_le_sum fun i _hi => Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ m₀.support, m₀ i * 1 := by
          exact Finset.sum_le_sum fun i _hi =>
            Nat.mul_le_mul_left (m₀ i) (radialCoordinatePolynomial_natDegree_le_one (F := F) i)
    _ = monomialTotalDegree m₀ := by
          simp [monomialTotalDegree, Finsupp.sum]

/--
Radial specialization of a trivariate polynomial does not increase total
degree.
-/
theorem radialSpecializationPolynomial_natDegree_le_totalDegree
    (Q : MvPolynomial (Fin 3) F) :
    (radialSpecializationPolynomial (F := F) Q).natDegree ≤ Q.totalDegree := by
  classical
  unfold radialSpecializationPolynomial
  calc
    (MvPolynomial.aeval (radialCoordinatePolynomial (F := F)) Q).natDegree =
        (MvPolynomial.aeval (radialCoordinatePolynomial (F := F))
          (∑ m₀ ∈ Q.support,
            MvPolynomial.monomial m₀ ((Q).coeff (m₀)))).natDegree := by
          rw [← MvPolynomial.as_sum Q]
    _ =
        (∑ m₀ ∈ Q.support,
          MvPolynomial.aeval (radialCoordinatePolynomial (F := F))
            (MvPolynomial.monomial m₀ ((Q).coeff (m₀)))).natDegree := by
          rw [MvPolynomial.aeval_sum]
    _ ≤ Q.totalDegree := by
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro m₀ hm₀
          calc
            (MvPolynomial.aeval (radialCoordinatePolynomial (F := F))
                (MvPolynomial.monomial m₀ ((Q).coeff (m₀)))).natDegree
                ≤ monomialTotalDegree m₀ :=
                  radialSpecialization_monomial_natDegree_le_monomialTotalDegree
                    (F := F) m₀ ((Q).coeff (m₀))
            _ ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm₀

/--
The radial specialization of the MR manifold restriction is exactly the
ordinary line restriction `t ↦ t z` of the global polynomial.
-/
theorem radialSpecialization_manifoldRestrictionPolynomial
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (P : MvPolynomial (Fin m) F) :
    radialSpecializationPolynomial (F := F)
        (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P) =
      lineRestrictionPolynomial z P := by
  unfold radialSpecializationPolynomial manifoldRestrictionPolynomial lineRestrictionPolynomial
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun φ : Fin m → Polynomial F => MvPolynomial.aeval φ P)
  funext i
  simp [manifoldCoordinatePolynomial, radialCoordinatePolynomial, lineCoordinatePolynomial]

/--
If a manifold restriction has trivariate degree at most `d`, and `d` is below
the global top degree, then the top homogeneous part of the global polynomial
vanishes at the manifold base point.
-/
theorem topHomogeneous_eval_eq_zero_of_manifoldRestriction_totalDegree_le
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (P : MvPolynomial (Fin m) F) {d : ℕ}
    (hdeg :
      (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P).totalDegree ≤ d)
    (hd : d < P.totalDegree) :
    MvPolynomial.eval z (homogeneousDegreePart P.totalDegree P) = 0 := by
  apply topHomogeneous_eval_eq_zero_of_lineRestriction_natDegree_le z P
  · calc
      (lineRestrictionPolynomial z P).natDegree =
          (radialSpecializationPolynomial (F := F)
            (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P)).natDegree := by
            rw [radialSpecialization_manifoldRestrictionPolynomial]
      _ ≤ (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P).totalDegree :=
            radialSpecializationPolynomial_natDegree_le_totalDegree
              (F := F) (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P)
      _ ≤ d := hdeg
  · exact hd

end

end
end PCP.MRLowDegree
