import PCP.MRLowDegree.ManifoldLDT.Sampler
import PCP.MRLowDegree.Degree.LinearSubstitution

/-!
# Restrictions of global polynomials to manifold views

The manifold-vs-point low-degree test of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, samples a base point `z`, two subfield directions `y₁, y₂`, and a
trivariate parameter `(t₀, t₁, t₂)`, then queries the global word at

`t₀ z + t₁ y₁ + t₂ y₂`.

This file defines the trivariate restriction of a global polynomial to the sampled manifold
(`manifoldRestrictionPolynomial`), proves that it does not increase total degree, and proves
the evaluation identity used to compare a global Reed–Muller candidate with the local trivariate
oracle (`eval_manifoldRestrictionPolynomial_manifoldParam`).
-/

namespace PCP.MRLowDegree
section

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}

/-- The `i`-th coordinate `α ↦ α₀ z_i + α₁ y₁_i + α₂ y₂_i` of the manifold parametrisation, as a
linear trivariate polynomial. -/
def manifoldCoordinatePolynomial
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (i : Fin m) : MvPolynomial (Fin 3) F :=
  MvPolynomial.C (z i) * MvPolynomial.X 0 +
    MvPolynomial.C (embeddedDirection (F := F) y₁ i) * MvPolynomial.X 1 +
      MvPolynomial.C (embeddedDirection (F := F) y₂ i) * MvPolynomial.X 2

/--
The restriction of a global polynomial `P` on `F^m` to the manifold
`α ↦ α₀ z + α₁ y₁ + α₂ y₂`, a trivariate polynomial.
-/
def manifoldRestrictionPolynomial
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin 3) F :=
  MvPolynomial.aeval (manifoldCoordinatePolynomial (F := F) z y₁ y₂) P

/-- Pointwise evaluation of the coordinate polynomial. -/
theorem eval_manifoldCoordinatePolynomial
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (t : ManifoldParam F) (i : Fin m) :
    MvPolynomial.eval t (manifoldCoordinatePolynomial (F := F) z y₁ y₂ i) =
      t 0 * z i + t 1 * embeddedDirection (F := F) y₁ i +
        t 2 * embeddedDirection (F := F) y₂ i := by
  simp [manifoldCoordinatePolynomial, mul_comm]

/-- Each coordinate of the manifold parametrisation has total degree at most one. -/
theorem manifoldCoordinatePolynomial_totalDegree_le_one
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (i : Fin m) :
    (manifoldCoordinatePolynomial (F := F) z y₁ y₂ i).totalDegree ≤ 1 := by
  let p0 : MvPolynomial (Fin 3) F :=
    MvPolynomial.C (z i) * MvPolynomial.X 0
  let p1 : MvPolynomial (Fin 3) F :=
    MvPolynomial.C (embeddedDirection (F := F) y₁ i) * MvPolynomial.X 1
  let p2 : MvPolynomial (Fin 3) F :=
    MvPolynomial.C (embeddedDirection (F := F) y₂ i) * MvPolynomial.X 2
  have h0 : p0.totalDegree ≤ 1 := by
    calc
      p0.totalDegree ≤ (MvPolynomial.C (z i) : MvPolynomial (Fin 3) F).totalDegree +
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  have h1 : p1.totalDegree ≤ 1 := by
    calc
      p1.totalDegree ≤
          (MvPolynomial.C (embeddedDirection (F := F) y₁ i) : MvPolynomial (Fin 3) F).totalDegree +
            (MvPolynomial.X 1 : MvPolynomial (Fin 3) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  have h2 : p2.totalDegree ≤ 1 := by
    calc
      p2.totalDegree ≤
          (MvPolynomial.C (embeddedDirection (F := F) y₂ i) : MvPolynomial (Fin 3) F).totalDegree +
            (MvPolynomial.X 2 : MvPolynomial (Fin 3) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  change (p0 + p1 + p2).totalDegree ≤ 1
  exact (MvPolynomial.totalDegree_add (p0 + p1) p2).trans
    (max_le ((MvPolynomial.totalDegree_add p0 p1).trans (max_le h0 h1)) h2)

/--
Evaluating the restricted trivariate polynomial at `t` is the same as
evaluating the original global polynomial at the manifold point
`t₀ z + t₁ y₁ + t₂ y₂`.
-/
theorem eval_manifoldRestrictionPolynomial
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (P : MvPolynomial (Fin m) F) (t : ManifoldParam F) :
    MvPolynomial.eval t (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P) =
      MvPolynomial.eval
        (fun i : Fin m =>
          t 0 * z i + t 1 * embeddedDirection (F := F) y₁ i +
            t 2 * embeddedDirection (F := F) y₂ i)
        P := by
  change MvPolynomial.aeval t
      (MvPolynomial.aeval (manifoldCoordinatePolynomial (F := F) z y₁ y₂) P) =
    MvPolynomial.aeval
      (fun i : Fin m =>
        t 0 * z i + t 1 * embeddedDirection (F := F) y₁ i +
          t 2 * embeddedDirection (F := F) y₂ i)
      P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : Fin m → F => MvPolynomial.aeval f P)
  funext i
  exact eval_manifoldCoordinatePolynomial z y₁ y₂ t i

/--
Restricting a global polynomial to a manifold view does not increase total
degree, because every substituted coordinate is linear.
-/
theorem manifoldRestrictionPolynomial_totalDegree_le
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (P : MvPolynomial (Fin m) F) :
    (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P).totalDegree ≤
      P.totalDegree := by
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (manifoldCoordinatePolynomial (F := F) z y₁ y₂)
    (manifoldCoordinatePolynomial_totalDegree_le_one z y₁ y₂)
    P

/--
The restriction identity for a test sample `R`: the local restriction evaluated at
`manifoldParam R` equals the global candidate evaluated at the queried point `manifoldQuery R`.
-/
theorem eval_manifoldRestrictionPolynomial_manifoldParam
    (R : ManifoldLDTSample K F m) (P : MvPolynomial (Fin m) F) :
    MvPolynomial.eval (manifoldParam R)
        (manifoldRestrictionPolynomial (F := F) R.2.z R.2.y₁ R.2.y₂ P) =
      MvPolynomial.eval (manifoldQuery R) P := by
  rw [eval_manifoldRestrictionPolynomial]
  apply congrArg (fun f : Fin m → F => MvPolynomial.eval f P)
  funext i
  simp [manifoldQuery, manifoldParam, Pi.add_apply, Pi.smul_apply]

end

end
end PCP.MRLowDegree
