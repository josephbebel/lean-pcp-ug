import PCP.MRLowDegree.SpacePoint.Subspace
import PCP.MRLowDegree.Degree.LinearSubstitution

/-!
# Plane restrictions of local polynomials of the subspace-vs-point test

The decoding argument for the subspace-vs-point ("SpacePoint") low degree test of
Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, repeatedly
passes from a local polynomial on a sampled three-dimensional chart to its restrictions to
two-dimensional affine planes in the chart coordinates.  This file defines these restrictions
(`spacePointCoordinatePlanePullback`) and proves that they preserve the degree bound and
evaluate correctly, starting from the local degree predicate `SpacePointLocalDegreeLE`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d0 : ℕ}

/-- The affine plane `u ↦ offset + u₀ · dir₁ + u₁ · dir₂` in the trivariate chart
coordinates. -/
def spacePointCoordinatePlaneParam
    (offset dir₁ dir₂ : Fin 3 → F) (u : Fin 2 → F) : Fin 3 → F :=
  fun i => offset i + u 0 * dir₁ i + u 1 * dir₂ i

/--
The affine substitution `Xᵢ ↦ offsetᵢ + X₀ · dir₁ᵢ + X₁ · dir₂ᵢ` defining the plane
`spacePointCoordinatePlaneParam offset dir₁ dir₂`.
-/
def spacePointCoordinatePlaneSubstitution
    (offset dir₁ dir₂ : Fin 3 → F) (i : Fin 3) : MvPolynomial (Fin 2) F :=
  MvPolynomial.C (offset i) +
    MvPolynomial.C (dir₁ i) * MvPolynomial.X 0 +
      MvPolynomial.C (dir₂ i) * MvPolynomial.X 1

/-- Each coordinate function of a coordinate plane is affine-linear. -/
theorem spacePointCoordinatePlaneSubstitution_totalDegree_le_one
    (offset dir₁ dir₂ : Fin 3 → F) (i : Fin 3) :
    (spacePointCoordinatePlaneSubstitution (F := F) offset dir₁ dir₂ i).totalDegree ≤ 1 := by
  let p0 : MvPolynomial (Fin 2) F := MvPolynomial.C (offset i)
  let p1 : MvPolynomial (Fin 2) F := MvPolynomial.C (dir₁ i) * MvPolynomial.X 0
  let p2 : MvPolynomial (Fin 2) F := MvPolynomial.C (dir₂ i) * MvPolynomial.X 1
  have h0 : p0.totalDegree ≤ 1 := by
    simp [p0]
  have h1 : p1.totalDegree ≤ 1 := by
    calc
      p1.totalDegree ≤
          (MvPolynomial.C (dir₁ i) : MvPolynomial (Fin 2) F).totalDegree +
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  have h2 : p2.totalDegree ≤ 1 := by
    calc
      p2.totalDegree ≤
          (MvPolynomial.C (dir₂ i) : MvPolynomial (Fin 2) F).totalDegree +
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  change (p0 + p1 + p2).totalDegree ≤ 1
  exact (MvPolynomial.totalDegree_add (p0 + p1) p2).trans
    (max_le ((MvPolynomial.totalDegree_add p0 p1).trans (max_le h0 h1)) h2)

/-- The restriction of a trivariate polynomial to the plane
`spacePointCoordinatePlaneParam offset dir₁ dir₂`, as a bivariate polynomial. -/
def spacePointCoordinatePlanePullback
    (offset dir₁ dir₂ : Fin 3 → F) (P : MvPolynomial (Fin 3) F) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.aeval (spacePointCoordinatePlaneSubstitution (F := F) offset dir₁ dir₂) P

/-- Coordinate-plane pullback does not increase total degree. -/
theorem spacePointCoordinatePlanePullback_totalDegree_le
    (offset dir₁ dir₂ : Fin 3 → F) (P : MvPolynomial (Fin 3) F) :
    (spacePointCoordinatePlanePullback (F := F) offset dir₁ dir₂ P).totalDegree ≤
      P.totalDegree := by
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (spacePointCoordinatePlaneSubstitution (F := F) offset dir₁ dir₂)
    (spacePointCoordinatePlaneSubstitution_totalDegree_le_one (F := F) offset dir₁ dir₂)
    P

/-- Evaluation of the coordinate-plane pullback is evaluation on the plane. -/
theorem eval_spacePointCoordinatePlanePullback
    (offset dir₁ dir₂ : Fin 3 → F) (P : MvPolynomial (Fin 3) F) (u : Fin 2 → F) :
    MvPolynomial.eval u (spacePointCoordinatePlanePullback (F := F) offset dir₁ dir₂ P) =
      MvPolynomial.eval (spacePointCoordinatePlaneParam (F := F) offset dir₁ dir₂ u) P := by
  change MvPolynomial.aeval u
      (MvPolynomial.aeval
        (spacePointCoordinatePlaneSubstitution (F := F) offset dir₁ dir₂) P) =
    MvPolynomial.aeval (spacePointCoordinatePlaneParam (F := F) offset dir₁ dir₂ u) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : Fin 3 → F => MvPolynomial.aeval f P)
  funext i
  simp [spacePointCoordinatePlaneSubstitution, spacePointCoordinatePlaneParam, mul_comm]

/--
A local degree bound `SpacePointLocalDegreeLE` restricts to every two-dimensional coordinate
plane of the sampled trivariate chart.
-/
theorem SpacePointLocalDegreeLE.exists_coordinatePlanePolynomial
    {S : SpacePointSubspace K F m} {value : S.1 → F}
    (hlocal : SpacePointLocalDegreeLE (K := K) (F := F) (m := m) S value d0)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (offset dir₁ dir₂ : Fin 3 → F) :
    ∃ Q : MvPolynomial (Fin 2) F,
      Q.totalDegree ≤ d0 ∧
        ∀ u : Fin 2 → F,
          value
              ⟨spacePointLinearCombination (K := K) (F := F) z y₁ y₂
                  (spacePointCoordinatePlaneParam (F := F) offset dir₁ dir₂ u),
                spacePointLinearCombination_mem_of_eq (K := K) (F := F)
                  (S := S.1) (z := z) (y₁ := y₁) (y₂ := y₂) hS
                  (spacePointCoordinatePlaneParam (F := F) offset dir₁ dir₂ u)⟩ =
            MvPolynomial.eval u Q := by
  rcases hlocal z y₁ y₂ hS with ⟨P, hPdeg, hPeval⟩
  refine
    ⟨spacePointCoordinatePlanePullback (F := F) offset dir₁ dir₂ P,
      (spacePointCoordinatePlanePullback_totalDegree_le (F := F)
        offset dir₁ dir₂ P).trans hPdeg, ?_⟩
  intro u
  rw [hPeval]
  exact (eval_spacePointCoordinatePlanePullback (F := F) offset dir₁ dir₂ P u).symm

/--
The trivariate polynomial that the deterministic oracle assigns to a view restricts to every
coordinate plane with the same degree bound.
-/
theorem DeterministicSpacePointOracle.coordinatePlanePullback_totalDegree_le
    (A : DeterministicSpacePointOracle K F m d0)
    (view : ManifoldLDTView K F m) (offset dir₁ dir₂ : Fin 3 → F) :
    (spacePointCoordinatePlanePullback (F := F) offset dir₁ dir₂
      (A.toLowDegreeManifoldLDTOracle view)).totalDegree ≤ d0 := by
  exact (spacePointCoordinatePlanePullback_totalDegree_le (F := F) offset dir₁ dir₂
    (A.toLowDegreeManifoldLDTOracle view)).trans (A.toLowDegreeManifoldLDTOracle.degree_le view)

/--
Evaluating the restriction of the deterministic oracle's polynomial to a coordinate plane gives
the subspace-indexed oracle value at the corresponding point of the sampled subspace.
-/
theorem DeterministicSpacePointOracle.eval_coordinatePlanePullback
    (A : DeterministicSpacePointOracle K F m d0)
    (view : ManifoldLDTView K F m) (offset dir₁ dir₂ : Fin 3 → F) (u : Fin 2 → F) :
    MvPolynomial.eval u
        (spacePointCoordinatePlanePullback (F := F) offset dir₁ dir₂
          (A.toLowDegreeManifoldLDTOracle view)) =
      A.value (spacePointSubspaceOfView (K := K) (F := F) view)
        ⟨spacePointLinearCombination (K := K) (F := F)
            view.1 view.2.1 view.2.2
            (spacePointCoordinatePlaneParam (F := F) offset dir₁ dir₂ u),
          spacePointLinearCombination_mem_span (K := K) (F := F)
            view.1 view.2.1 view.2.2
            (spacePointCoordinatePlaneParam (F := F) offset dir₁ dir₂ u)⟩ := by
  rw [eval_spacePointCoordinatePlanePullback]
  exact DeterministicSpacePointOracle.eval_toLowDegreeManifoldLDTOracle
    (K := K) (F := F) (m := m) A view
    (spacePointCoordinatePlaneParam (F := F) offset dir₁ dir₂ u)

end

end
end PCP.MRLowDegree
