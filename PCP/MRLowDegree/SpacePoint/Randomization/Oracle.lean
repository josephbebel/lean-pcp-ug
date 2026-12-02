import PCP.MRLowDegree.SpacePoint.Randomization.Transport

/-!
# Deterministic SpacePoint oracles from randomized charts

Appendix B chooses, for each SpacePoint subspace, a representation-dependent
local polynomial and then views it semantically as a deterministic
subspace-indexed oracle.  This file proves the local algebra for that step:
a polynomial in one independent chart defines a point-value function on the
subspace, and coordinate transport preserves the degree bound in every other
representation of the same subspace.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d0 : ℕ}

namespace IndependentSpacePointChart

variable {S : SpacePointSubspace K F m}

/-- Semantic point-value function induced by a polynomial in an independent chart. -/
def valueFromPolynomial
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (P : MvPolynomial (Fin 3) F) (x : S.1) : F :=
  MvPolynomial.eval (chart.coords x) P

/--
Evaluating a chart polynomial at a point presented in another representation
equals evaluating the coordinate-transported polynomial in that other
representation's coordinates.
-/
theorem valueFromPolynomial_combinationPointOfSpanEq
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (P : MvPolynomial (Fin 3) F)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (a : Fin 3 → F) :
    chart.valueFromPolynomial P (combinationPointOfSpanEq hS a) =
      MvPolynomial.eval a (chart.transportPolynomial P hS) := by
  unfold valueFromPolynomial
  rw [chart.eval_transportPolynomial]

/--
Nonzero-sampler query form of `valueFromPolynomial_combinationPointOfSpanEq`.
This is the exact transport identity needed after conditioning on a sampled
SpacePoint subspace and then varying the chart representation.
-/
theorem valueFromPolynomial_manifoldNonzeroQuery
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (P : MvPolynomial (Fin 3) F)
    (R : ManifoldLDTNonzeroSample K F m)
    (hS :
      S.1 = spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) :
    chart.valueFromPolynomial P
        ⟨manifoldNonzeroQuery (K := K) (F := F) (m := m) R, by
          change
            spacePointLinearCombination (K := K) (F := F)
                R.2.z R.2.y₁ R.2.y₂
                (manifoldNonzeroParam (K := K) (F := F) (m := m) R) ∈ S.1
          exact spacePointLinearCombination_mem_of_eq
            (K := K) (F := F) (S := S.1) hS
            (manifoldNonzeroParam (K := K) (F := F) (m := m) R)⟩ =
      MvPolynomial.eval (manifoldNonzeroParam (K := K) (F := F) (m := m) R)
        (chart.transportPolynomial P hS) := by
  have hpoint :
      (⟨manifoldNonzeroQuery (K := K) (F := F) (m := m) R, by
          change
            spacePointLinearCombination (K := K) (F := F)
                R.2.z R.2.y₁ R.2.y₂
                (manifoldNonzeroParam (K := K) (F := F) (m := m) R) ∈ S.1
          exact spacePointLinearCombination_mem_of_eq
            (K := K) (F := F) (S := S.1) hS
            (manifoldNonzeroParam (K := K) (F := F) (m := m) R)⟩ : S.1) =
        combinationPointOfSpanEq hS
          (manifoldNonzeroParam (K := K) (F := F) (m := m) R) := by
    ext i
    simp [combinationPointOfSpanEq, manifoldNonzeroQuery, manifoldQuery,
      manifoldNonzeroToFull, spacePointLinearCombination]
  rw [hpoint]
  exact chart.valueFromPolynomial_combinationPointOfSpanEq P hS
    (manifoldNonzeroParam (K := K) (F := F) (m := m) R)

/--
A degree-`≤ d0` chart polynomial gives the SpacePoint local degree bound
`SpacePointLocalDegreeLE` for the induced semantic point-value function.
-/
theorem valueFromPolynomial_degree_le
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (P : MvPolynomial (Fin 3) F) (hPdeg : P.totalDegree ≤ d0) :
    SpacePointLocalDegreeLE (K := K) (F := F) (m := m) S
      (chart.valueFromPolynomial P) d0 := by
  intro z y₁ y₂ hS
  refine ⟨chart.transportPolynomial P hS, ?_, ?_⟩
  · exact (chart.transportPolynomial_totalDegree_le P hS).trans hPdeg
  · intro a
    unfold valueFromPolynomial
    rw [chart.eval_transportPolynomial]
    congr 1

end IndependentSpacePointChart

/--
An independent chart of a single SpacePoint subspace together with a trivariate polynomial of
total degree at most `d0` in that chart's coordinates.
-/
structure SpacePointChartPolynomial
    (K F : Type*) [Field K] [Field F] [Algebra K F] (m d0 : ℕ)
    (S : SpacePointSubspace K F m) where
  chart : IndependentSpacePointChart (K := K) (F := F) S
  poly : MvPolynomial (Fin 3) F
  degree_le : poly.totalDegree ≤ d0

namespace SpacePointChartPolynomial

variable {S : SpacePointSubspace K F m}

/-- The point-value function on the subspace defined by the chart polynomial. -/
def value
    (payload : SpacePointChartPolynomial K F m d0 S) (x : S.1) : F :=
  payload.chart.valueFromPolynomial payload.poly x

/-- The value of the chart polynomial at a point presented in another representation of the
same subspace equals the coordinate-transported polynomial evaluated there. -/
theorem value_combinationPointOfSpanEq
    (payload : SpacePointChartPolynomial K F m d0 S)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (a : Fin 3 → F) :
    payload.value (IndependentSpacePointChart.combinationPointOfSpanEq hS a) =
      MvPolynomial.eval a (payload.chart.transportPolynomial payload.poly hS) := by
  exact payload.chart.valueFromPolynomial_combinationPointOfSpanEq payload.poly hS a

/-- Nonzero-sampler query form of `value_combinationPointOfSpanEq`. -/
theorem value_manifoldNonzeroQuery
    (payload : SpacePointChartPolynomial K F m d0 S)
    (R : ManifoldLDTNonzeroSample K F m)
    (hS :
      S.1 = spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) :
    payload.value
        ⟨manifoldNonzeroQuery (K := K) (F := F) (m := m) R, by
          change
            spacePointLinearCombination (K := K) (F := F)
                R.2.z R.2.y₁ R.2.y₂
                (manifoldNonzeroParam (K := K) (F := F) (m := m) R) ∈ S.1
          exact spacePointLinearCombination_mem_of_eq
            (K := K) (F := F) (S := S.1) hS
            (manifoldNonzeroParam (K := K) (F := F) (m := m) R)⟩ =
      MvPolynomial.eval (manifoldNonzeroParam (K := K) (F := F) (m := m) R)
        (payload.chart.transportPolynomial payload.poly hS) := by
  exact payload.chart.valueFromPolynomial_manifoldNonzeroQuery payload.poly R hS

/-- The point-value function of a chart polynomial has local degree `≤ d0`. -/
theorem value_degree_le
    (payload : SpacePointChartPolynomial K F m d0 S) :
    SpacePointLocalDegreeLE (K := K) (F := F) (m := m) S payload.value d0 :=
  payload.chart.valueFromPolynomial_degree_le payload.poly payload.degree_le

end SpacePointChartPolynomial

/-- The zero point-value function has local degree `≤ d0` on every SpacePoint subspace. -/
theorem spacePointLocalDegreeLE_zero (S : SpacePointSubspace K F m) :
    SpacePointLocalDegreeLE (K := K) (F := F) (m := m) S (fun _ : S.1 => 0) d0 := by
  intro z y₁ y₂ hS
  refine ⟨0, ?_, ?_⟩
  · simp
  · intro a
    simp

/--
The deterministic SpacePoint oracle defined by an optional chart polynomial for each
subspace.  Subspaces without a selected independent chart receive the zero
local function.
-/
def DeterministicSpacePointOracle.ofChartPolynomialChoice
    (payload : ∀ S : SpacePointSubspace K F m,
      Option (SpacePointChartPolynomial K F m d0 S)) :
    DeterministicSpacePointOracle K F m d0 where
  value S x :=
    match payload S with
    | some data => data.value x
    | none => 0
  degree_le S := by
    cases h : payload S with
    | none =>
        simpa [h] using
          spacePointLocalDegreeLE_zero (K := K) (F := F) (m := m) (d0 := d0) S
    | some data =>
        simpa [h] using data.value_degree_le

end

end
end PCP.MRLowDegree
