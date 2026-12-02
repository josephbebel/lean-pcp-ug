import PCP.MRLowDegree.SpacePoint.Randomization.Charts
import PCP.MRLowDegree.Degree.LinearSubstitution

/-!
# SpacePoint representation transport

Coordinate transport for the representation-randomization step of Appendix B of
Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error".  A nondegenerate representation
(an independent chart) of a SpacePoint subspace supplies linear coordinates on that subspace;
any other representation of the same subspace is transported into those coordinates by
degree-one coordinate polynomials, so transporting a local polynomial preserves its total
degree.
-/

namespace PCP.MRLowDegree
section
open DHK


noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d0 : ℕ}

/-- An independent chart of a SpacePoint subspace `S`: vectors `z, y₁, y₂` that are independent
in the sense of `spacePointIndependent` and span `S`. -/
structure IndependentSpacePointChart
    (S : SpacePointSubspace K F m) where
  z : ManifoldAmbient F m
  y₁ : ManifoldDirection K m
  y₂ : ManifoldDirection K m
  independent : spacePointIndependent (K := K) (F := F) z y₁ y₂
  span_eq : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂

/-- The SpacePoint subspaces that admit an independent chart. -/
abbrev IndependentSpacePointSubspace (K F : Type*) [Field K] [Field F] [Algebra K F]
    (m : ℕ) :=
  {S : SpacePointSubspace K F m // Nonempty (IndependentSpacePointChart (K := K) (F := F) S)}

/-- The independent charts of a fixed SpacePoint subspace. -/
abbrev SpacePointChartFiber
    (S : SpacePointSubspace K F m) :=
  IndependentSpacePointChart (K := K) (F := F) S

namespace IndependentSpacePointChart

variable {S : SpacePointSubspace K F m}

/-- The independent chart supplied by an independent manifold view. -/
def ofIndependentView
    (view : ManifoldLDTView K F m)
    (hind : spacePointIndependent (K := K) (F := F) view.1 view.2.1 view.2.2) :
    IndependentSpacePointChart (K := K) (F := F)
      (spacePointSubspaceOfView (K := K) (F := F) view) where
  z := view.1
  y₁ := view.2.1
  y₂ := view.2.2
  independent := hind
  span_eq := rfl

/-- The manifold view underlying an independent SpacePoint chart. -/
def view (chart : IndependentSpacePointChart (K := K) (F := F) S) :
    ManifoldLDTView K F m :=
  (chart.z, chart.y₁, chart.y₂)

/-- The chart generators, viewed as points of the indexed subspace. -/
def generatorPoint
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (i : Fin 3) : S.1 :=
  ⟨spacePointGenerator (K := K) (F := F) chart.z chart.y₁ chart.y₂ i, by
    rw [chart.span_eq, spacePointSpanOfVectors_eq_generator_span]
    exact Submodule.subset_span ⟨i, rfl⟩⟩

/-- A coordinate combination in an independent chart, viewed in the indexed subspace. -/
def combinationPoint
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (a : Fin 3 → F) : S.1 :=
  ⟨spacePointLinearCombination (K := K) (F := F) chart.z chart.y₁ chart.y₂ a, by
    rw [chart.span_eq]
    exact spacePointLinearCombination_mem_span
      (K := K) (F := F) chart.z chart.y₁ chart.y₂ a⟩

/-- The linear equivalence from the indexed subspace into the span of the chart generators. -/
def toGeneratorSpan
    (chart : IndependentSpacePointChart (K := K) (F := F) S) :
    S.1 →ₗ[F]
      Submodule.span F
        (Set.range (spacePointGenerator (K := K) (F := F) chart.z chart.y₁ chart.y₂)) where
  toFun x :=
    ⟨x.1, by
      rw [← spacePointSpanOfVectors_eq_generator_span
        (K := K) (F := F) chart.z chart.y₁ chart.y₂]
      rw [← chart.span_eq]
      exact x.2⟩
  map_add' x y := by
    ext i
    rfl
  map_smul' a x := by
    ext i
    rfl

/-- Finsupp-valued coordinates of a point in an independent chart. -/
def coordFinsupp
    (chart : IndependentSpacePointChart (K := K) (F := F) S) :
    S.1 →ₗ[F] Fin 3 →₀ F :=
  chart.independent.repr.comp chart.toGeneratorSpan

/-- Function-valued coordinates of a point in an independent chart. -/
def coords
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (x : S.1) : Fin 3 → F :=
  Finsupp.linearEquivFunOnFinite F F (Fin 3) (chart.coordFinsupp x)

/-- The coordinate map recovers the coefficients used in the chart itself. -/
theorem coords_combinationPoint
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (a : Fin 3 → F) :
    chart.coords (chart.combinationPoint a) = a := by
  classical
  unfold coords coordFinsupp combinationPoint toGeneratorSpan
  rw [← Equiv.apply_symm_apply (Finsupp.equivFunOnFinite) a]
  apply congrArg Finsupp.equivFunOnFinite
  apply chart.independent.repr_eq
  exact finsupp_linearCombination_spacePointGenerator
    (K := K) (F := F) chart.z chart.y₁ chart.y₂ a

/-- A generator from any representation of `S` is a point of `S`. -/
def generatorPointOfSpanEq
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (i : Fin 3) : S.1 :=
  ⟨spacePointGenerator (K := K) (F := F) z y₁ y₂ i, by
    rw [hS, spacePointSpanOfVectors_eq_generator_span]
    exact Submodule.subset_span ⟨i, rfl⟩⟩

/-- A coordinate combination from any representation of `S` is a point of `S`. -/
def combinationPointOfSpanEq
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (a : Fin 3 → F) : S.1 :=
  ⟨spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a, by
    rw [hS]
    exact spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂ a⟩

/-- Membership in the chart generator span for combinations from another representation of `S`. -/
theorem combination_mem_generatorSpan
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (a : Fin 3 → F) :
    spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a ∈
      Submodule.span F
        (Set.range (spacePointGenerator (K := K) (F := F) chart.z chart.y₁ chart.y₂)) := by
  rw [← spacePointSpanOfVectors_eq_generator_span
    (K := K) (F := F) chart.z chart.y₁ chart.y₂]
  rw [← chart.span_eq]
  exact (combinationPointOfSpanEq hS a).2

/--
The coordinate polynomial transporting another representation of the same
subspace into this chart.
-/
def transportCoordPolynomial
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (i : Fin 3) : MvPolynomial (Fin 3) F :=
  spacePointCoordinateChangePoly (K := K) (F := F) (m := m)
    chart.independent z y₁ y₂ (chart.combination_mem_generatorSpan hS) i

/-- Each transport coordinate is linear in the source representation coordinates. -/
theorem transportCoordPolynomial_totalDegree_le_one
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (i : Fin 3) :
    (chart.transportCoordPolynomial hS i).totalDegree ≤ 1 := by
  exact spacePointCoordinateChangePoly_totalDegree_le_one
    (K := K) (F := F) (m := m)
    chart.independent z y₁ y₂ (chart.combination_mem_generatorSpan hS) i

/-- The range-span coordinate map agrees with the chart coordinates. -/
theorem rangeCoordsLinearMap_toGeneratorSpan
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (x : S.1) :
    spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) chart.independent
        (chart.toGeneratorSpan x) =
      chart.coords x := by
  rfl

/-- Evaluation of transport coordinates gives the chart coordinates of the transported point. -/
theorem eval_transportCoordPolynomial
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (a : Fin 3 → F) (i : Fin 3) :
    MvPolynomial.eval a (chart.transportCoordPolynomial hS i) =
      chart.coords (combinationPointOfSpanEq hS a) i := by
  have hbase :=
    eval_spacePointCoordinateChangePoly
      (K := K) (F := F) (m := m)
      chart.independent z y₁ y₂ (chart.combination_mem_generatorSpan hS) a i
  calc
    MvPolynomial.eval a (chart.transportCoordPolynomial hS i) =
        spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) chart.independent
          ⟨spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a,
            chart.combination_mem_generatorSpan hS a⟩ i := by
          simpa [transportCoordPolynomial] using hbase
    _ = chart.coords (combinationPointOfSpanEq hS a) i := by
          have hx :
              (⟨spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a,
                chart.combination_mem_generatorSpan hS a⟩ :
                Submodule.span F
                  (Set.range
                    (spacePointGenerator (K := K) (F := F) chart.z chart.y₁ chart.y₂))) =
                chart.toGeneratorSpan (combinationPointOfSpanEq hS a) := by
            ext r
            rfl
          rw [hx, rangeCoordsLinearMap_toGeneratorSpan]

/-- Transport a local polynomial through another representation of the same subspace. -/
def transportPolynomial
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (P : MvPolynomial (Fin 3) F)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂) :
    MvPolynomial (Fin 3) F :=
  MvPolynomial.aeval (chart.transportCoordPolynomial hS) P

/-- Transporting along linear coordinates preserves total degree. -/
theorem transportPolynomial_totalDegree_le
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (P : MvPolynomial (Fin 3) F)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂) :
    (chart.transportPolynomial P hS).totalDegree ≤ P.totalDegree := by
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (chart.transportCoordPolynomial hS)
    (chart.transportCoordPolynomial_totalDegree_le_one hS)
    P

/-- Evaluation of a transported polynomial in the source representation. -/
theorem eval_transportPolynomial
    (chart : IndependentSpacePointChart (K := K) (F := F) S)
    (P : MvPolynomial (Fin 3) F)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hS : S.1 = spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂)
    (a : Fin 3 → F) :
    MvPolynomial.eval a (chart.transportPolynomial P hS) =
      MvPolynomial.eval (chart.coords (combinationPointOfSpanEq hS a)) P := by
  unfold transportPolynomial
  change MvPolynomial.aeval a
      (MvPolynomial.aeval (chart.transportCoordPolynomial hS) P) =
    MvPolynomial.aeval (chart.coords (combinationPointOfSpanEq hS a)) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun φ : Fin 3 → F => MvPolynomial.aeval φ P)
  funext i
  exact chart.eval_transportCoordPolynomial hS a i

end IndependentSpacePointChart

end

end
end PCP.MRLowDegree
