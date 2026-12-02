import PCP.MRLowDegree.SpacePoint.Subspace

/-!
# Coordinate charts for the subspaces of the subspace-vs-point test

This file records the coordinate algebra needed for the representation-randomization step of
Appendix B of Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error".  A sample `(z, y₁, y₂)`
of the subspace-vs-point ("SpacePoint") test with independent generators gives linear
coordinates on its span (`spacePointGeneratorCoords`), and the coordinates of an explicit
linear combination of the generators are its coefficients
(`spacePointGeneratorCoords_linearCombination`).  For a second chart whose combinations lie in
that span, the change of coordinates is given by linear polynomials
(`spacePointCoordinateChangePoly`).
-/

namespace PCP.MRLowDegree
section
open DHK


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m : ℕ}

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

theorem spacePointGenerator_range_eq
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) :
    Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂) =
      ({z, embeddedDirection (F := F) y₁,
          embeddedDirection (F := F) y₂} : Set (ManifoldAmbient F m)) := by
  classical
  ext x
  constructor
  · intro hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i <;> simp [spacePointGenerator]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp [spacePointGenerator]⟩
    · exact ⟨1, by simp [spacePointGenerator]⟩
    · exact ⟨2, by simp [spacePointGenerator]⟩

/-- The span `spacePointSpanOfVectors z y₁ y₂` is the span of the three generators. -/
theorem spacePointSpanOfVectors_eq_generator_span
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) :
    spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ =
      Submodule.span F
        (Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂)) := by
  simp [spacePointSpanOfVectors, spacePointGenerator_range_eq]

/-- Finsupp linear-combination form of `spacePointLinearCombination`. -/
theorem finsupp_linearCombination_spacePointGenerator
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (a : Fin 3 → F) :
    Finsupp.linearCombination F
        (spacePointGenerator (K := K) (F := F) z y₁ y₂)
        (Finsupp.equivFunOnFinite.symm a) =
      spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a := by
  classical
  ext i
  simp only [Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype]
  rw [Fin.sum_univ_three]
  simp [spacePointLinearCombination, spacePointGenerator, Pi.add_apply,
    Pi.smul_apply]
  intro j
  simp

/--
The coordinates, with respect to the independent generators `z, y₁, y₂`, of a point of their
span.
-/
def spacePointGeneratorCoords
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (x : spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂) :
    Fin 3 → F :=
  Finsupp.equivFunOnFinite
    (hind.repr
      ⟨x.1, by
        rw [← spacePointSpanOfVectors_eq_generator_span
          (K := K) (F := F) z y₁ y₂]
        exact x.2⟩)

/--
The coordinates of the linear combination of the generators with coefficients `a` are `a`.
-/
theorem spacePointGeneratorCoords_linearCombination
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (a : Fin 3 → F) :
    spacePointGeneratorCoords (K := K) (F := F) (m := m) hind
        ⟨spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a,
          spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂ a⟩ =
      a := by
  classical
  unfold spacePointGeneratorCoords
  rw [← Equiv.apply_symm_apply (Finsupp.equivFunOnFinite) a]
  apply congrArg Finsupp.equivFunOnFinite
  apply LinearIndependent.repr_eq
  exact finsupp_linearCombination_spacePointGenerator
    (K := K) (F := F) z y₁ y₂ a

/-- The coordinate map, as a linear map on the span of the range of the generator family. -/
def spacePointRangeCoordsLinearMap
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂) :
    Submodule.span F
        (Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂)) →ₗ[F]
      (Fin 3 → F) :=
  (Finsupp.linearEquivFunOnFinite F F (Fin 3)).toLinearMap.comp hind.repr

/--
Coordinate combinations decompose as the sum of their three coordinate-axis
combinations.
-/
theorem spacePointLinearCombination_eq_sum_single
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (a : Fin 3 → F) :
    spacePointLinearCombination (K := K) (F := F) z y₁ y₂ a =
      ∑ j : Fin 3,
        a j • spacePointLinearCombination (K := K) (F := F) z y₁ y₂
          (Pi.single j 1) := by
  classical
  ext i
  rw [Fin.sum_univ_three]
  simp [spacePointLinearCombination, Pi.single, Pi.add_apply, Pi.smul_apply]

/--
The coefficient `(i, j)` of the change of coordinates: the `i`-th coordinate, in the chart
`(z, y₁, y₂)`, of the `j`-th generator of the chart `(z', y₁', y₂')`.
-/
def spacePointCoordinateChangeCoeff
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (z' : ManifoldAmbient F m) (y₁' y₂' : ManifoldDirection K m)
    (hmem : ∀ a : Fin 3 → F,
      spacePointLinearCombination (K := K) (F := F) z' y₁' y₂' a ∈
        Submodule.span F
          (Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂)))
    (i j : Fin 3) : F :=
  spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind
      ⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂' (Pi.single j 1),
        hmem (Pi.single j 1)⟩ i

/--
The linear polynomial `∑ⱼ cᵢⱼ Xⱼ` giving the `i`-th coordinate in the chart `(z, y₁, y₂)` as a
function of the coordinates in the chart `(z', y₁', y₂')`.
-/
def spacePointCoordinateChangePoly
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (z' : ManifoldAmbient F m) (y₁' y₂' : ManifoldDirection K m)
    (hmem : ∀ a : Fin 3 → F,
      spacePointLinearCombination (K := K) (F := F) z' y₁' y₂' a ∈
        Submodule.span F
          (Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂)))
    (i : Fin 3) : MvPolynomial (Fin 3) F :=
  ∑ j : Fin 3,
    MvPolynomial.C
        (spacePointCoordinateChangeCoeff (K := K) (F := F) (m := m)
          hind z' y₁' y₂' hmem i j) *
      MvPolynomial.X j

/-- The coordinate-change polynomials have total degree at most `1`. -/
theorem spacePointCoordinateChangePoly_totalDegree_le_one
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (z' : ManifoldAmbient F m) (y₁' y₂' : ManifoldDirection K m)
    (hmem : ∀ a : Fin 3 → F,
      spacePointLinearCombination (K := K) (F := F) z' y₁' y₂' a ∈
        Submodule.span F
          (Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂)))
    (i : Fin 3) :
    (spacePointCoordinateChangePoly (K := K) (F := F) (m := m)
      hind z' y₁' y₂' hmem i).totalDegree ≤ 1 := by
  classical
  unfold spacePointCoordinateChangePoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _hj
  calc
    (MvPolynomial.C
          (spacePointCoordinateChangeCoeff (K := K) (F := F) (m := m)
            hind z' y₁' y₂' hmem i j) *
        MvPolynomial.X j).totalDegree
        ≤ (MvPolynomial.C
              (spacePointCoordinateChangeCoeff (K := K) (F := F) (m := m)
                hind z' y₁' y₂' hmem i j) :
              MvPolynomial (Fin 3) F).totalDegree +
            (MvPolynomial.X j : MvPolynomial (Fin 3) F).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 := by simp

/-- Evaluating the `i`-th coordinate-change polynomial at `a` gives the `i`-th coordinate, in the
chart `(z, y₁, y₂)`, of the combination of `z', y₁', y₂'` with coefficients `a`. -/
theorem eval_spacePointCoordinateChangePoly
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (z' : ManifoldAmbient F m) (y₁' y₂' : ManifoldDirection K m)
    (hmem : ∀ a : Fin 3 → F,
      spacePointLinearCombination (K := K) (F := F) z' y₁' y₂' a ∈
        Submodule.span F
          (Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂)))
    (a : Fin 3 → F) (i : Fin 3) :
    MvPolynomial.eval a
        (spacePointCoordinateChangePoly (K := K) (F := F) (m := m)
          hind z' y₁' y₂' hmem i) =
      spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind
        ⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂' a,
          hmem a⟩ i := by
  classical
  unfold spacePointCoordinateChangePoly spacePointCoordinateChangeCoeff
  simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  have hdecomp_sub :
      (⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂' a,
          hmem a⟩ :
        Submodule.span F
          (Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂))) =
        ∑ j : Fin 3,
          a j •
            (⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂'
                (Pi.single j 1),
              hmem (Pi.single j 1)⟩ :
              Submodule.span F
                (Set.range
                  (spacePointGenerator (K := K) (F := F) z y₁ y₂))) := by
    ext r
    simp [spacePointLinearCombination_eq_sum_single
      (K := K) (F := F) z' y₁' y₂' a]
  calc
    (∑ x : Fin 3,
        spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind
            ⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂'
                (Pi.single x 1),
              hmem (Pi.single x 1)⟩ i *
          a x)
        =
          (∑ x : Fin 3,
            a x •
              spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind
                ⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂'
                    (Pi.single x 1),
                  hmem (Pi.single x 1)⟩) i := by
            simp [Finset.sum_apply, Pi.smul_apply, mul_comm]
    _ =
          spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind
            (∑ x : Fin 3,
              a x •
                (⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂'
                    (Pi.single x 1),
                  hmem (Pi.single x 1)⟩ :
                  Submodule.span F
                    (Set.range
                      (spacePointGenerator (K := K) (F := F) z y₁ y₂)))) i := by
            symm
            rw [map_sum]
            simp only [Finset.sum_apply]
            apply Finset.sum_congr rfl
            intro c _hc
            change
              spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind
                  ((a c) •
                    (⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂'
                        (Pi.single c 1),
                      hmem (Pi.single c 1)⟩ :
                      Submodule.span F
                        (Set.range
                          (spacePointGenerator (K := K) (F := F) z y₁ y₂)))) i =
                a c *
                  spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind
                    ⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂'
                        (Pi.single c 1),
                      hmem (Pi.single c 1)⟩ i
            have hmap :=
              LinearMap.map_smul
                (spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind)
                (a c)
                (⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂'
                    (Pi.single c 1),
                  hmem (Pi.single c 1)⟩ :
                  Submodule.span F
                    (Set.range
                      (spacePointGenerator (K := K) (F := F) z y₁ y₂)))
            simpa [Pi.smul_apply] using congrFun hmap i
    _ =
          spacePointRangeCoordsLinearMap (K := K) (F := F) (m := m) hind
            ⟨spacePointLinearCombination (K := K) (F := F) z' y₁' y₂' a,
              hmem a⟩ i := by
            rw [← hdecomp_sub]

end

end
end PCP.MRLowDegree
