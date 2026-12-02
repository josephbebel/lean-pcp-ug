import PCP.MRLowDegree.Section8.Chart.IntersectionGeometry
import PCP.MRLowDegree.Degree.LinearSubstitution
import PCP.MRLowDegree.Section4.AffineFlatAlgebra

/-!
# Represented Section 8 spotting geometry

This module constructs the chartwise discrepancy polynomial from the
local represented-hyperplane polynomials (Section 8 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*).  The reusable algebraic step is an
affine-linear coordinate pullback for a represented flat whose carrier is
contained in another represented flat.  The discrepancy has total degree at most `d` when both
local polynomials do (`discrepancyPolynomial_totalDegree_le`) and is nonzero when they are
inconsistent (`discrepancyPolynomial_ne_zero_of_not_consistent`).
-/

namespace PCP.MRLowDegree
section
open DHK

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {k k' m : ℕ}

/-- Coordinate of the smaller flat's base point in the containing flat. -/
def carrierCoordinateBase
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) : Fin k → F :=
  Classical.choose (hsubset r.base_mem_carrier)

theorem point_carrierCoordinateBase
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) :
    s.point (carrierCoordinateBase (K := K) (F := F) s r hsubset) = r.base :=
  Classical.choose_spec (hsubset r.base_mem_carrier)

/-- Direction-coordinate of a smaller-flat basis direction in the containing flat. -/
def carrierCoordinateDirection
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) (t : Fin k') : Fin k → F :=
  Classical.choose
    (show r.directionVector (Pi.single t (1 : F)) ∈ s.directionCarrier by
      have hdir :
          r.point (Pi.single t (1 : F)) - r.base =
            r.directionVector (Pi.single t (1 : F)) := by
        exact r.point_sub_base (Pi.single t (1 : F))
      rw [← hdir]
      exact s.sub_mem_directionCarrier_of_mem_carrier
        (hsubset (r.point_mem_carrier (Pi.single t (1 : F))))
        (hsubset r.base_mem_carrier))

theorem directionVector_carrierCoordinateDirection
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) (t : Fin k') :
    s.directionVector
        (carrierCoordinateDirection (K := K) (F := F) s r hsubset t) =
      r.directionVector (Pi.single t (1 : F)) :=
  Classical.choose_spec
    (show r.directionVector (Pi.single t (1 : F)) ∈ s.directionCarrier by
      have hdir :
          r.point (Pi.single t (1 : F)) - r.base =
            r.directionVector (Pi.single t (1 : F)) := by
        exact r.point_sub_base (Pi.single t (1 : F))
      rw [← hdir]
      exact s.sub_mem_directionCarrier_of_mem_carrier
        (hsubset (r.point_mem_carrier (Pi.single t (1 : F))))
        (hsubset r.base_mem_carrier))

/-- The direction-vector map of a represented flat as an `F`-linear map. -/
def directionLinearMap (s : SubfieldAffineFlat K F k m) :
    (Fin k → F) →ₗ[F] (Fin m → F) where
  toFun := s.directionVector
  map_add' a b := s.directionVector_add a b
  map_smul' c a := by
    ext j
    simp [directionVector, subfieldCoordinateCombination, Finset.mul_sum, mul_assoc]

@[simp]
theorem directionLinearMap_apply
    (s : SubfieldAffineFlat K F k m) (a : Fin k → F) :
    directionLinearMap (K := K) (F := F) s a = s.directionVector a :=
  rfl

theorem finset_sum_smul_single_one (a : Fin k' → F) :
    (∑ t : Fin k', a t • (Pi.single t (1 : F) : Fin k' → F)) = a := by
  classical
  funext q
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro t _ht htq
    have hqt : q ≠ t := fun h => htq h.symm
    simp [Pi.single_eq_of_ne hqt]
  · intro hq
    simp at hq

/-- Affine coordinate map from the smaller flat into the containing flat. -/
def carrierCoordinateMap
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) (a : Fin k' → F) : Fin k → F :=
  carrierCoordinateBase (K := K) (F := F) s r hsubset +
    ∑ t : Fin k',
      a t • carrierCoordinateDirection (K := K) (F := F) s r hsubset t

/-- The affine coordinate map represents the same ambient point. -/
theorem point_carrierCoordinateMap
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) (a : Fin k' → F) :
    s.point (carrierCoordinateMap (K := K) (F := F) s r hsubset a) = r.point a := by
  classical
  let b := carrierCoordinateBase (K := K) (F := F) s r hsubset
  let d := carrierCoordinateDirection (K := K) (F := F) s r hsubset
  have hbase : s.point b = r.base :=
    point_carrierCoordinateBase (K := K) (F := F) s r hsubset
  have hdir : ∀ t : Fin k', s.directionVector (d t) =
      r.directionVector (Pi.single t (1 : F)) :=
    directionVector_carrierCoordinateDirection (K := K) (F := F) s r hsubset
  have hsum :
      s.directionVector (∑ t : Fin k', a t • d t) = r.directionVector a := by
    have hs :
        s.directionVector (∑ t : Fin k', a t • d t) =
          ∑ t : Fin k', a t • s.directionVector (d t) := by
      change directionLinearMap (K := K) (F := F) s (∑ t : Fin k', a t • d t) =
        ∑ t : Fin k', a t • directionLinearMap (K := K) (F := F) s (d t)
      simp [map_sum]
    have hr :
        r.directionVector a =
          ∑ t : Fin k', a t • r.directionVector (Pi.single t (1 : F)) := by
      have hmap :
          directionLinearMap (K := K) (F := F) r
              (∑ t : Fin k', a t • (Pi.single t (1 : F) : Fin k' → F)) =
            ∑ t : Fin k',
              a t • directionLinearMap (K := K) (F := F) r
                (Pi.single t (1 : F)) := by
        simp [map_sum]
      rw [finset_sum_smul_single_one a] at hmap
      simpa using hmap
    calc
      s.directionVector (∑ t : Fin k', a t • d t)
          = ∑ t : Fin k', a t • s.directionVector (d t) := hs
      _ = ∑ t : Fin k', a t • r.directionVector (Pi.single t (1 : F)) := by
            exact Finset.sum_congr rfl (fun t _ht => by rw [hdir t])
      _ = r.directionVector a := hr.symm
  calc
    s.point (carrierCoordinateMap (K := K) (F := F) s r hsubset a)
        = s.point b + s.directionVector (∑ t : Fin k', a t • d t) := by
          change s.point (b + ∑ t : Fin k', a t • d t) =
            s.point b + s.directionVector (∑ t : Fin k', a t • d t)
          rw [← s.point_add_directionVector b (∑ t : Fin k', a t • d t)]
    _ = r.base + r.directionVector a := by rw [hbase, hsum]
    _ = r.point a := rfl

/-- Coordinate polynomial for the nested-flat affine coordinate map. -/
def carrierCoordinatePolynomial
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) (i : Fin k) :
    MvPolynomial (Fin k') F :=
  MvPolynomial.C (carrierCoordinateBase (K := K) (F := F) s r hsubset i) +
    ∑ t : Fin k',
      MvPolynomial.C
          (carrierCoordinateDirection (K := K) (F := F) s r hsubset t i) *
        MvPolynomial.X t

theorem eval_carrierCoordinatePolynomial
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) (a : Fin k' → F) (i : Fin k) :
    MvPolynomial.eval a
        (carrierCoordinatePolynomial (K := K) (F := F) s r hsubset i) =
      carrierCoordinateMap (K := K) (F := F) s r hsubset a i := by
  classical
  simp [carrierCoordinatePolynomial, carrierCoordinateMap, Pi.add_apply, Finset.sum_apply,
    smul_eq_mul, mul_comm]

theorem carrierCoordinatePolynomial_totalDegree_le_one
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier) (i : Fin k) :
    (carrierCoordinatePolynomial (K := K) (F := F) s r hsubset i).totalDegree ≤ 1 := by
  classical
  unfold carrierCoordinatePolynomial
  have hconst :
      (MvPolynomial.C (carrierCoordinateBase (K := K) (F := F) s r hsubset i) :
          MvPolynomial (Fin k') F).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_C]
    omega
  have hsum :
      (∑ t : Fin k',
          MvPolynomial.C
              (carrierCoordinateDirection (K := K) (F := F) s r hsubset t i) *
            MvPolynomial.X t).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro t _ht
    calc
      (MvPolynomial.C
            (carrierCoordinateDirection (K := K) (F := F) s r hsubset t i) *
          MvPolynomial.X t : MvPolynomial (Fin k') F).totalDegree
          ≤ (MvPolynomial.C
                (carrierCoordinateDirection (K := K) (F := F) s r hsubset t i) :
              MvPolynomial (Fin k') F).totalDegree +
              (MvPolynomial.X t : MvPolynomial (Fin k') F).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 := by simp
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hconst hsum)

/-- Pull a polynomial on the containing flat's coordinates back to the smaller flat. -/
def carrierPullbackPolynomial
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier)
    (P : MvPolynomial (Fin k) F) : MvPolynomial (Fin k') F :=
  MvPolynomial.aeval (carrierCoordinatePolynomial (K := K) (F := F) s r hsubset) P

theorem eval_carrierPullbackPolynomial
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier)
    (P : MvPolynomial (Fin k) F) (a : Fin k' → F) :
    MvPolynomial.eval a
        (carrierPullbackPolynomial (K := K) (F := F) s r hsubset P) =
      MvPolynomial.eval (carrierCoordinateMap (K := K) (F := F) s r hsubset a) P := by
  unfold carrierPullbackPolynomial
  change MvPolynomial.aeval a
      (MvPolynomial.aeval (carrierCoordinatePolynomial (K := K) (F := F) s r hsubset) P) =
    MvPolynomial.aeval (carrierCoordinateMap (K := K) (F := F) s r hsubset a) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun φ : Fin k → F => MvPolynomial.aeval φ P)
  funext i
  exact eval_carrierCoordinatePolynomial (K := K) (F := F) s r hsubset a i

theorem carrierPullbackPolynomial_totalDegree_le
    (s : SubfieldAffineFlat K F k m) (r : SubfieldAffineFlat K F k' m)
    (hsubset : r.carrier ⊆ s.carrier)
    (P : MvPolynomial (Fin k) F) :
    (carrierPullbackPolynomial (K := K) (F := F) s r hsubset P).totalDegree ≤
      P.totalDegree :=
  totalDegree_aeval_le_of_totalDegree_le_one
    (carrierCoordinatePolynomial (K := K) (F := F) s r hsubset)
    (carrierCoordinatePolynomial_totalDegree_le_one (K := K) (F := F) s r hsubset)
    P

end SubfieldAffineFlat

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The intersection chart carrier lies in the left represented hyperplane. -/
theorem leftCarrier_subset :
    C.chart.carrier ⊆
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier := by
  intro x hx
  exact ((C.mem_chart_iff_mem_pair x).1 hx).1

omit [DecidableEq F] [Fintype Fˣ] in
/-- The intersection chart carrier lies in the right represented hyperplane. -/
theorem rightCarrier_subset :
    C.chart.carrier ⊆
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier := by
  intro x hx
  exact ((C.mem_chart_iff_mem_pair x).1 hx).2

/-- Pull the left local polynomial back to the intersection-chart coordinates. -/
def leftPullbackPolynomial
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    MvPolynomial (Fin (k - 1)) F :=
  SubfieldAffineFlat.carrierPullbackPolynomial
    (K := K) (F := F)
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)
    C.chart C.leftCarrier_subset (localPolynomial i)

/-- Pull the right local polynomial back to the intersection-chart coordinates. -/
def rightPullbackPolynomial
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    MvPolynomial (Fin (k - 1)) F :=
  SubfieldAffineFlat.carrierPullbackPolynomial
    (K := K) (F := F)
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j)
    C.chart C.rightCarrier_subset (localPolynomial j)

omit [DecidableEq F] [Fintype Fˣ] in
theorem leftCoordinateMap_eq_chart_coordinate
    (a : ManifoldAmbient F (k - 1)) :
    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).coordinateEquivCarrier.symm
        ⟨C.point a, C.point_mem_left a⟩) =
      SubfieldAffineFlat.carrierCoordinateMap
        (K := K) (F := F)
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)
        C.chart C.leftCarrier_subset a := by
  let H := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i
  apply H.point_injective
  have hsymm :
      H.point (H.coordinateEquivCarrier.symm ⟨C.point a, C.point_mem_left a⟩) =
        C.point a := by
    exact congrArg Subtype.val
      (H.coordinateEquivCarrier.apply_symm_apply ⟨C.point a, C.point_mem_left a⟩)
  calc
    H.point (H.coordinateEquivCarrier.symm ⟨C.point a, C.point_mem_left a⟩)
        = C.point a := hsymm
    _ = H.point
        (SubfieldAffineFlat.carrierCoordinateMap
          (K := K) (F := F) H C.chart C.leftCarrier_subset a) := by
          exact (SubfieldAffineFlat.point_carrierCoordinateMap
            (K := K) (F := F) H C.chart C.leftCarrier_subset a).symm

omit [DecidableEq F] [Fintype Fˣ] in
theorem rightCoordinateMap_eq_chart_coordinate
    (a : ManifoldAmbient F (k - 1)) :
    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).coordinateEquivCarrier.symm
        ⟨C.point a, C.point_mem_right a⟩) =
      SubfieldAffineFlat.carrierCoordinateMap
        (K := K) (F := F)
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j)
        C.chart C.rightCarrier_subset a := by
  let H := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j
  apply H.point_injective
  have hsymm :
      H.point (H.coordinateEquivCarrier.symm ⟨C.point a, C.point_mem_right a⟩) =
        C.point a := by
    exact congrArg Subtype.val
      (H.coordinateEquivCarrier.apply_symm_apply ⟨C.point a, C.point_mem_right a⟩)
  calc
    H.point (H.coordinateEquivCarrier.symm ⟨C.point a, C.point_mem_right a⟩)
        = C.point a := hsymm
    _ = H.point
        (SubfieldAffineFlat.carrierCoordinateMap
          (K := K) (F := F) H C.chart C.rightCarrier_subset a) := by
          exact (SubfieldAffineFlat.point_carrierCoordinateMap
            (K := K) (F := F) H C.chart C.rightCarrier_subset a).symm

omit [DecidableEq F] [Fintype Fˣ] in
theorem eval_leftPullbackPolynomial
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1)) :
    MvPolynomial.eval a (C.leftPullbackPolynomial localPolynomial) =
      C.leftLocalValue localPolynomial a := by
  let H := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i
  rw [leftPullbackPolynomial]
  rw [SubfieldAffineFlat.eval_carrierPullbackPolynomial]
  unfold leftLocalValue plowDimFixedCoreSection8LocalValue
  rw [C.leftCoordinateMap_eq_chart_coordinate a]

omit [DecidableEq F] [Fintype Fˣ] in
theorem eval_rightPullbackPolynomial
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1)) :
    MvPolynomial.eval a (C.rightPullbackPolynomial localPolynomial) =
      C.rightLocalValue localPolynomial a := by
  let H := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j
  rw [rightPullbackPolynomial]
  rw [SubfieldAffineFlat.eval_carrierPullbackPolynomial]
  unfold rightLocalValue plowDimFixedCoreSection8LocalValue
  rw [C.rightCoordinateMap_eq_chart_coordinate a]

omit [DecidableEq F] [Fintype Fˣ] in
theorem leftPullbackPolynomial_totalDegree_le
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    (C.leftPullbackPolynomial localPolynomial).totalDegree ≤
      (localPolynomial i).totalDegree :=
  SubfieldAffineFlat.carrierPullbackPolynomial_totalDegree_le
    (K := K) (F := F)
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)
    C.chart C.leftCarrier_subset (localPolynomial i)

omit [DecidableEq F] [Fintype Fˣ] in
theorem rightPullbackPolynomial_totalDegree_le
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    (C.rightPullbackPolynomial localPolynomial).totalDegree ≤
      (localPolynomial j).totalDegree :=
  SubfieldAffineFlat.carrierPullbackPolynomial_totalDegree_le
    (K := K) (F := F)
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j)
    C.chart C.rightCarrier_subset (localPolynomial j)

/-- The chartwise discrepancy polynomial: the left local polynomial minus the right local
polynomial, both pulled back to the intersection-chart coordinates. -/
def discrepancyPolynomial
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    MvPolynomial (Fin (k - 1)) F :=
  C.leftPullbackPolynomial localPolynomial - C.rightPullbackPolynomial localPolynomial

omit [DecidableEq F] [Fintype Fˣ] in
theorem eval_discrepancyPolynomial
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : ManifoldAmbient F (k - 1)) :
    MvPolynomial.eval a (C.discrepancyPolynomial localPolynomial) =
      C.leftLocalValue localPolynomial a - C.rightLocalValue localPolynomial a := by
  simp [discrepancyPolynomial, C.eval_leftPullbackPolynomial localPolynomial a,
    C.eval_rightPullbackPolynomial localPolynomial a]

/-- The discrepancy polynomial as a `DiscrepancyPolynomial` of the chart: its evaluation at
each chart coordinate is the difference of the two local values. -/
def discrepancyPolynomialData
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    C.DiscrepancyPolynomial localPolynomial where
  polynomial := C.discrepancyPolynomial localPolynomial
  eval_eq := C.eval_discrepancyPolynomial localPolynomial

omit [DecidableEq F] [Fintype Fˣ] in
/-- If both local polynomials have total degree at most `d`, so does the chart discrepancy
polynomial (the coordinate pullbacks are affine-linear). -/
theorem discrepancyPolynomial_totalDegree_le
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    {d : ℕ}
    (hleft : (localPolynomial i).totalDegree ≤ d)
    (hright : (localPolynomial j).totalDegree ≤ d) :
    (C.discrepancyPolynomial localPolynomial).totalDegree ≤ d := by
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le
      ((C.leftPullbackPolynomial_totalDegree_le localPolynomial).trans hleft)
      ((C.rightPullbackPolynomial_totalDegree_le localPolynomial).trans hright))

omit [Fintype Fˣ] in
/-- If the two local polynomials are not consistent on the intersection of their hyperplanes,
the chart discrepancy polynomial is nonzero. -/
theorem discrepancyPolynomial_ne_zero_of_not_consistent
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j) :
    C.discrepancyPolynomial localPolynomial ≠ 0 :=
  (C.discrepancyPolynomialData localPolynomial).polynomial_ne_zero_of_not_consistent hnon

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
