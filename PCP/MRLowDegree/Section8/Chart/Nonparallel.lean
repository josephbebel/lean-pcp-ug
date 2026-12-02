import PCP.MRLowDegree.Section8.Chart.RightFunctional
import PCP.MRLowDegree.Section7.Hyperplane.DirectionQuotient
import PCP.MRLowDegree.Section4.AffineFlatAlgebra
import PCP.LinearAlgebra.DualCounting

/-!
# Coordinate cuts from nonparallel hyperplanes

For two represented hyperplanes `i`, `j` in `F^(n+2)` (Section 8 of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size*), the preimage of `j` in the chart coordinates of `i`
is the level set of a nonzero subfield affine functional as soon as the direction space of `i` is
not contained in that of `j`. This gives a right-preimage functional, hence a left-coordinate cut
and an intersection chart, for every pair with distinct direction classes
(`plowDimFixedCoreSection8IntersectionChartOfDistinctDirection`).

The file first proves the linear algebra: the `F`-span of the `K`-directions of a represented
`k`-flat (`SubfieldAffineFlat.largeDirectionSubmodule`) is its direction carrier and has
dimension `k`, and every represented hyperplane direction is the kernel of a nonzero functional
with coefficients in `K` (`SubfieldAffineFlat.exists_subfieldCoeff_kernel_eq_directionCarrier`).
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {k m : ℕ}

/-- The `F`-span of the `K`-valued direction vectors of a represented flat. -/
def largeDirectionSubmodule (s : SubfieldAffineFlat K F k m) :
    Submodule F (Fin m → F) :=
  Submodule.span F (Set.range fun i : Fin k =>
    embeddedSubfieldVector (K := K) (F := F) (s.direction i))

/-- The direction carrier of a represented flat is contained in the `F`-span of its directions. -/
theorem directionCarrier_subset_largeDirectionSubmodule
    (s : SubfieldAffineFlat K F k m) :
    s.directionCarrier ⊆ s.largeDirectionSubmodule (K := K) (F := F) := by
  classical
  rintro v ⟨a, rfl⟩
  unfold largeDirectionSubmodule directionVector subfieldCoordinateCombination
  have hsum_eq :
      (fun j : Fin m => ∑ i : Fin k, a i * algebraMap K F (s.direction i j)) =
        ∑ i : Fin k, a i •
          embeddedSubfieldVector (K := K) (F := F) (s.direction i) := by
    ext q
    simp [embeddedSubfieldVector]
  rw [hsum_eq]
  exact Submodule.sum_mem _ fun i _ => by
    have hi :
        embeddedSubfieldVector (K := K) (F := F) (s.direction i) ∈
          Set.range (fun i : Fin k =>
            embeddedSubfieldVector (K := K) (F := F) (s.direction i)) :=
      ⟨i, rfl⟩
    exact Submodule.smul_mem _ (a i) (Submodule.subset_span hi)

/-- The `F`-span of the directions of a represented flat is contained in its direction
carrier. -/
theorem largeDirectionSubmodule_subset_directionCarrier
    (s : SubfieldAffineFlat K F k m) :
    s.largeDirectionSubmodule (K := K) (F := F) ≤
      { carrier := s.directionCarrier
        zero_mem' := by
          exact ⟨0, by simp [directionVector]⟩
        add_mem' := by
          rintro u v ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a + b, s.directionVector_add a b⟩
        smul_mem' := by
          rintro c u ⟨a, rfl⟩
          refine ⟨fun i => c * a i, ?_⟩
          ext q
          simp [directionVector, subfieldCoordinateCombination, Finset.mul_sum, mul_assoc] } := by
  classical
  unfold largeDirectionSubmodule
  rw [Submodule.span_le]
  rintro v ⟨i, rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  ext q
  unfold directionVector subfieldCoordinateCombination embeddedSubfieldVector
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _hj hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    simp at hi

/-- The direction carrier of a represented flat equals the `F`-span of its directions. -/
theorem directionCarrier_eq_largeDirectionSubmodule
    (s : SubfieldAffineFlat K F k m) :
    s.directionCarrier = s.largeDirectionSubmodule (K := K) (F := F) := by
  ext v
  constructor
  · intro hv
    exact s.directionCarrier_subset_largeDirectionSubmodule (K := K) (F := F) hv
  · intro hv
    exact s.largeDirectionSubmodule_subset_directionCarrier (K := K) (F := F) hv

/-- A represented `k`-flat direction has large-field span of dimension `k`. -/
theorem largeDirectionSubmodule_finrank
    (s : SubfieldAffineFlat K F k m) :
    Module.finrank F (s.largeDirectionSubmodule (K := K) (F := F)) = k := by
  classical
  unfold largeDirectionSubmodule
  have hspan :
      Module.finrank F
          ↥(Submodule.span F (Set.range fun i : Fin k =>
            embeddedSubfieldVector (K := K) (F := F) (s.direction i))) =
        Fintype.card (Fin k) :=
    finrank_span_eq_card s.independent
  simpa [Fintype.card_fin] using hspan

/-- Evaluating a functional with coefficients in `K` on the `i`-th direction of a represented
flat gives the (embedded) `i`-th coefficient of the functional restricted to the chart. -/
theorem subfieldLinearFunctionalValue_embedded_direction_eq_chartCoeff
    (ambientCoeff : Fin m → K) (s : SubfieldAffineFlat K F k m) (i : Fin k) :
    subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff
        (embeddedSubfieldVector (K := K) (F := F) (s.direction i)) =
      algebraMap K F (chartFunctionalCoeff (K := K) ambientCoeff s i) := by
  classical
  unfold subfieldLinearFunctionalValue embeddedSubfieldVector chartFunctionalCoeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [map_mul]

/-- The functional `x ↦ ∑ coeff i * x i` on `F^m` with coefficients in `K`, as an `F`-linear
map. -/
def subfieldLinearFunctionalLinearMap {m : ℕ} (coeff : Fin m → K) :
    (Fin m → F) →ₗ[F] F where
  toFun := subfieldLinearFunctionalValue (K := K) (F := F) coeff
  map_add' := by
    intro x y
    unfold subfieldLinearFunctionalValue
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    unfold subfieldLinearFunctionalValue
    simp [Finset.mul_sum, mul_assoc, mul_comm]

@[simp]
theorem subfieldLinearFunctionalLinearMap_apply {m : ℕ}
    (coeff : Fin m → K) (x : Fin m → F) :
    subfieldLinearFunctionalLinearMap (K := K) (F := F) coeff x =
      subfieldLinearFunctionalValue (K := K) (F := F) coeff x :=
  rfl

theorem subfieldLinearFunctionalLinearMap_surjective_of_coeff_ne_zero {m : ℕ}
    {coeff : Fin m → K} (hcoeff : coeff ≠ 0) :
    Function.Surjective
      (subfieldLinearFunctionalLinearMap (K := K) (F := F) coeff) := by
  classical
  have hpivot_exists : ∃ pivot : Fin m, coeff pivot ≠ 0 := by
    by_contra hno
    apply hcoeff
    funext pivot
    by_contra hp
    exact hno ⟨pivot, hp⟩
  rcases hpivot_exists with ⟨pivot, hpivot⟩
  intro y
  refine ⟨Pi.single pivot (y / algebraMap K F (coeff pivot)), ?_⟩
  change subfieldLinearFunctionalValue (K := K) (F := F) coeff
      (Pi.single pivot (y / algebraMap K F (coeff pivot))) = y
  unfold subfieldLinearFunctionalValue
  rw [Finset.sum_eq_single pivot]
  · have hpivotF : algebraMap K F (coeff pivot) ≠ 0 :=
      (map_ne_zero (algebraMap K F)).2 hpivot
    rw [Pi.single_eq_same]
    field_simp [hpivotF]
  · intro i _hi hip
    simp [Pi.single_eq_of_ne hip]
  · intro hp
    simp at hp

theorem finrank_ker_subfieldLinearFunctionalLinearMap_of_coeff_ne_zero {k : ℕ}
    {coeff : Fin (k + 1) → K} (hcoeff : coeff ≠ 0) :
    Module.finrank F
        (LinearMap.ker (subfieldLinearFunctionalLinearMap (K := K) (F := F) coeff)) =
      k := by
  classical
  let L := subfieldLinearFunctionalLinearMap (K := K) (F := F) coeff
  have hrange : LinearMap.range L = ⊤ := by
    exact LinearMap.range_eq_top_of_surjective L
      (subfieldLinearFunctionalLinearMap_surjective_of_coeff_ne_zero
        (K := K) (F := F) hcoeff)
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  have hamb : Module.finrank F (Fin (k + 1) → F) = k + 1 := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  rw [hrange] at hsum
  have htop : Module.finrank F (⊤ : Submodule F F) = 1 := by
    simp
  have hsum' : 1 + Module.finrank F (LinearMap.ker L) = k + 1 := by
    simpa [hrange, htop, hamb] using hsum
  change Module.finrank F (LinearMap.ker L) = k
  omega

/--
The direction carrier of a represented hyperplane in `F^(k+1)` is the kernel of a nonzero
functional with coefficients in `K`.
-/
theorem exists_subfieldCoeff_kernel_eq_directionCarrier {k : ℕ}
    (s : SubfieldAffineFlat K F k (k + 1)) :
    ∃ coeff : Fin (k + 1) → K,
      coeff ≠ 0 ∧
        ∀ u : Fin (k + 1) → F,
          subfieldLinearFunctionalValue (K := K) (F := F) coeff u = 0 ↔
            u ∈ s.directionCarrier := by
  classical
  have hsum := Submodule.finrank_quotient_add_finrank s.directionSubmodule
  have hamb : Module.finrank K (Fin (k + 1) → K) = k + 1 := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  have hdir : Module.finrank K s.directionSubmodule = k :=
    s.directionSubmodule_finrank (K := K) (F := F)
  have hquot :
      Module.finrank K ((Fin (k + 1) → K) ⧸ s.directionSubmodule) = 1 := by
    rw [hdir, hamb] at hsum
    omega
  rcases exists_linearFunctional_ker_eq_of_quotient_finrank_one
      (K := K) (V := Fin (k + 1) → K) s.directionSubmodule hquot with
    ⟨coord, hker⟩
  let coeff : Fin (k + 1) → K :=
    (_root_.PCP.FiniteLinearAlgebra.piDualEquiv (Fin (k + 1)) K).symm coord
  have hcoeff_eq :
      (_root_.PCP.FiniteLinearAlgebra.piDualEquiv (Fin (k + 1)) K) coeff = coord := by
    simp [coeff]
  have hcoord_apply (u : Fin (k + 1) → K) :
      coord u = ∑ q : Fin (k + 1), u q * coeff q := by
    rw [← hcoeff_eq]
    exact _root_.PCP.FiniteLinearAlgebra.piDualEquiv_apply_apply coeff u
  have hdir_ne_top : s.directionSubmodule ≠ ⊤ := by
    intro htop
    have htop_fin : Module.finrank K s.directionSubmodule = k + 1 := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
      simp
    omega
  have hcoord_ne_zero : coord ≠ 0 := by
    intro hzero
    have hker_top : LinearMap.ker coord = ⊤ := (LinearMap.ker_eq_top).2 hzero
    exact hdir_ne_top (by rw [← hker, hker_top])
  have hcoeff_ne_zero : coeff ≠ 0 := by
    intro hzero
    apply hcoord_ne_zero
    apply LinearMap.ext
    intro u
    rw [hcoord_apply u]
    simp [hzero]
  have hkill (i : Fin k) :
      ∑ q : Fin (k + 1), coeff q * s.direction i q = 0 := by
    have hmem : s.direction i ∈ LinearMap.ker coord := by
      rw [hker]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hcoord_zero : coord (s.direction i) = 0 := by
      exact hmem
    calc
      (∑ q : Fin (k + 1), coeff q * s.direction i q)
          = ∑ q : Fin (k + 1), s.direction i q * coeff q := by
            apply Finset.sum_congr rfl
            intro q _hq
            ring
      _ = coord (s.direction i) := by
            rw [hcoord_apply]
      _ = 0 := hcoord_zero
  let LF := subfieldLinearFunctionalLinearMap (K := K) (F := F) coeff
  have hlarge_le_ker :
      s.largeDirectionSubmodule (K := K) (F := F) ≤ LinearMap.ker LF := by
    rw [largeDirectionSubmodule]
    rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    change LF (embeddedSubfieldVector (K := K) (F := F) (s.direction i)) = 0
    change
      subfieldLinearFunctionalValue (K := K) (F := F) coeff
          (embeddedSubfieldVector (K := K) (F := F) (s.direction i)) = 0
    rw [subfieldLinearFunctionalValue_embedded_direction_eq_chartCoeff
      (K := K) (F := F) coeff s i]
    change algebraMap K F (∑ q : Fin (k + 1), coeff q * s.direction i q) = 0
    rw [hkill i]
    simp
  have hlarge_eq_ker :
      s.largeDirectionSubmodule (K := K) (F := F) = LinearMap.ker LF := by
    apply Submodule.eq_of_le_of_finrank_eq hlarge_le_ker
    rw [largeDirectionSubmodule_finrank (K := K) (F := F) s]
    rw [finrank_ker_subfieldLinearFunctionalLinearMap_of_coeff_ne_zero
      (K := K) (F := F) hcoeff_ne_zero]
  refine ⟨coeff, hcoeff_ne_zero, ?_⟩
  intro u
  change LF u = 0 ↔ u ∈ s.directionCarrier
  rw [directionCarrier_eq_largeDirectionSubmodule (K := K) (F := F) s]
  rw [hlarge_eq_ker]
  constructor
  · intro h
    exact h
  · intro h
    exact h

end SubfieldAffineFlat

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/-- The `F`-span of the directions of the represented hyperplane with index `i`. -/
def plowDimRepresentedHyperplaneDirectionSubmodule
    {k : ℕ} (i : PlowDimRepresentedHyperplaneIndex K F k) :
    Submodule F (ManifoldAmbient F (k + 1)) :=
  (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).largeDirectionSubmodule
    (K := K) (F := F)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The direction submodule of a represented hyperplane is the direction of its direction class
`RepresentedHyperplaneDirection.ofIndex i` (true by definition). -/
theorem plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex
    {k : ℕ} (i : PlowDimRepresentedHyperplaneIndex K F k) :
    plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) i =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k)
        (RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i) := by
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- If `i` and `j` have distinct direction classes, the direction space of `i` is not contained
in that of `j`. -/
theorem plowDimRepresentedHyperplaneDirection_not_le_of_ofIndex_ne
    {k : ℕ} {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := k) j) :
    ¬ plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) i ≤
      plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) j := by
  rw [plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex (K := K) (F := F) i]
  rw [plowDimRepresentedHyperplaneDirectionSubmodule_eq_ofIndex (K := K) (F := F) j]
  exact
    (codim_one_direction_transverse_of_ne
      (K := F) (V := ManifoldAmbient F (k + 1))
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k))
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k))
      (RepresentedHyperplaneDirection.dir_injective (K := K) (F := F) (k := k))
      hne).1

namespace PlowDimFixedCoreSection8RightAmbientEquation

variable {n : ℕ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The affine equation of a represented hyperplane `j`: a functional with coefficients in `K` whose
kernel is the direction carrier of `j`, and the value it takes at the base point of `j`.
-/
def ofRepresentedHyperplane
    (j : PlowDimRepresentedHyperplaneIndex K F (n + 1)) :
    PlowDimFixedCoreSection8RightAmbientEquation (K := K) (F := F) j := by
  classical
  let H := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j
  let hex := SubfieldAffineFlat.exists_subfieldCoeff_kernel_eq_directionCarrier
    (K := K) (F := F) H
  let coeff : Fin (n + 2) → K := Classical.choose hex
  have hker :
      ∀ u : Fin (n + 2) → F,
        SubfieldAffineFlat.subfieldLinearFunctionalValue (K := K) (F := F) coeff u = 0 ↔
          u ∈ H.directionCarrier :=
    (Classical.choose_spec hex).2
  let LF := SubfieldAffineFlat.subfieldLinearFunctionalLinearMap (K := K) (F := F) coeff
  refine
    { ambientCoeff := coeff
      ambientValue :=
        SubfieldAffineFlat.subfieldLinearFunctionalValue (K := K) (F := F) coeff H.base
      point_mem_right_iff := ?_
      direction_mem_right_iff := ?_ }
  · intro x
    rw [H.mem_carrier_iff_sub_base_mem_directionCarrier x]
    rw [← hker (x - H.base)]
    change LF (x - H.base) = 0 ↔ LF x = LF H.base
    rw [map_sub]
    constructor
    · intro h
      exact sub_eq_zero.1 h
    · intro h
      exact sub_eq_zero.2 h
  · intro u
    exact hker u

variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
variable (R : PlowDimFixedCoreSection8RightAmbientEquation (K := K) (F := F) j)

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the equation of `j`, restricted to the chart of `i`, is the zero functional, then the direction
space of `i` is contained in that of `j`.
-/
theorem directionSubmodule_le_of_leftChartCoeff_eq_zero
    (hzero : R.leftChartCoeff (K := K) (F := F) (i := i) = 0) :
    plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) i ≤
      plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) j := by
  classical
  unfold plowDimRepresentedHyperplaneDirectionSubmodule
  rw [SubfieldAffineFlat.largeDirectionSubmodule]
  rw [Submodule.span_le]
  rintro v ⟨p, rfl⟩
  have hpzero :
      R.leftChartCoeff (K := K) (F := F) (i := i) p = 0 := by
    simp [hzero]
  have hvalue :
      SubfieldAffineFlat.subfieldLinearFunctionalValue (K := K) (F := F)
          R.ambientCoeff
          (embeddedSubfieldVector (K := K) (F := F)
            ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).direction p)) =
        0 := by
    rw [SubfieldAffineFlat.subfieldLinearFunctionalValue_embedded_direction_eq_chartCoeff
      (K := K) (F := F) R.ambientCoeff
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i) p]
    change algebraMap K F (R.leftChartCoeff (K := K) (F := F) (i := i) p) = 0
    rw [hpzero]
    simp
  exact
    SubfieldAffineFlat.directionCarrier_subset_largeDirectionSubmodule
      (K := K) (F := F)
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j)
      ((R.direction_mem_right_iff
        (embeddedSubfieldVector (K := K) (F := F)
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).direction p))).1 hvalue)

omit [DecidableEq F] [Fintype Fˣ] in
/-- If the direction space of `i` is not contained in that of `j`, the equation of `j`
restricts to a nonzero functional on the chart of `i`. -/
theorem leftChartCoeff_ne_zero_of_direction_not_le
    (htrans :
      ¬ plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) i ≤
        plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) j) :
    R.leftChartCoeff (K := K) (F := F) (i := i) ≠ 0 := by
  intro hzero
  exact htrans (R.directionSubmodule_le_of_leftChartCoeff_eq_zero
    (K := K) (F := F) (i := i) hzero)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The right-preimage functional of the pair `(i, j)` given by the equation of `j`, when the
direction space of `i` is not contained in that of `j`. -/
def rightPreimageFunctionalOfNonparallel
    (htrans :
      ¬ plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) i ≤
        plowDimRepresentedHyperplaneDirectionSubmodule (K := K) (F := F) j) :
    PlowDimFixedCoreSection8RightPreimageFunctional (K := K) (F := F) i j :=
  R.rightPreimageFunctionalOfNonzeroChart
    (K := K) (F := F) (i := i)
    (R.leftChartCoeff_ne_zero_of_direction_not_le (K := K) (F := F) (i := i) htrans)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The right-preimage functional of the pair `(i, j)` given by the equation of `j`, when `i` and
`j` have distinct direction classes. -/
def rightPreimageFunctionalOfDistinctDirection
    (hne :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j) :
    PlowDimFixedCoreSection8RightPreimageFunctional (K := K) (F := F) i j :=
  R.rightPreimageFunctionalOfNonparallel
    (K := K) (F := F) (i := i)
    (plowDimRepresentedHyperplaneDirection_not_le_of_ofIndex_ne
      (K := K) (F := F) hne)

end PlowDimFixedCoreSection8RightAmbientEquation

omit [DecidableEq F] [Fintype Fˣ] in
/--
A right-preimage functional for a pair of represented hyperplanes with distinct direction
classes, from the affine equation `ofRepresentedHyperplane j`.
-/
def plowDimFixedCoreSection8RightPreimageFunctionalOfDistinctDirection
    {n : ℕ} {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j) :
    PlowDimFixedCoreSection8RightPreimageFunctional (K := K) (F := F) i j :=
  (PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
    (K := K) (F := F) j).rightPreimageFunctionalOfDistinctDirection
      (K := K) (F := F) (i := i) hne

omit [DecidableEq F] [Fintype Fˣ] in
/--
A left-coordinate cut for a pair of represented hyperplanes with distinct direction classes.
-/
def plowDimFixedCoreSection8LeftCoordinateCutOfDistinctDirection
    {n : ℕ} {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j) :
    PlowDimFixedCoreSection8LeftCoordinateCut (K := K) (F := F) i j :=
  (plowDimFixedCoreSection8RightPreimageFunctionalOfDistinctDirection
    (K := K) (F := F) hne).leftCoordinateCut

omit [DecidableEq F] [Fintype Fˣ] in
/--
An intersection chart for a pair of represented hyperplanes with distinct direction classes.
-/
def plowDimFixedCoreSection8IntersectionChartOfDistinctDirection
    {n : ℕ} {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne :
      RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) i ≠
        RepresentedHyperplaneDirection.ofIndex (K := K) (F := F) (k := n + 1) j) :
    PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j :=
  (plowDimFixedCoreSection8LeftCoordinateCutOfDistinctDirection
    (K := K) (F := F) hne).intersectionChart

end

end
end PCP.MRLowDegree
