import Invariance.Mossel.Borell.SVD.PiInitialSegment
import ForMathlib.Probability.CovarianceBilinDualProd
import Invariance.Mossel.Borell.SVD.PiCovariance
import Invariance.Mossel.Borell.SVD.RectangularPadding

/-!
# Rectangular joint-law padding for the SVD Borell extension

This file supplies the measure-level part of the reduction of the rectangular case of
Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*, to the square
case. Given a rectangular joint law on `(Fin n → ℝ) × (Fin m → ℝ)`, we add two independent
ambient `Fin N` Gaussian fillers and replace the initial `n` and `m` coordinates by the
original rectangular samples. The main results prove that standard rectangular marginals become
standard square marginals after this padding.

`rectangularJointSquarePad_covariance_left_right_euclideanLinearFormDual` also transfers the
cross-covariance block to the square coordinate setting, under the stated Gaussian-law and
dimension hypotheses.
-/

namespace Invariance.Mossel
open ForMathlib

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n m N : ℕ}

/--
Map a rectangular joint sample and two independent ambient Gaussian fillers
into a square pair by initial-coordinate replacement.
-/
def rectangularJointSquarePadMap (n m N : ℕ) :
    (((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ))) →
      (Fin N → ℝ) × (Fin N → ℝ) :=
  fun data =>
    (initialSegmentReplace n N (data.1.1, data.2.1),
      initialSegmentReplace m N (data.1.2, data.2.2))

lemma measurable_rectangularJointSquarePadExtractLeft :
    Measurable
      (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        (data.1.1, data.2.1)) := by
  refine Measurable.prod ?_ ?_
  · exact (show Measurable
      (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        data.1.1) from measurable_fst.comp measurable_fst)
  · exact (show Measurable
      (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        data.2.1) from measurable_fst.comp measurable_snd)

lemma measurable_rectangularJointSquarePadExtractRight :
    Measurable
      (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        (data.1.2, data.2.2)) := by
  refine Measurable.prod ?_ ?_
  · exact (show Measurable
      (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        data.1.2) from measurable_snd.comp measurable_fst)
  · exact (show Measurable
      (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        data.2.2) from measurable_snd.comp measurable_snd)

lemma measurable_rectangularJointSquarePadMap :
    Measurable (rectangularJointSquarePadMap n m N) :=
  Measurable.prod
    (measurable_initialSegmentReplace.comp measurable_rectangularJointSquarePadExtractLeft)
    (measurable_initialSegmentReplace.comp measurable_rectangularJointSquarePadExtractRight)

/-- The product-Gaussian coordinate law is Gaussian. -/
lemma isGaussian_gaussianPi (N : ℕ) : IsGaussian (gaussianPi N) := by
  unfold gaussianPi
  infer_instance

/--
The square-padding map as a linear map.  This is the linear structure needed to
transport Gaussianity through the rectangular joint-law padding construction.
-/
def rectangularJointSquarePadLinearMap (n m N : ℕ) :
    (((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ))) →ₗ[ℝ]
      (Fin N → ℝ) × (Fin N → ℝ) where
  toFun := rectangularJointSquarePadMap n m N
  map_add' x y := by
    ext j <;> by_cases hj : (j : ℕ) < n <;> by_cases hmk : (j : ℕ) < m <;>
      simp [rectangularJointSquarePadMap, initialSegmentReplace, hj, hmk]
  map_smul' c x := by
    ext j <;> by_cases hj : (j : ℕ) < n <;> by_cases hmk : (j : ℕ) < m <;>
      simp [rectangularJointSquarePadMap, initialSegmentReplace, hj, hmk]

/-- The square-padding map as a continuous linear map. -/
def rectangularJointSquarePadCLM (n m N : ℕ) :
    (((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ))) →L[ℝ]
      (Fin N → ℝ) × (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap (rectangularJointSquarePadLinearMap n m N)

@[simp]
lemma rectangularJointSquarePadCLM_apply
    (x : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ))) :
    rectangularJointSquarePadCLM n m N x = rectangularJointSquarePadMap n m N x := rfl

/--
Square padded joint law built from a rectangular joint law and two independent
ambient Gaussian fillers.
-/
def rectangularJointSquarePad
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) :
    Measure ((Fin N → ℝ) × (Fin N → ℝ)) :=
  (joint.prod ((gaussianPi N).prod (gaussianPi N))).map
    (rectangularJointSquarePadMap n m N)

lemma gaussianPi_prod_map_fst (N : ℕ) :
    ((gaussianPi N).prod (gaussianPi N)).map Prod.fst = gaussianPi N := by
  rw [Measure.map_fst_prod]
  simp

lemma gaussianPi_prod_map_snd (N : ℕ) :
    ((gaussianPi N).prod (gaussianPi N)).map Prod.snd = gaussianPi N := by
  rw [Measure.map_snd_prod]
  simp

/-- Keep only the coordinates outside the initial segment. -/
def initialSegmentTail (n N : ℕ) (z : Fin N → ℝ) : Fin N → ℝ :=
  fun j => if (j : ℕ) < n then 0 else z j

/-- Coefficients for the linear functional supported outside the initial segment. -/
def euclideanFinInitialTailCoeff (n N : ℕ) (u : EuclideanFin N) : EuclideanFin N :=
  WithLp.toLp 2 (fun j : Fin N => if (j : ℕ) < n then 0 else u j)

lemma euclideanLinearForm_initialSegmentTail_eq
    (u : EuclideanFin N) (z : Fin N → ℝ) :
    euclideanLinearForm u (initialSegmentTail n N z) =
      euclideanLinearForm (euclideanFinInitialTailCoeff n N u) z := by
  unfold euclideanLinearForm initialSegmentTail euclideanFinInitialTailCoeff
  refine Finset.sum_congr rfl ?_
  intro j _hj
  by_cases hj : (j : ℕ) < n
  · simp [hj]
  · simp [hj]

lemma euclideanLinearForm_initialSegmentTail_eq_filter_not
    (u : EuclideanFin N) (z : Fin N → ℝ) :
    euclideanLinearForm u (initialSegmentTail n N z) =
      ∑ j ∈ ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N => ¬ (j : ℕ) < n)),
        u j * z j := by
  unfold euclideanLinearForm initialSegmentTail
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  by_cases hj : (j : ℕ) < n
  · simp [hj]
  · simp [hj]

/--
The linear form of an initial-coordinate replacement splits into the
rectangular initial block and the independent ambient tail.
-/
lemma euclideanLinearForm_initialSegmentReplace_eq
    (h : n ≤ N) (u : EuclideanFin N) (x : Fin n → ℝ) (z : Fin N → ℝ) :
    euclideanLinearForm u (initialSegmentReplace n N (x, z)) =
      euclideanLinearForm (euclideanFinTruncate h u) x +
        euclideanLinearForm u (initialSegmentTail n N z) := by
  let p : Fin N → Prop := fun j => (j : ℕ) < n
  let e : Fin n ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hfilter : (Finset.univ : Finset (Fin N)).filter p = Finset.univ.map e := by
    ext j
    simp [p, e]
    constructor
    · intro hj
      exact ⟨⟨j, hj⟩, by ext; rfl⟩
    · intro hmem
      rcases hmem with ⟨i, hi⟩
      rw [← hi]
      exact i.2
  have hfirst :
      (∑ j ∈ (Finset.univ : Finset (Fin N)).filter p,
          u j * initialSegmentReplace n N (x, z) j) =
        euclideanLinearForm (euclideanFinTruncate h u) x := by
    rw [hfilter, Finset.sum_map]
    unfold euclideanLinearForm
    simp [e, initialSegmentReplace]
  have htail :
      (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N => ¬ p j),
          u j * initialSegmentReplace n N (x, z) j) =
        euclideanLinearForm u (initialSegmentTail n N z) := by
    rw [euclideanLinearForm_initialSegmentTail_eq_filter_not (n := n) (N := N)]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjnot : ¬ (j : ℕ) < n := by
      simpa [p] using hj
    simp [initialSegmentReplace, hjnot]
  calc
    euclideanLinearForm u (initialSegmentReplace n N (x, z))
        = ∑ j : Fin N, u j * initialSegmentReplace n N (x, z) j := rfl
    _ = (∑ j ∈ (Finset.univ : Finset (Fin N)).filter p,
          u j * initialSegmentReplace n N (x, z) j) +
        (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N => ¬ p j),
          u j * initialSegmentReplace n N (x, z) j) := by
          rw [Finset.sum_filter_add_sum_filter_not]
    _ = euclideanLinearForm (euclideanFinTruncate h u) x +
        euclideanLinearForm u (initialSegmentTail n N z) := by
          rw [hfirst, htail]

section ProductCovariance

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {X Y : Ω → ℝ} {X' Y' : Ω' → ℝ}

omit [IsFiniteMeasure μ] in
lemma covariance_fst_fst_prod_of_memLp
    [IsProbabilityMeasure ν] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[fun p : Ω × Ω' => X p.1, fun p : Ω × Ω' => Y p.1; μ.prod ν] =
      cov[X, Y; μ] := by
  have hfstmap : (μ.prod ν).map (Prod.fst : Ω × Ω' → Ω) = μ := by
    rw [Measure.map_fst_prod]
    simp
  have hXmap : AEStronglyMeasurable X ((μ.prod ν).map (Prod.fst : Ω × Ω' → Ω)) := by
    rw [hfstmap]
    exact hX.aestronglyMeasurable
  have hYmap : AEStronglyMeasurable Y ((μ.prod ν).map (Prod.fst : Ω × Ω' → Ω)) := by
    rw [hfstmap]
    exact hY.aestronglyMeasurable
  have hmap := ProbabilityTheory.covariance_map_fun
    (μ := μ.prod ν) (Z := (Prod.fst : Ω × Ω' → Ω))
    (X := X) (Y := Y) hXmap hYmap (by fun_prop)
  rw [hfstmap] at hmap
  exact hmap.symm

omit [IsFiniteMeasure μ] in
lemma covariance_snd_snd_prod_of_memLp
    [IsProbabilityMeasure μ] (hX' : MemLp X' 2 ν) (hY' : MemLp Y' 2 ν) :
    cov[fun p : Ω × Ω' => X' p.2, fun p : Ω × Ω' => Y' p.2; μ.prod ν] =
      cov[X', Y'; ν] := by
  have hsndmap : (μ.prod ν).map (Prod.snd : Ω × Ω' → Ω') = ν := by
    rw [Measure.map_snd_prod]
    simp
  have hXmap : AEStronglyMeasurable X' ((μ.prod ν).map (Prod.snd : Ω × Ω' → Ω')) := by
    rw [hsndmap]
    exact hX'.aestronglyMeasurable
  have hYmap : AEStronglyMeasurable Y' ((μ.prod ν).map (Prod.snd : Ω × Ω' → Ω')) := by
    rw [hsndmap]
    exact hY'.aestronglyMeasurable
  have hmap := ProbabilityTheory.covariance_map_fun
    (μ := μ.prod ν) (Z := (Prod.snd : Ω × Ω' → Ω'))
    (X := X') (Y := Y') hXmap hYmap (by fun_prop)
  rw [hsndmap] at hmap
  exact hmap.symm

end ProductCovariance

lemma rectangularJointSquarePad_extract_left
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [SFinite joint] :
    (joint.prod ((gaussianPi N).prod (gaussianPi N))).map
        (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          (data.1.1, data.2.1)) =
      (joint.map Prod.fst).prod (gaussianPi N) := by
  have hmap := Measure.map_prod_map joint ((gaussianPi N).prod (gaussianPi N))
    (show Measurable (Prod.fst : ((Fin n → ℝ) × (Fin m → ℝ)) → (Fin n → ℝ)) from
      measurable_fst)
    (show Measurable (Prod.fst : ((Fin N → ℝ) × (Fin N → ℝ)) → (Fin N → ℝ)) from
      measurable_fst)
  rw [gaussianPi_prod_map_fst] at hmap
  exact hmap.symm

lemma rectangularJointSquarePad_extract_right
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [SFinite joint] :
    (joint.prod ((gaussianPi N).prod (gaussianPi N))).map
        (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          (data.1.2, data.2.2)) =
      (joint.map Prod.snd).prod (gaussianPi N) := by
  have hmap := Measure.map_prod_map joint ((gaussianPi N).prod (gaussianPi N))
    (show Measurable (Prod.snd : ((Fin n → ℝ) × (Fin m → ℝ)) → (Fin m → ℝ)) from
      measurable_snd)
    (show Measurable (Prod.snd : ((Fin N → ℝ) × (Fin N → ℝ)) → (Fin N → ℝ)) from
      measurable_snd)
  rw [gaussianPi_prod_map_snd] at hmap
  exact hmap.symm

/--
If the left rectangular marginal is standard Gaussian, then the left marginal
of the square-padded joint law is standard Gaussian.
-/
theorem rectangularJointSquarePad_map_fst
    (h : n ≤ N) {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))} [SFinite joint]
    (hfst : joint.map Prod.fst = gaussianPi n) :
    (rectangularJointSquarePad (n := n) (m := m) (N := N) joint).map Prod.fst =
      gaussianPi N := by
  unfold rectangularJointSquarePad
  rw [Measure.map_map measurable_fst measurable_rectangularJointSquarePadMap]
  change (joint.prod ((gaussianPi N).prod (gaussianPi N))).map
      (initialSegmentReplace n N ∘
        (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          (data.1.1, data.2.1))) = gaussianPi N
  rw [← Measure.map_map measurable_initialSegmentReplace
    measurable_rectangularJointSquarePadExtractLeft]
  rw [rectangularJointSquarePad_extract_left]
  rw [hfst]
  exact gaussianPi_prod_map_initialSegmentReplace h

/--
If the right rectangular marginal is standard Gaussian, then the right marginal
of the square-padded joint law is standard Gaussian.
-/
theorem rectangularJointSquarePad_map_snd
    (h : m ≤ N) {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))} [SFinite joint]
    (hsnd : joint.map Prod.snd = gaussianPi m) :
    (rectangularJointSquarePad (n := n) (m := m) (N := N) joint).map Prod.snd =
      gaussianPi N := by
  unfold rectangularJointSquarePad
  rw [Measure.map_map measurable_snd measurable_rectangularJointSquarePadMap]
  change (joint.prod ((gaussianPi N).prod (gaussianPi N))).map
      (initialSegmentReplace m N ∘
        (fun data : ((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          (data.1.2, data.2.2))) = gaussianPi N
  rw [← Measure.map_map measurable_initialSegmentReplace
    measurable_rectangularJointSquarePadExtractRight]
  rw [rectangularJointSquarePad_extract_right]
  rw [hsnd]
  exact gaussianPi_prod_map_initialSegmentReplace h

/-- Gaussianity is preserved by the rectangular square-padding construction. -/
theorem isGaussian_rectangularJointSquarePad
    (joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))) [IsGaussian joint] :
    IsGaussian (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) := by
  unfold rectangularJointSquarePad
  change IsGaussian ((joint.prod ((gaussianPi N).prod (gaussianPi N))).map
    (rectangularJointSquarePadCLM n m N))
  have := isGaussian_gaussianPi N
  have : IsGaussian ((gaussianPi N).prod (gaussianPi N)) := by
    infer_instance
  have : IsGaussian (joint.prod ((gaussianPi N).prod (gaussianPi N))) := by
    infer_instance
  infer_instance

/--
The left-right cross-covariance block of the square-padded joint law is the square-padded
rectangular operator block. This is the covariance-transfer step in the reduction of the
rectangular case of Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of
functions*, to the square case.
-/
theorem rectangularJointSquarePad_covariance_left_right_euclideanLinearFormDual
    (hn : n ≤ N) (hm : m ≤ N)
    {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))} [IsGaussian joint]
    (C : EuclideanFin m →ₗ[ℝ] EuclideanFin n)
    (hLR : ∀ u : EuclideanFin n, ∀ v : EuclideanFin m,
      ProbabilityTheory.covarianceBilinDual joint
          (leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (u v : EuclideanFin N) :
    ProbabilityTheory.covarianceBilinDual
        (rectangularJointSquarePad (n := n) (m := m) (N := N) joint)
        (leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual u))
        (rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual v)) =
      inner ℝ u (rectangularOperatorSquarePad hm C v) := by
  let Rect := (Fin n → ℝ) × (Fin m → ℝ)
  let Fill := (Fin N → ℝ) × (Fin N → ℝ)
  let filler : Measure Fill := (gaussianPi N).prod (gaussianPi N)
  let base : Measure (Rect × Fill) := joint.prod filler
  let X₀ : Rect → ℝ := fun xy => euclideanLinearForm (euclideanFinTruncate hn u) xy.1
  let Y₀ : Rect → ℝ := fun xy => euclideanLinearForm (euclideanFinTruncate hm v) xy.2
  let Xtail : Fill → ℝ := fun zz => euclideanLinearForm u (initialSegmentTail n N zz.1)
  let Ytail : Fill → ℝ := fun zz => euclideanLinearForm v (initialSegmentTail m N zz.2)
  let Xbase : Rect × Fill → ℝ := fun data => X₀ data.1
  let Ybase : Rect × Fill → ℝ := fun data => Y₀ data.1
  let Xfill : Rect × Fill → ℝ := fun data => Xtail data.2
  let Yfill : Rect × Fill → ℝ := fun data => Ytail data.2
  have : IsGaussian (gaussianPi N) := isGaussian_gaussianPi N
  have : IsGaussian filler := by
    change IsGaussian ((gaussianPi N).prod (gaussianPi N))
    infer_instance
  have : IsGaussian base := by
    change IsGaussian (joint.prod filler)
    infer_instance
  have : IsGaussian (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) :=
    isGaussian_rectangularJointSquarePad joint
  have hjointMem : MemLp (fun x : Rect => x) 2 joint := by
    change MemLp (fun x : (Fin n → ℝ) × (Fin m → ℝ) => x) 2 joint
    exact ProbabilityTheory.IsGaussian.memLp_id joint 2 (by simp)
  have hpadMem :
      MemLp (fun x : (Fin N → ℝ) × (Fin N → ℝ) => x) 2
        (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) := by
    exact ProbabilityTheory.IsGaussian.memLp_id
      (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) 2 (by simp)
  have hX₀ : MemLp X₀ 2 joint := by
    let L : StrongDual ℝ Rect :=
      leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual (euclideanFinTruncate hn u))
    change MemLp (fun xy : Rect => L xy) 2 joint
    exact hjointMem.continuousLinearMap_comp L
  have hY₀ : MemLp Y₀ 2 joint := by
    let L : StrongDual ℝ Rect :=
      rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual (euclideanFinTruncate hm v))
    change MemLp (fun xy : Rect => L xy) 2 joint
    exact hjointMem.continuousLinearMap_comp L
  have hgaussMem : MemLp (fun z : Fin N → ℝ => z) 2 (gaussianPi N) := by
    exact ProbabilityTheory.IsGaussian.memLp_id (gaussianPi N) 2 (by simp)
  have hXtailGaussian : MemLp
      (fun z : Fin N → ℝ => euclideanLinearForm u (initialSegmentTail n N z)) 2
      (gaussianPi N) := by
    let L : StrongDual ℝ (Fin N → ℝ) :=
      euclideanLinearFormDual (euclideanFinInitialTailCoeff n N u)
    have h : MemLp (fun z : Fin N → ℝ => L z) 2 (gaussianPi N) :=
      hgaussMem.continuousLinearMap_comp L
    simpa [L, euclideanLinearForm_initialSegmentTail_eq]
      using h
  have hYtailGaussian : MemLp
      (fun z : Fin N → ℝ => euclideanLinearForm v (initialSegmentTail m N z)) 2
      (gaussianPi N) := by
    let L : StrongDual ℝ (Fin N → ℝ) :=
      euclideanLinearFormDual (euclideanFinInitialTailCoeff m N v)
    have h : MemLp (fun z : Fin N → ℝ => L z) 2 (gaussianPi N) :=
      hgaussMem.continuousLinearMap_comp L
    simpa [L, euclideanLinearForm_initialSegmentTail_eq]
      using h
  have hXtail : MemLp Xtail 2 filler := by
    change MemLp
      (fun zz : Fill => (fun z : Fin N → ℝ =>
        euclideanLinearForm u (initialSegmentTail n N z)) zz.1) 2
      ((gaussianPi N).prod (gaussianPi N))
    exact hXtailGaussian.comp_fst (gaussianPi N)
  have hYtail : MemLp Ytail 2 filler := by
    change MemLp
      (fun zz : Fill => (fun z : Fin N → ℝ =>
        euclideanLinearForm v (initialSegmentTail m N z)) zz.2) 2
      ((gaussianPi N).prod (gaussianPi N))
    exact hYtailGaussian.comp_snd (gaussianPi N)
  have hXbase : MemLp Xbase 2 base := by
    change MemLp (fun data : Rect × Fill => X₀ data.1) 2 (joint.prod filler)
    exact hX₀.comp_fst filler
  have hYbase : MemLp Ybase 2 base := by
    change MemLp (fun data : Rect × Fill => Y₀ data.1) 2 (joint.prod filler)
    exact hY₀.comp_fst filler
  have hXfill : MemLp Xfill 2 base := by
    change MemLp (fun data : Rect × Fill => Xtail data.2) 2 (joint.prod filler)
    exact hXtail.comp_snd joint
  have hYfill : MemLp Yfill 2 base := by
    change MemLp (fun data : Rect × Fill => Ytail data.2) 2 (joint.prod filler)
    exact hYtail.comp_snd joint
  rw [ProbabilityTheory.covarianceBilinDual_eq_covariance hpadMem]
  unfold rectangularJointSquarePad
  rw [ProbabilityTheory.covariance_map_fun
    (μ := base)
    (Z := rectangularJointSquarePadMap n m N)
    (X := leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual u))
    (Y := rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual v))
    (by fun_prop) (by fun_prop) measurable_rectangularJointSquarePadMap.aemeasurable]
  change
    cov[
      fun data : Rect × Fill =>
        euclideanLinearForm u (initialSegmentReplace n N (data.1.1, data.2.1)),
      fun data : Rect × Fill =>
        euclideanLinearForm v (initialSegmentReplace m N (data.1.2, data.2.2));
      base] =
      inner ℝ u (rectangularOperatorSquarePad hm C v)
  have hleft :
      (fun data : Rect × Fill =>
        euclideanLinearForm u (initialSegmentReplace n N (data.1.1, data.2.1))) =
        Xbase + Xfill := by
    ext data
    simp [Xbase, Xfill, X₀, Xtail, euclideanLinearForm_initialSegmentReplace_eq hn]
  have hright :
      (fun data : Rect × Fill =>
        euclideanLinearForm v (initialSegmentReplace m N (data.1.2, data.2.2))) =
        Ybase + Yfill := by
    ext data
    simp [Ybase, Yfill, Y₀, Ytail, euclideanLinearForm_initialSegmentReplace_eq hm]
  rw [hleft, hright]
  have hmain :
      cov[Xbase, Ybase; base] =
        inner ℝ (euclideanFinTruncate hn u) (C (euclideanFinTruncate hm v)) := by
    have hprod := covariance_fst_fst_prod_of_memLp
      (μ := joint) (ν := filler) (X := X₀) (Y := Y₀) hX₀ hY₀
    have hrect :
        cov[X₀, Y₀; joint] =
          inner ℝ (euclideanFinTruncate hn u) (C (euclideanFinTruncate hm v)) := by
      have hdual := hLR (euclideanFinTruncate hn u) (euclideanFinTruncate hm v)
      rw [ProbabilityTheory.covarianceBilinDual_eq_covariance hjointMem] at hdual
      change
        cov[
          fun xy : (Fin n → ℝ) × (Fin m → ℝ) =>
            euclideanLinearForm (euclideanFinTruncate hn u) xy.1,
          fun xy : (Fin n → ℝ) × (Fin m → ℝ) =>
            euclideanLinearForm (euclideanFinTruncate hm v) xy.2;
          joint] =
        inner ℝ (euclideanFinTruncate hn u) (C (euclideanFinTruncate hm v)) at hdual
      simpa [X₀, Y₀] using hdual
    change cov[fun data : Rect × Fill => X₀ data.1,
      fun data : Rect × Fill => Y₀ data.1; joint.prod filler] =
        inner ℝ (euclideanFinTruncate hn u) (C (euclideanFinTruncate hm v))
    rw [hprod]
    exact hrect
  have hcross₁ : cov[Xbase, Yfill; base] = 0 := by
    have hprod := ProbabilityTheory.covariance_fst_snd_prod
      (μ := joint) (ν := filler) (X := X₀) (Y := Ytail) hX₀ hYtail
    change cov[fun data : Rect × Fill => X₀ data.1,
      fun data : Rect × Fill => Ytail data.2; joint.prod filler] = 0
    exact hprod
  have hcross₂ : cov[Xfill, Ybase; base] = 0 := by
    have hprod := ProbabilityTheory.covariance_fst_snd_prod
      (μ := joint) (ν := filler) (X := Y₀) (Y := Xtail) hY₀ hXtail
    change cov[fun data : Rect × Fill => Xtail data.2,
      fun data : Rect × Fill => Y₀ data.1; joint.prod filler] = 0
    rw [ProbabilityTheory.covariance_comm]
    exact hprod
  have htailtail : cov[Xfill, Yfill; base] = 0 := by
    have hprod := covariance_snd_snd_prod_of_memLp
      (μ := joint) (ν := filler) (X' := Xtail) (Y' := Ytail) hXtail hYtail
    have htailzero : cov[Xtail, Ytail; filler] = 0 := by
      have hcross := ProbabilityTheory.covariance_fst_snd_prod
        (μ := gaussianPi N) (ν := gaussianPi N)
        (X := fun z : Fin N → ℝ => euclideanLinearForm u (initialSegmentTail n N z))
        (Y := fun z : Fin N → ℝ => euclideanLinearForm v (initialSegmentTail m N z))
        hXtailGaussian hYtailGaussian
      change cov[fun zz : Fill =>
          (fun z : Fin N → ℝ => euclideanLinearForm u (initialSegmentTail n N z)) zz.1,
        fun zz : Fill =>
          (fun z : Fin N → ℝ => euclideanLinearForm v (initialSegmentTail m N z)) zz.2;
        (gaussianPi N).prod (gaussianPi N)] = 0
      exact hcross
    change cov[fun data : Rect × Fill => Xtail data.2,
      fun data : Rect × Fill => Ytail data.2; joint.prod filler] = 0
    rw [hprod]
    exact htailzero
  rw [ProbabilityTheory.covariance_add_left hXbase hXfill (hYbase.add hYfill)]
  rw [ProbabilityTheory.covariance_add_right hXbase hYbase hYfill]
  rw [ProbabilityTheory.covariance_add_right hXfill hYbase hYfill]
  rw [hmain, hcross₁, hcross₂, htailtail]
  rw [rectangularOperatorSquarePad_inner_eq hn hm]
  ring

/-- The symmetric right-left covariance block of the square-padded rectangular joint law. -/
theorem rectangularJointSquarePad_covariance_right_left_euclideanLinearFormDual
    (hn : n ≤ N) (hm : m ≤ N)
    {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))} [IsGaussian joint]
    (C : EuclideanFin m →ₗ[ℝ] EuclideanFin n)
    (hLR : ∀ u : EuclideanFin n, ∀ v : EuclideanFin m,
      ProbabilityTheory.covarianceBilinDual joint
          (leftProductDual (F := Fin m → ℝ) (euclideanLinearFormDual u))
          (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
        inner ℝ u (C v))
    (u v : EuclideanFin N) :
    ProbabilityTheory.covarianceBilinDual
        (rectangularJointSquarePad (n := n) (m := m) (N := N) joint)
        (rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual u))
        (leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual v)) =
      inner ℝ v (rectangularOperatorSquarePad hm C u) := by
  rw [ProbabilityTheory.covarianceBilinDual_comm]
  exact rectangularJointSquarePad_covariance_left_right_euclideanLinearFormDual
    hn hm C hLR v u

/-- The left marginal covariance block of the square-padded rectangular joint law. -/
theorem rectangularJointSquarePad_covariance_left_left_euclideanLinearFormDual
    (hn : n ≤ N) {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))}
    [IsGaussian joint] (hfst : joint.map Prod.fst = gaussianPi n)
    (u v : EuclideanFin N) :
    ProbabilityTheory.covarianceBilinDual
        (rectangularJointSquarePad (n := n) (m := m) (N := N) joint)
        (leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual u))
        (leftProductDual (F := Fin N → ℝ) (euclideanLinearFormDual v)) =
      inner ℝ u v := by
  have : IsGaussian (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) :=
    isGaussian_rectangularJointSquarePad joint
  have hmem :
      MemLp (fun x : (Fin N → ℝ) × (Fin N → ℝ) => x) 2
        (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) := by
    exact ProbabilityTheory.IsGaussian.memLp_id
      (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) 2 (by simp)
  rw [covarianceBilinDual_leftProductDual_eq_map_fst
    (E := Fin N → ℝ) (F := Fin N → ℝ)
    (μ := rectangularJointSquarePad (n := n) (m := m) (N := N) joint) hmem]
  rw [rectangularJointSquarePad_map_fst hn hfst]
  exact covarianceBilinDual_gaussianPi_euclideanLinearFormDual u v

/-- The right marginal covariance block of the square-padded rectangular joint law. -/
theorem rectangularJointSquarePad_covariance_right_right_euclideanLinearFormDual
    (hm : m ≤ N) {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))}
    [IsGaussian joint] (hsnd : joint.map Prod.snd = gaussianPi m)
    (u v : EuclideanFin N) :
    ProbabilityTheory.covarianceBilinDual
        (rectangularJointSquarePad (n := n) (m := m) (N := N) joint)
        (rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual u))
        (rightProductDual (E := Fin N → ℝ) (euclideanLinearFormDual v)) =
      inner ℝ u v := by
  have : IsGaussian (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) :=
    isGaussian_rectangularJointSquarePad joint
  have hmem :
      MemLp (fun x : (Fin N → ℝ) × (Fin N → ℝ) => x) 2
        (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) := by
    exact ProbabilityTheory.IsGaussian.memLp_id
      (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) 2 (by simp)
  rw [covarianceBilinDual_rightProductDual_eq_map_snd
    (E := Fin N → ℝ) (F := Fin N → ℝ)
    (μ := rectangularJointSquarePad (n := n) (m := m) (N := N) joint) hmem]
  rw [rectangularJointSquarePad_map_snd hm hsnd]
  exact covarianceBilinDual_gaussianPi_euclideanLinearFormDual u v

/-- Every left coordinate linear form in the square-padded joint has mean zero. -/
theorem integral_rectangularJointSquarePad_left_euclideanLinearFormDual
    (hn : n ≤ N) {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))}
    [IsGaussian joint] (hfst : joint.map Prod.fst = gaussianPi n)
    (u : EuclideanFin N) :
    ∫ xy : (Fin N → ℝ) × (Fin N → ℝ),
        euclideanLinearFormDual u xy.1
      ∂rectangularJointSquarePad (n := n) (m := m) (N := N) joint = 0 := by
  have hmap :
      ∫ x : Fin N → ℝ, euclideanLinearFormDual u x
          ∂(rectangularJointSquarePad (n := n) (m := m) (N := N) joint).map Prod.fst =
        ∫ xy : (Fin N → ℝ) × (Fin N → ℝ),
          euclideanLinearFormDual u xy.1
          ∂rectangularJointSquarePad (n := n) (m := m) (N := N) joint :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hmap]
  rw [rectangularJointSquarePad_map_fst hn hfst]
  exact integral_gaussianPi_euclideanLinearFormDual u

/-- Every right coordinate linear form in the square-padded joint has mean zero. -/
theorem integral_rectangularJointSquarePad_right_euclideanLinearFormDual
    (hm : m ≤ N) {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))}
    [IsGaussian joint] (hsnd : joint.map Prod.snd = gaussianPi m)
    (u : EuclideanFin N) :
    ∫ xy : (Fin N → ℝ) × (Fin N → ℝ),
        euclideanLinearFormDual u xy.2
      ∂rectangularJointSquarePad (n := n) (m := m) (N := N) joint = 0 := by
  have hmap :
      ∫ x : Fin N → ℝ, euclideanLinearFormDual u x
          ∂(rectangularJointSquarePad (n := n) (m := m) (N := N) joint).map Prod.snd =
        ∫ xy : (Fin N → ℝ) × (Fin N → ℝ),
          euclideanLinearFormDual u xy.2
          ∂rectangularJointSquarePad (n := n) (m := m) (N := N) joint :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hmap]
  rw [rectangularJointSquarePad_map_snd hm hsnd]
  exact integral_gaussianPi_euclideanLinearFormDual u

/-- The square-padded rectangular joint law is centered when its rectangular marginals are
standard. -/
theorem rectangularJointSquarePad_mean_zero
    (hn : n ≤ N) (hm : m ≤ N)
    {joint : Measure ((Fin n → ℝ) × (Fin m → ℝ))} [IsGaussian joint]
    (hfst : joint.map Prod.fst = gaussianPi n)
    (hsnd : joint.map Prod.snd = gaussianPi m) :
    (rectangularJointSquarePad (n := n) (m := m) (N := N) joint)[id] = 0 := by
  have : IsGaussian (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) :=
    isGaussian_rectangularJointSquarePad joint
  have hint : Integrable
      (fun x : (Fin N → ℝ) × (Fin N → ℝ) => x)
      (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) :=
    (ProbabilityTheory.IsGaussian.memLp_id
      (rectangularJointSquarePad (n := n) (m := m) (N := N) joint) 2
      (by simp)).integrable (by simp)
  ext i
  · change ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)))
      (∫ x : (Fin N → ℝ) × (Fin N → ℝ), x
        ∂rectangularJointSquarePad (n := n) (m := m) (N := N) joint) = 0
    have hcomm :=
      (((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).integral_comp_id_comm hint)
    rw [← hcomm]
    simpa [euclideanLinearFormDual, euclideanLinearFormLinearMap, euclideanLinearForm] using
      integral_rectangularJointSquarePad_left_euclideanLinearFormDual
        (n := n) (m := m) (N := N) hn hfst (EuclideanSpace.single i (1 : ℝ))
  · change ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))
      (∫ x : (Fin N → ℝ) × (Fin N → ℝ), x
        ∂rectangularJointSquarePad (n := n) (m := m) (N := N) joint) = 0
    have hcomm :=
      (((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).integral_comp_id_comm hint)
    rw [← hcomm]
    simpa [euclideanLinearFormDual, euclideanLinearFormLinearMap, euclideanLinearForm] using
      integral_rectangularJointSquarePad_right_euclideanLinearFormDual
        (n := n) (m := m) (N := N) hm hsnd (EuclideanSpace.single i (1 : ℝ))

end

end Invariance.Mossel
