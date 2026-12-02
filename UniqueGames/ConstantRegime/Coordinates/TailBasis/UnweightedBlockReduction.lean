import Mathlib.Probability.Distributions.Uniform
import ForMathlib.MeasureTheory.NormSqLpThreeHalves
import UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedTensorizedReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.UnweightedBlockReduction

Reduce the current cubic blocker
`MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportBlockNoisyAt`
to a single-head-support block cube theorem.

The grouped `ℓ²` block mass is a finite sum of squared norms of the single-support block sums.
Therefore the generic `L^(3/2)` aggregation theorem from
`LongCodeMOOPaperCoordinateActiveMomentLp.lean` applies directly once one has an `L^3`
bound for each individual head-support block.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

lemma integral_uniformOfFintype_eq_avg_headSupportBlock
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ) :
    ∫ x, f x ∂(Measure.uniformOfFinset (Finset.univ : Finset α)) = Probability.avg f := by
  let μ : Measure α := Measure.uniformOfFinset (Finset.univ : Finset α)
  have : IsFiniteMeasure μ := by
    infer_instance
  have hf : Integrable f μ := by
    exact MeasureTheory.Integrable.of_finite (μ := μ) (f := f)
  rw [show Measure.uniformOfFinset (Finset.univ : Finset α) = μ by rfl]
  rw [MeasureTheory.integral_fintype (μ := μ) hf]
  unfold Probability.avg
  rw [Finset.sum_div]
  congr 1
  funext x
  simp only [smul_eq_mul, MeasureTheory.Measure.real]
  simp [μ, div_eq_mul_inv, mul_comm]

lemma longCodePaperCoordinateTailBasisDiscreteProd_normSq_eq_one
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β x : LongCodePoint q R) :
    Complex.normSq
        (longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x)
      = 1 := by
  let γ : LongCodePoint q R :=
    longCodePaperCoordinateTailBasisDiscretePoint (q := q) (R := R) r β
  rw [longCodePaperCoordinateTailBasisDiscreteProd_eq_longCodeChar]
  have hmul :=
    longCodeChar_mul_conj_eq_subChar (q := q) γ γ x
  have hsub : γ - γ = 0 := by
    ext j
    simp [γ]
  have hchar0' : longCodeChar (q := q) (γ - γ) x = 1 := by
    rw [hsub]
    simp [longCodeChar]
  rw [hchar0'] at hmul
  have hre := congrArg Complex.re hmul
  simpa [Complex.normSq, pow_two, mul_comm, mul_left_comm, mul_assoc] using hre

lemma longCodePaperCoordinateTailBasisDiscreteProd_norm_eq_one
    {q R : ℕ} [NeZero q]
    (r : ℕ)
    (β x : LongCodePoint q R) :
    ‖longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x‖ = 1 := by
  have hsq :
      ‖longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x‖ ^ (2 : ℕ)
        = 1 := by
    simpa [Complex.normSq_eq_norm_sq] using
      longCodePaperCoordinateTailBasisDiscreteProd_normSq_eq_one
        (q := q) (R := R) r β x
  have hnonneg :
      0 ≤ ‖longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) r β x‖ := by
    exact norm_nonneg _
  nlinarith

theorem longCodePaperCoordinateTailBasisHeadSupportBlockSumC_eq_zero_of_not_mem_image
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    {S : Finset (longCodePaperGaussianIndex q R)}
    (hS :
      S ∉ s.image
        (fun β =>
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β))
    (x : LongCodePoint q (R + 1)) :
    longCodePaperCoordinateTailBasisHeadSupportBlockSumC
        (q := q) (R := R) s k c S x
      = 0 := by
  unfold longCodePaperCoordinateTailBasisHeadSupportBlockSumC
  have hfilter :
      s.filter
          (fun β =>
            longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S)
        = ∅ := by
    ext β
    constructor
    · intro hβ
      exfalso
      apply hS
      exact Finset.mem_image.mpr ⟨β, (Finset.mem_filter.mp hβ).1, (Finset.mem_filter.mp hβ).2⟩
    · intro hβ
      simp at hβ
  rw [hfilter]
  simp

theorem longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport_eq_sum_all_normSq
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1)) :
    longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
        (q := q) (R := R) s k c x
      =
    ∑ S : Finset (longCodePaperGaussianIndex q R),
      Complex.normSq
        (longCodePaperCoordinateTailBasisHeadSupportBlockSumC
          (q := q) (R := R) s k c S x) := by
  let blocks : Finset (Finset (longCodePaperGaussianIndex q R)) :=
    s.image
      (fun β =>
        longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β)
  unfold longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
  refine Finset.sum_subset ?_ ?_
  · intro S hS
    simp
  · intro S hSuniv hSnot
    rw [longCodePaperCoordinateTailBasisHeadSupportBlockSumC_eq_zero_of_not_mem_image
      (q := q) (R := R) s k c (by simpa [blocks] using hSnot) x]
    simp

theorem sum_headSupportBlockDiagonal_eq_tailMass
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (k : Fin (R + 1))
    (a : LongCodePoint q R → ℂ) :
    (∑ S : Finset (longCodePaperGaussianIndex q R),
        ∑ β : LongCodePoint q R,
          if β ∈ s ∧
              longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S then
            Complex.normSq (a β)
          else
            0)
      =
    ∑ β : LongCodePoint q R,
      if β ∈ s then Complex.normSq (a β) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  by_cases hβs : β ∈ s
  · let S0 : Finset (longCodePaperGaussianIndex q R) :=
      longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β
    have hsingle :
        (∑ S : Finset (longCodePaperGaussianIndex q R),
            if β ∈ s ∧
                longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S then
              Complex.normSq (a β)
            else
              0)
          =
        Complex.normSq (a β) := by
      rw [Finset.sum_eq_single S0]
      · simp [S0, hβs]
      · intro S hS hne
        have hne' :
            longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β ≠ S := by
          simpa [S0] using hne.symm
        simp [hβs, hne']
      · simp
    rw [ite_eq_left hβs]
    exact hsingle
  · simp [hβs]

/-- Exact single-head-support cube surface below the raw grouped `ℓ²` block mass theorem. -/
def MooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ d : ℕ,
    ∀ k : Fin (R + 1),
      let s := longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d
      let tailDeg : LongCodePoint q R → ℕ := fun β =>
        longCodeDegree
          (q := q)
          (longCodePaperCoordinateTailBasisDiscretePoint
            (q := q) (R := R) k.1 β)
      ∀ S : Finset (longCodePaperGaussianIndex q R),
      ∀ a : LongCodePoint q R → ℂ,
        Probability.avg
          (fun x : LongCodePoint q (R + 1) =>
            ‖longCodePaperCoordinateTailBasisHeadSupportBlockSumC
                (q := q) (R := R) s k
                (fun β => (((η ^ tailDeg β : ℝ) : ℂ) * a β))
                S
                x‖ ^ (3 : ℝ))
          ≤
        (∑ β : LongCodePoint q R,
          if β ∈ s ∧
              longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S then
            Complex.normSq (a β)
          else
            0) ^ (3 / 2 : ℝ)

theorem
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportBlockNoisyAt_of_headSupportSingleBlockCubeNoisyAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hSingle :
      MooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt q η) :
    MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportBlockNoisyAt q η := by
  intro R d k
  dsimp
  intro coeff
  let s : Finset (LongCodePoint q R) :=
    longCodePaperCoordinateTailDegreeSupport (q := q) (R := R) d
  let tailDeg : LongCodePoint q R → ℕ := fun β =>
    longCodeDegree
      (q := q)
      (longCodePaperCoordinateTailBasisDiscretePoint
        (q := q) (R := R) k.1 β)
  let μx : Measure (LongCodePoint q (R + 1)) :=
    Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
  have : IsProbabilityMeasure μx := by
    dsimp [μx]
    infer_instance
  let noisy : LongCodePoint q R → ℂ := fun β =>
    (((η ^ tailDeg β : ℝ) : ℂ) * coeff β)
  let cBlock :
      Finset (longCodePaperGaussianIndex q R) →
        LongCodePoint q (R + 1) → ℂ := fun S x =>
      longCodePaperCoordinateTailBasisHeadSupportBlockSumC
        (q := q) (R := R) s k noisy S x
  let m2 : Finset (longCodePaperGaussianIndex q R) → ℝ := fun S =>
    ∑ β : LongCodePoint q R,
      if β ∈ s ∧
          longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S then
        Complex.normSq (coeff β)
      else
        0
  have hm2_nonneg : ∀ S, 0 ≤ m2 S := by
    intro S
    unfold m2
    exact Finset.sum_nonneg fun β _ => by
      split_ifs <;> simp [Complex.normSq_nonneg]
  have hc_mem : ∀ S, MemLp (cBlock S) 3 μx := by
    intro S
    let C : ℝ :=
      Finset.sum
        (s.filter
          (fun β =>
            longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S))
        (fun β => ‖noisy β‖)
    have hbound :
        ∀ x : LongCodePoint q (R + 1), ‖cBlock S x‖ ≤ C := by
      intro x
      unfold cBlock C
      calc
        ‖longCodePaperCoordinateTailBasisHeadSupportBlockSumC
            (q := q) (R := R) s k noisy S x‖
          =
        ‖Finset.sum
            (s.filter
              (fun β =>
                longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S))
            (fun β =>
              noisy β *
                longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
                  (longCodePointTail (q := q) k x))‖ := by
              rfl
        _ ≤
        Finset.sum
          (s.filter
            (fun β =>
              longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S))
          (fun β =>
            ‖noisy β *
              longCodePaperCoordinateTailBasisDiscreteProd (q := q) (R := R) k.1 β
                (longCodePointTail (q := q) k x)‖) := by
              exact norm_sum_le _ _
        _ =
        Finset.sum
          (s.filter
            (fun β =>
              longCodePaperCoordinateHeadGaussianSupport (q := q) (R := R) k.1 β = S))
          (fun β => ‖noisy β‖) := by
              refine Finset.sum_congr rfl ?_
              intro β hβ
              rw [norm_mul,
                longCodePaperCoordinateTailBasisDiscreteProd_norm_eq_one
                  (q := q) (R := R) k.1 β (longCodePointTail (q := q) k x),
                mul_one]
    have hmemS :
        MemLp (cBlock S) 3 μx :=
      MeasureTheory.MemLp.of_bound
        (p := (3 : ENNReal))
        (μ := μx)
        (f := cBlock S)
        (Measurable.of_discrete.aestronglyMeasurable)
        C
        (Filter.Eventually.of_forall hbound)
    exact hmemS
  have hcube :
      ∀ S,
        ∫ x, ‖cBlock S x‖ ^ (3 : ℝ) ∂μx
          ≤
        (1 : ℝ) * (m2 S) ^ (3 / 2 : ℝ) := by
    intro S
    rw [integral_uniformOfFintype_eq_avg_headSupportBlock]
    simpa [cBlock, m2, noisy, s, tailDeg] using hSingle (d := d) k S coeff
  have hmoment :
      ∫ x,
          (∑ S : Finset (longCodePaperGaussianIndex q R),
            Complex.normSq (cBlock S x)) ^ (3 / 2 : ℝ)
        ∂μx
        ≤
      (1 : ℝ) *
        (∑ S : Finset (longCodePaperGaussianIndex q R), m2 S) ^ (3 / 2 : ℝ) := by
    exact
      integral_sum_normSq_rpow_threeHalves_le_of_cube_bounds
        (μ := μx)
        cBlock
        hc_mem
        1
        m2
        (by positivity)
        hm2_nonneg
        hcube
  have hleft :
      ∫ x,
          (∑ S : Finset (longCodePaperGaussianIndex q R),
            Complex.normSq (cBlock S x)) ^ (3 / 2 : ℝ)
        ∂μx
        =
      Probability.avg
        (fun x : LongCodePoint q (R + 1) =>
          (longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
            (q := q) (R := R) s k noisy x) ^ (3 / 2 : ℝ)) := by
    rw [integral_uniformOfFintype_eq_avg_headSupportBlock]
    refine Probability.avg_eq_of_const ?_
    intro x
    congr 1
    symm
    exact
      longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport_eq_sum_all_normSq
        (q := q) (R := R) s k noisy x
  have hright :
      (1 : ℝ) * (∑ S : Finset (longCodePaperGaussianIndex q R), m2 S) ^ (3 / 2 : ℝ)
        =
      (∑ β : LongCodePoint q R,
        if β ∈ s then Complex.normSq (coeff β) else 0) ^ (3 / 2 : ℝ) := by
    rw [one_mul]
    congr 1
    exact sum_headSupportBlockDiagonal_eq_tailMass (q := q) (R := R) s k coeff
  calc
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        (longCodePaperCoordinateTailBasisHeadSupportBlockMassOfSupport
          (q := q) (R := R) s k noisy x) ^ (3 / 2 : ℝ))
      =
    ∫ x,
        (∑ S : Finset (longCodePaperGaussianIndex q R),
          Complex.normSq (cBlock S x)) ^ (3 / 2 : ℝ)
      ∂μx := hleft.symm
    _ ≤
      (1 : ℝ) * (∑ S : Finset (longCodePaperGaussianIndex q R), m2 S) ^ (3 / 2 : ℝ) := hmoment
    _ =
      (∑ β : LongCodePoint q R,
        if β ∈ s then Complex.normSq (coeff β) else 0) ^ (3 / 2 : ℝ) := hright

theorem
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At_of_headSupportSingleBlockCubeNoisyAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hηcube : Real.sqrt q + 2 ≤ (η⁻¹ : ℝ) ^ (3 : ℕ))
    (hSingle :
      MooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt q η) :
    MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At q η := by
  exact
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At_of_blockNoisyAt
      (q := q)
      (η := η)
      hη0 hη1 hηcube
      (mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportBlockNoisyAt_of_headSupportSingleBlockCubeNoisyAt
        (q := q) (η := η) hSingle)

theorem
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff_of_headSupportSingleBlockCubeNoisyAt
    {q : ℕ} [NeZero q]
    (hSingle :
      MooUniformQaryPaperCoordinateTailBasisHeadSupportSingleBlockCubeNoisyAt
        q
        (mooPaperWolffEta q)) :
    MooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisyWolff q := by
  exact
    mooUniformQaryPaperCoordinateTailBasisUnweightedHeadSupportNoisy23At_of_headSupportSingleBlockCubeNoisyAt
      (q := q)
      (η := mooPaperWolffEta q)
      (mooPaperWolffEta_pos q)
      (mooPaperWolffEta_le_one q)
      (by
        rw [mooPaperWolffEta_inv_cube]
        have hsqrt : Real.sqrt q + 2 ≤ 8 * Real.sqrt q := by
          have hsq : (1 : ℝ) ≤ Real.sqrt q := by
            have hq : (1 : ℝ) ≤ q := by
              exact_mod_cast (show 1 ≤ q from Nat.succ_le_of_lt (Nat.pos_of_neZero q))
            nlinarith [Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity), Real.sqrt_nonneg (q : ℝ)]
          linarith
        exact hsqrt)
      hSingle

end

end UniqueGames.ConstantRegime
