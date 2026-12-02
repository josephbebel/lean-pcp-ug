import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.Active.LabelCoeffTail

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffCubicReduction

Reduction of the averaged coefficient-cube bound to a mixed tail-basis
hypercontractive inequality.

`LabelCoeffTail` expresses a fixed active label coefficient as a sum over tail
indices:

`longCodePaperCoordinateGaussianLabelCoeffC = ∑ β, tailCoeff β * tailBasis β`.

The theorems here assume an averaged `L^3/L^2` inequality for those mixed tail-basis sums,
including the stated degree-dependent constant bound. From that input they derive
`MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound` and the direct cubic
bound. The tail-basis inequality is an explicit hypothesis of this reduction.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

def longCodePaperCoordinateTailBasisSumC
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (c : LongCodePoint q R → ℂ)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) : ℂ :=
  ∑ β : LongCodePoint q R,
    if longCodeDegree (q := q) β < d then
      c β *
        longCodePaperCoordinateTailBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x)
          (longCodePaperGaussianTail (q := q) (R := R) k z)
    else
      0

def longCodePaperCoordinateTailCoeffMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q) : ℝ :=
  ∑ β : LongCodePoint q R,
    if longCodeDegree (q := q) β < d then
      Complex.normSq
        (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h a.1 β)
    else
      0

def MooUniformQaryPaperCoordinateTailBasisAveragedCubeBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ,
    ∀ {R : ℕ} (k : Fin (R + 1)),
      ∃ C : ℝ,
        0 ≤ C ∧
        (Real.sqrt q + 2) * C ≤ (8 * Real.sqrt q) ^ d ∧
        let μx : Measure (LongCodePoint q (R + 1)) :=
          Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
        let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
          Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
        let μ := μx.prod μz
        ∀ c : LongCodePoint q R → ℂ,
          MemLp
            (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
              longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k c p.1 p.2)
            3
            μ ∧
          ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
              ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k c p.1 p.2‖ ^ (3 : ℝ)
            ∂μ
            ≤
          C *
            (∑ β : LongCodePoint q R,
              if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ)

theorem longCodePaperCoordinateTailCoeff_normSq_le_fourierMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (b : LongCodeValue q)
    (hb : b ≠ 0)
    (β : LongCodePoint q R) :
    Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β)
      ≤
    Complex.normSq
      (longCodeFourierCoeffReal (q := q) (R := R + 1) h
        (longCodePointInsertAt (q := q) k b β)) := by
  have hbase_nonneg : 0 ≤ Complex.normSq ((1 - γ : ℂ)) := Complex.normSq_nonneg _
  have hbase_le_one : Complex.normSq ((1 - γ : ℂ)) ≤ 1 := by
    simp [Complex.normSq]
    nlinarith [hγ0, hγ1]
  have hpow_nonneg :
      0 ≤ Complex.normSq (((1 - γ : ℂ) ^ longCodeDegree (q := q) β)) := Complex.normSq_nonneg _
  have hpow_le_one :
      Complex.normSq (((1 - γ : ℂ) ^ longCodeDegree (q := q) β)) ≤ 1 := by
    simpa using
      (pow_le_one₀
        (n := longCodeDegree (q := q) β)
        hbase_nonneg
        hbase_le_one)
  have hscale_le :
      Complex.normSq ((1 - γ : ℂ) * ((1 - γ : ℂ) ^ longCodeDegree (q := q) β)) ≤ 1 := by
    rw [Complex.normSq_mul]
    calc
      Complex.normSq ((1 - γ : ℂ)) *
          Complex.normSq (((1 - γ : ℂ) ^ longCodeDegree (q := q) β))
        ≤
      1 * 1 := by
          exact mul_le_mul hbase_le_one hpow_le_one hpow_nonneg (by positivity)
      _ = 1 := by ring
  calc
    Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β)
      =
    Complex.normSq (((((1 - γ : ℝ) : ℂ) *
          ((1 - γ : ℂ) ^ longCodeDegree (q := q) β)) *
        longCodeFourierCoeffReal (q := q) (R := R + 1) h
          (longCodePointInsertAt (q := q) k b β))) := by
            simp [longCodePaperCoordinateTailCoeffC, hb]
    _ =
    Complex.normSq (((1 - γ : ℂ) * ((1 - γ : ℂ) ^ longCodeDegree (q := q) β))) *
      Complex.normSq
        (longCodeFourierCoeffReal (q := q) (R := R + 1) h
          (longCodePointInsertAt (q := q) k b β)) := by
            simp [Complex.normSq_mul]
    _ ≤
    1 *
      Complex.normSq
        (longCodeFourierCoeffReal (q := q) (R := R + 1) h
          (longCodePointInsertAt (q := q) k b β)) := by
            exact mul_le_mul_of_nonneg_right hscale_le (Complex.normSq_nonneg _)
    _ =
    Complex.normSq
      (longCodeFourierCoeffReal (q := q) (R := R + 1) h
        (longCodePointInsertAt (q := q) k b β)) := by
          ring

theorem sum_longCodePaperCoordinateTailCoeffMass_le_lowDegreeInfluence
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    ∑ a : LongCodePaperGaussianLabel q,
        longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k := by
  classical
  let G : LongCodeValue q → ℝ := fun b =>
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then
        Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β)
      else
        0
  have hsub :
      ∑ a : LongCodePaperGaussianLabel q,
          longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a
        =
      ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0), G b := by
    symm
    simpa [G, longCodePaperCoordinateTailCoeffMass] using
      (Finset.sum_subtype
        (s := Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
        (h := by
          intro b
          simp)
        (f := G))
  have hpointwise :
      ∀ b : LongCodeValue q,
        b ≠ 0 →
        G b
          ≤
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q)
              (longCodePointInsertAt (q := q) k b β) ≤ d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k b β))
          else
            0 := by
    intro b hb
    unfold G
    refine Finset.sum_le_sum ?_
    intro β hβ
    by_cases hdeg : longCodeDegree (q := q) β < d
    · have hdeg' :
          longCodeDegree (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β)
            ≤ d := by
        rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
        exact Nat.succ_le_of_lt hdeg
      calc
        (if longCodeDegree (q := q) β < d then
            Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β)
          else
            0)
          =
        Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β) := by
              simp [hdeg]
        _ ≤
        Complex.normSq
          (longCodeFourierCoeffReal (q := q) (R := R + 1) h
            (longCodePointInsertAt (q := q) k b β)) := by
              exact
                longCodePaperCoordinateTailCoeff_normSq_le_fourierMass
                  (q := q) (R := R) γ k h hγ0 hγ1 b hb β
        _ =
        (if longCodeDegree (q := q)
              (longCodePointInsertAt (q := q) k b β) ≤ d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k b β))
          else
            0) := by
              rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
              simp [Nat.succ_le_of_lt hdeg]
    · have hdeg' :
          ¬ longCodeDegree (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β)
            ≤ d := by
        intro hle
        rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β] at hle
        exact hdeg (Nat.lt_of_succ_le hle)
      rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb β]
      simp [hdeg]
  have hinfl_eq :
      longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k
        =
      ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0),
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q)
                (longCodePointInsertAt (q := q) k b β) ≤ d then
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R + 1) h
                (longCodePointInsertAt (q := q) k b β))
          else
            0 := by
    unfold longCodeLowDegreeInfluence
    rw [show
        ∑ α ∈ Finset.univ.filter
          (fun α : LongCodePoint q (R + 1) =>
            α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d),
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
          =
        ∑ α : LongCodePoint q (R + 1),
          if α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
          else
            0 by
          simpa [Finset.mem_univ] using
            (Finset.sum_filter
              (s := (Finset.univ : Finset (LongCodePoint q (R + 1))))
              (p := fun α : LongCodePoint q (R + 1) =>
                α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
              (f := fun α : LongCodePoint q (R + 1) =>
                Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)))]
    rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k
      (fun α : LongCodePoint q (R + 1) =>
        if α k ≠ 0 ∧ longCodeDegree (q := q) α ≤ d then
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R + 1) h α)
        else
          0)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro b hb
    by_cases hb0 : b ≠ 0
    · simp [hb0, longCodePointInsertAt_apply_self]
    · simp [hb0, longCodePointInsertAt_apply_self]
  calc
    ∑ a : LongCodePaperGaussianLabel q,
        longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a
      =
    ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0), G b := hsub
    _ ≤
    ∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0),
      ∑ β : LongCodePoint q R,
        if longCodeDegree (q := q)
              (longCodePointInsertAt (q := q) k b β) ≤ d then
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R + 1) h
              (longCodePointInsertAt (q := q) k b β))
        else
          0 := by
            refine Finset.sum_le_sum ?_
            intro b hb
            exact hpointwise b ((Finset.mem_filter.mp hb).2)
    _ =
    longCodeLowDegreeInfluence (q := q) (R := R + 1) d h k := hinfl_eq.symm

theorem mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound_of_tailBasisAveragedCubeBound
    {q : ℕ} [NeZero q]
    (htail : MooUniformQaryPaperCoordinateTailBasisAveragedCubeBound q) :
    MooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hR0 : R ≠ 0 := NeZero.ne R
  cases' Nat.exists_eq_succ_of_ne_zero hR0 with S hR
  subst hR
  rcases htail d i with ⟨C, hC, htailC, htail_cube⟩
  let m2 : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateTailCoeffMass (q := q) (R := S) γ d i h a
  refine ⟨C, m2, hC, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold m2 longCodePaperCoordinateTailCoeffMass
    exact Finset.sum_nonneg fun β _ => by split_ifs <;> simp [Complex.normSq_nonneg]
  ·
    let μx : Measure (LongCodePoint q (S + 1)) :=
      Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (S + 1)))
    let μz : Measure (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) :=
      Gaussian.gaussianPi (longCodePaperGaussianDim q (S + 1))
    let μ : Measure (LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ)) :=
      μx.prod μz
    intro a
    let c : LongCodePoint q S → ℂ := fun β =>
      longCodePaperCoordinateTailCoeffC (q := q) (R := S) γ i h a.1 β
    have hcoeff_eq :
        ∀ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := S + 1) γ d i h a p.1 p.2
            =
          longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i c p.1 p.2 := by
      intro p
      rcases p with ⟨x, z⟩
      simpa [longCodePaperCoordinateTailBasisSumC, c] using
        longCodePaperCoordinateGaussianLabelCoeffC_eq_sum_tailCoeff_mul_tailBasis
          (q := q) (R := S) γ d i h a x z
    rw [show
        (fun p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) =>
          longCodePaperCoordinateGaussianLabelCoeffC
            (q := q) (R := S + 1) γ d i h a p.1 p.2)
          =
        (fun p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) =>
          longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i c p.1 p.2) by
          funext p
          exact hcoeff_eq p]
    simpa [μx, μz, μ] using (htail_cube c).1
  ·
    let μx : Measure (LongCodePoint q (S + 1)) :=
      Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (S + 1)))
    let μz : Measure (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ) :=
      Gaussian.gaussianPi (longCodePaperGaussianDim q (S + 1))
    let μ : Measure (LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ)) :=
      μx.prod μz
    intro a
    let c : LongCodePoint q S → ℂ := fun β =>
      longCodePaperCoordinateTailCoeffC (q := q) (R := S) γ i h a.1 β
    have hcoeff_eq :
        ∀ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
          longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := S + 1) γ d i h a p.1 p.2
            =
          longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i c p.1 p.2 := by
      intro p
      rcases p with ⟨x, z⟩
      simpa [longCodePaperCoordinateTailBasisSumC, c] using
        longCodePaperCoordinateGaussianLabelCoeffC_eq_sum_tailCoeff_mul_tailBasis
          (q := q) (R := S) γ d i h a x z
    have hint_eq :
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖longCodePaperCoordinateGaussianLabelCoeffC
                (q := q) (R := S + 1) γ d i h a p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
          =
        ∫ p : LongCodePoint q (S + 1) × (Fin (longCodePaperGaussianDim q (S + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := S) d i c p.1 p.2‖ ^ (3 : ℝ)
          ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards with p
      rw [hcoeff_eq p]
    rw [hint_eq]
    simpa [μx, μz, μ, m2, c, longCodePaperCoordinateTailCoeffMass] using (htail_cube c).2
  · have hsum_m2 :
        ∑ a : LongCodePaperGaussianLabel q, m2 a
          ≤
        longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i := by
      simpa [m2] using
        sum_longCodePaperCoordinateTailCoeffMass_le_lowDegreeInfluence
          (q := q) (R := S) γ d i h hγ0 hγ1
    have hm2_nonneg :
        0 ≤ ∑ a : LongCodePaperGaussianLabel q, m2 a := by
      exact Finset.sum_nonneg fun a _ => by
        exact show 0 ≤ m2 a by
          unfold m2 longCodePaperCoordinateTailCoeffMass
          exact Finset.sum_nonneg fun β _ => by
            split_ifs <;> simp [Complex.normSq_nonneg]
    have hinf_nonneg :
        0 ≤ longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i := by
      unfold longCodeLowDegreeInfluence
      exact Finset.sum_nonneg fun α _ => Complex.normSq_nonneg _
    have hrpow :
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ)
          ≤
        (longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i) ^ (3 / 2 : ℝ) := by
      exact Real.rpow_le_rpow hm2_nonneg hsum_m2 (by norm_num)
    calc
      (Real.sqrt q + 2) * (C * (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ))
        =
      ((Real.sqrt q + 2) * C) *
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by ring
      _ ≤
      ((8 * Real.sqrt q) ^ d) *
        (∑ a : LongCodePaperGaussianLabel q, m2 a) ^ (3 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right htailC (by positivity)
      _ ≤
      ((8 * Real.sqrt q) ^ d) *
        (longCodeLowDegreeInfluence (q := q) (R := S + 1) d h i ^ (3 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hrpow (by positivity)

theorem
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_tailBasisAveragedCubeBound
    {q : ℕ} [NeZero q]
    (hblock_int : MooUniformQaryPaperCoordinateGaussianBlockCubeIntegrable q)
    (hV_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (htail : MooUniformQaryPaperCoordinateTailBasisAveragedCubeBound q) :
    MooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect q := by
  refine
    mooUniformQaryPaperCoordinateConcreteCombinedCubicBoundDirect_of_blockIntegrable_and_averagedLabelCoeffCubeBound
      (q := q) hblock_int hV_int ?_
  exact
    mooUniformQaryPaperCoordinateGaussianLabelCoeffAveragedCubeBound_of_tailBasisAveragedCubeBound
      (q := q) htail

end

end UniqueGames.ConstantRegime
