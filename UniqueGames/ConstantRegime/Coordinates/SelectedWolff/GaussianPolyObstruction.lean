import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Conditional
import UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinkedObstruction

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.GaussianPolyObstruction

Off-coordinate obstruction to the selected-`lam`, fixed-`γ = mooPaperWolffGamma q` local
Gaussian-poly and inactive base cube theorems.

The witness is the binary two-coordinate sparse function with Fourier support `{0, β_in}`, where
`β_in` lives entirely on the inactive coordinate.  At coordinate `i = 0` the active block
vanishes, so `GaussianPoly = Base`, but the theorem right-hand side still scales with
`Inf₀^(3/2) = 0`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

def gaussianPolyObstructionSupport : Finset (LongCodePoint 2 2) :=
  insert 0 {qLinkedCounterexampleBeta1}

def gaussianPolyObstructionCoeff : LongCodePoint 2 2 → ℂ := fun β =>
  if β = 0 then
    (1 / 2 : ℂ)
  else if β = qLinkedCounterexampleBeta1 then
    (1 / 8 : ℂ)
  else
    0

lemma gaussianPolyObstructionSupport_negClosed :
    LongCodePointNegClosed gaussianPolyObstructionSupport := by
  intro β
  have hneg := neg_eq_self_longCodePoint_two β
  simp only [gaussianPolyObstructionSupport, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left
      calc
        -β = β := hneg
        _ = 0 := h
    · right
      calc
        -β = β := hneg
        _ = qLinkedCounterexampleBeta1 := h
  · rintro (h | h)
    · left
      calc
        β = -β := hneg.symm
        _ = 0 := h
    · right
      calc
        β = -β := hneg.symm
        _ = qLinkedCounterexampleBeta1 := h

lemma gaussianPolyObstructionCoeff_conjSymmetric :
    LongCodePointConjSymmetric gaussianPolyObstructionCoeff := by
  intro β
  have hneg := neg_eq_self_longCodePoint_two β
  have hcoeff : gaussianPolyObstructionCoeff (-β) =
      gaussianPolyObstructionCoeff β := congrArg gaussianPolyObstructionCoeff hneg
  calc
    gaussianPolyObstructionCoeff (-β) = gaussianPolyObstructionCoeff β := hcoeff
    _ = Complex.conj (gaussianPolyObstructionCoeff β) := by
      unfold gaussianPolyObstructionCoeff
      split_ifs <;> apply Complex.ext <;> norm_num

def gaussianPolyObstruction : LongCodeRealFunc 2 2 :=
  longCodeSparseBasisSumR
    gaussianPolyObstructionSupport
    gaussianPolyObstructionCoeff

lemma gaussianPolyObstructionCoeff_zero :
    gaussianPolyObstructionCoeff 0 = (1 / 2 : ℂ) := by
  unfold gaussianPolyObstructionCoeff
  simp

lemma gaussianPolyObstructionCoeff_beta1 :
    gaussianPolyObstructionCoeff qLinkedCounterexampleBeta1 = (1 / 8 : ℂ) := by
  unfold gaussianPolyObstructionCoeff
  simp [qLinkedCounterexampleBeta1_ne_zero]

lemma gaussianPolyObstructionFourierCoeff
    (β : LongCodePoint 2 2) :
    longCodeFourierCoeffReal (q := 2) (R := 2) gaussianPolyObstruction β =
      if β ∈ gaussianPolyObstructionSupport then gaussianPolyObstructionCoeff β else 0 := by
  simpa [gaussianPolyObstruction] using
    longCodeFourierCoeffReal_sparseBasisSumR
      (q := 2) (R := 2)
      gaussianPolyObstructionSupport
      gaussianPolyObstructionSupport_negClosed
      gaussianPolyObstructionCoeff
      gaussianPolyObstructionCoeff_conjSymmetric
      β

lemma gaussianPolyObstruction_formulaC
    (x : LongCodePoint 2 2) :
    ((gaussianPolyObstruction x : ℝ) : ℂ) =
      (1 / 2 : ℂ) +
        (1 / 8 : ℂ) * longCodeChar (q := 2) qLinkedCounterexampleBeta1 x := by
  have hzero_not_mem :
      (0 : LongCodePoint 2 2) ∉ ({qLinkedCounterexampleBeta1} : Finset (LongCodePoint 2 2)) := by
    rw [Finset.notMem_singleton]
    exact fun hEq => qLinkedCounterexampleBeta1_ne_zero hEq.symm
  calc
    ((gaussianPolyObstruction x : ℝ) : ℂ) =
        longCodeSparseBasisSumC
          (q := 2) (R := 2)
          gaussianPolyObstructionSupport
          gaussianPolyObstructionCoeff
          x := by
      symm
      simpa [gaussianPolyObstruction] using
        longCodeSparseBasisSumC_eq_ofReal
          (q := 2) (R := 2)
          gaussianPolyObstructionSupport
          gaussianPolyObstructionSupport_negClosed
          gaussianPolyObstructionCoeff
          gaussianPolyObstructionCoeff_conjSymmetric
          x
    _ =
        gaussianPolyObstructionCoeff 0 * longCodeChar (q := 2) 0 x +
          ∑ y ∈ ({qLinkedCounterexampleBeta1} : Finset (LongCodePoint 2 2)),
            gaussianPolyObstructionCoeff y * longCodeChar (q := 2) y x := by
      unfold longCodeSparseBasisSumC gaussianPolyObstructionSupport
      rw [Finset.sum_insert hzero_not_mem]
    _ =
        gaussianPolyObstructionCoeff 0 * longCodeChar (q := 2) 0 x +
          gaussianPolyObstructionCoeff qLinkedCounterexampleBeta1 *
            longCodeChar (q := 2) qLinkedCounterexampleBeta1 x := by
      rw [Finset.sum_singleton]
    _ =
        (1 / 2 : ℂ) +
          (1 / 8 : ℂ) * longCodeChar (q := 2) qLinkedCounterexampleBeta1 x := by
      simp [gaussianPolyObstructionCoeff_zero, gaussianPolyObstructionCoeff_beta1, longCodeChar]

lemma gaussianPolyObstruction_formula
    (x : LongCodePoint 2 2) :
    gaussianPolyObstruction x =
      (1 / 2 : ℝ) +
        (1 / 8 : ℝ) * (longCodeChar (q := 2) qLinkedCounterexampleBeta1 x).re := by
  have hre := congrArg Complex.re (gaussianPolyObstruction_formulaC x)
  simpa [Complex.add_re, mul_comm, mul_left_comm, mul_assoc] using hre

lemma gaussianPolyObstruction_nonneg
    (x : LongCodePoint 2 2) :
    0 ≤ gaussianPolyObstruction x := by
  rw [gaussianPolyObstruction_formula]
  have h1 :
      -1 ≤ (longCodeChar (q := 2) qLinkedCounterexampleBeta1 x).re := by
    have hs := longCodeChar_re_sq_eq_one_two qLinkedCounterexampleBeta1 x
    nlinarith
  nlinarith

lemma gaussianPolyObstruction_le_one
    (x : LongCodePoint 2 2) :
    gaussianPolyObstruction x ≤ 1 := by
  rw [gaussianPolyObstruction_formula]
  have h1 :
      (longCodeChar (q := 2) qLinkedCounterexampleBeta1 x).re ≤ 1 := by
    have hs := longCodeChar_re_sq_eq_one_two qLinkedCounterexampleBeta1 x
    nlinarith
  nlinarith

lemma gaussianPolyObstruction_mean :
    longCodeMean gaussianPolyObstruction = (1 / 2 : ℝ) := by
  have h0 : (longCodeMean gaussianPolyObstruction : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    have h0' :=
      longCodeFourierCoeffReal_zero_eq_mean (q := 2) (R := 2) gaussianPolyObstruction
    rw [gaussianPolyObstructionFourierCoeff] at h0'
    simpa [gaussianPolyObstructionSupport, gaussianPolyObstructionCoeff_zero] using h0'.symm
  exact Complex.ofReal_injective h0

lemma gaussianPolyObstruction_influence_zero :
    longCodeLowDegreeInfluence (q := 2) (R := 2) 1 gaussianPolyObstruction (0 : Fin 2) = 0 := by
  have hfilter :
      (Finset.univ.filter fun α : LongCodePoint 2 2 =>
        α (0 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 2) α ≤ 1) = {qLinkedCounterexampleBeta0} := by
    native_decide
  unfold longCodeLowDegreeInfluence
  rw [hfilter, Finset.sum_singleton]
  rw [gaussianPolyObstructionFourierCoeff, ite_eq_right]
  · simp
  · simp [gaussianPolyObstructionSupport, qLinkedCounterexampleBeta0_ne_zero,
      qLinkedCounterexampleBeta0_ne_beta1]

lemma gaussianPolyObstruction_influence_one :
    longCodeLowDegreeInfluence (q := 2) (R := 2) 1 gaussianPolyObstruction (1 : Fin 2) =
      (1 / 8 : ℝ) ^ (2 : ℕ) := by
  have hfilter :
      (Finset.univ.filter fun α : LongCodePoint 2 2 =>
        α (1 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 2) α ≤ 1) = {qLinkedCounterexampleBeta1} := by
    native_decide
  unfold longCodeLowDegreeInfluence
  rw [hfilter, Finset.sum_singleton]
  rw [gaussianPolyObstructionFourierCoeff, ite_eq_left]
  · simp [gaussianPolyObstructionCoeff_beta1, Complex.normSq, pow_two]
  · simp [gaussianPolyObstructionSupport]

lemma gaussianPolyObstruction_influence_le_quarter
    (i : Fin 2) :
    longCodeLowDegreeInfluence (q := 2) (R := 2) 1 gaussianPolyObstruction i ≤ (1 / 4 : ℝ) := by
  fin_cases i
  · exact gaussianPolyObstruction_influence_zero.le.trans (by norm_num)
  · simpa using
      gaussianPolyObstruction_influence_one.le.trans
        (by norm_num : ((1 / 8 : ℝ) ^ (2 : ℕ)) ≤ (1 / 4 : ℝ))

def gaussianPolyObstructionI : Fin 2 := 0

def gaussianPolyObstructionX : LongCodePoint 2 2 := 0

def gaussianPolyObstructionYr :
    longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ := fun _ => 0

lemma gaussianPolyObstruction_base
    (yr : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ) :
    longCodePaperCoordinateBase
        (q := 2) (R := 2) (mooPaperWolffGamma 2) 1 gaussianPolyObstructionI
        gaussianPolyObstruction gaussianPolyObstructionX
        (longCodePaperGaussianSplitAssemble
          (q := 2) (R := 2) gaussianPolyObstructionI (fun _ => 0) yr) =
      (1 / 2 : ℝ) + (mooPaperWolffEta 2) * (1 / 8 : ℝ) := by
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 2 2 =>
          β gaussianPolyObstructionI = 0 ∧ longCodeDegree (q := 2) β ≤ 1)) =
      {0, qLinkedCounterexampleBeta1} := by
    native_decide
  have hdeg1 : longCodeDegree (q := 2) qLinkedCounterexampleBeta1 = 1 := by
    native_decide
  have hdeg0 : longCodeDegree (q := 2) (0 : LongCodePoint 2 2) = 0 := by
    native_decide
  have hprod_lt_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => j.1 < gaussianPolyObstructionI.1))
          (fun j =>
            longCodePaperGaussianFactor
              (q := 2) (R := 2) (0 : LongCodePoint 2 2) j
              (longCodePaperGaussianSplitAssemble
                (q := 2) (R := 2) gaussianPolyObstructionI (fun _ => 0) yr)) =
        (1 : ℂ) := by
    simp [gaussianPolyObstructionI]
  have hprod_lt_beta1 :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => j.1 < gaussianPolyObstructionI.1))
          (fun j =>
            longCodePaperGaussianFactor
              (q := 2) (R := 2) qLinkedCounterexampleBeta1 j
              (longCodePaperGaussianSplitAssemble
                (q := 2) (R := 2) gaussianPolyObstructionI (fun _ => 0) yr)) =
        (1 : ℂ) := by
    simp [gaussianPolyObstructionI]
  have hprod_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => gaussianPolyObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 2) (R := 2) 0 j gaussianPolyObstructionX) =
        (1 : ℂ) := by
    have hfilter_gt :
        (Finset.univ.filter (fun j : Fin 2 => gaussianPolyObstructionI.1 < j.1)) = {(1 : Fin 2)} := by
      native_decide
    rw [hfilter_gt, Finset.prod_singleton]
    simp [longCodePaperDiscreteFactor]
  have hprod_beta1 :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => gaussianPolyObstructionI.1 < j.1))
          (fun j =>
            longCodePaperDiscreteFactor
              (q := 2) (R := 2) qLinkedCounterexampleBeta1 j gaussianPolyObstructionX) =
        (1 : ℂ) := by
    have hfilter_gt :
        (Finset.univ.filter (fun j : Fin 2 => gaussianPolyObstructionI.1 < j.1)) = {(1 : Fin 2)} := by
      native_decide
    rw [hfilter_gt, Finset.prod_singleton]
    simp [gaussianPolyObstructionX, longCodePaperDiscreteFactor, qLinkedCounterexampleBeta1]
  unfold longCodePaperCoordinateBase
  unfold longCodePaperCoordinateBaseC
  rw [hfilter, Finset.sum_pair (show (0 : LongCodePoint 2 2) ≠ qLinkedCounterexampleBeta1 by
    intro hEq
    exact qLinkedCounterexampleBeta1_ne_zero hEq.symm)]
  rw [hdeg0, hdeg1, hprod_lt_zero, hprod_lt_beta1, hprod_zero, hprod_beta1]
  have hmem0 : (0 : LongCodePoint 2 2) ∈ gaussianPolyObstructionSupport := by
    simp [gaussianPolyObstructionSupport]
  have hmem1 : qLinkedCounterexampleBeta1 ∈ gaussianPolyObstructionSupport := by
    simp [gaussianPolyObstructionSupport]
  rw [gaussianPolyObstructionFourierCoeff, ite_eq_left hmem0]
  rw [gaussianPolyObstructionFourierCoeff, ite_eq_left hmem1]
  simp [gaussianPolyObstructionCoeff_zero, gaussianPolyObstructionCoeff_beta1,
    one_sub_mooPaperWolffGamma]

lemma gaussianPolyObstruction_baseAbsDeviationCubeIntegrand_eq_const
    (yr : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ) :
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
        (q := 2) (R := 2) (mooPaperWolffGamma 2) 1 gaussianPolyObstructionI
        gaussianPolyObstruction gaussianPolyObstructionX yr =
      ((mooPaperWolffEta 2) * (1 / 8 : ℝ)) ^ (3 : ℕ) := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
  rw [gaussianPolyObstruction_base yr]
  have hnonneg : 0 ≤ (mooPaperWolffEta 2) * (1 / 8 : ℝ) := by
    positivity [mooPaperWolffEta_pos 2]
  have heta_nonneg : 0 ≤ mooPaperWolffEta 2 := le_of_lt (mooPaperWolffEta_pos 2)
  simp [abs_of_nonneg heta_nonneg]

lemma gaussianPolyObstruction_avg_integral_baseAbsDeviationCube_pos :
    0 <
      Probability.avg (fun x : LongCodePoint 2 2 =>
        ∫ yr : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ,
          longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
            (q := 2) (R := 2) (mooPaperWolffGamma 2) 1 gaussianPolyObstructionI
            gaussianPolyObstruction x yr
          ∂(Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI =>
              gaussianReal 0 1))) := by
  let μr : Measure (longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ) :=
    Measure.pi
      (fun _ : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI => gaussianReal 0 1)
  let F : LongCodePoint 2 2 → ℝ := fun x =>
    ∫ yr : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ,
      longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
        (q := 2) (R := 2) (mooPaperWolffGamma 2) 1 gaussianPolyObstructionI
        gaussianPolyObstruction x yr
      ∂μr
  have hF_nonneg :
      ∀ x : LongCodePoint 2 2, 0 ≤ F x := by
    intro x
    exact integral_nonneg fun yr =>
      longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand_nonneg
        (q := 2) (R := 2) (γ := mooPaperWolffGamma 2) (d := 1) (i := gaussianPolyObstructionI)
        (h := gaussianPolyObstruction) (x := x) (yr := yr)
  have hpoint :
      F gaussianPolyObstructionX = ((mooPaperWolffEta 2) * (1 / 8 : ℝ)) ^ (3 : ℕ) := by
    unfold F
    calc
      ∫ yr : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ,
          longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
            (q := 2) (R := 2) (mooPaperWolffGamma 2) 1 gaussianPolyObstructionI
            gaussianPolyObstruction gaussianPolyObstructionX yr
        ∂μr
        =
      ∫ _yr : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ,
          ((mooPaperWolffEta 2) * (1 / 8 : ℝ)) ^ (3 : ℕ)
        ∂μr := by
            refine MeasureTheory.integral_congr_ae ?_
            exact Filter.Eventually.of_forall gaussianPolyObstruction_baseAbsDeviationCubeIntegrand_eq_const
      _ = ((mooPaperWolffEta 2) * (1 / 8 : ℝ)) ^ (3 : ℕ) := by
            simp [μr]
  have hcard : Fintype.card (LongCodePoint 2 2) = 4 := by
    native_decide
  have havg_lower :
      (((mooPaperWolffEta 2) * (1 / 8 : ℝ)) ^ (3 : ℕ)) / 4 ≤ Probability.avg F := by
    unfold Probability.avg
    rw [hcard]
    have hsum_lower : F gaussianPolyObstructionX ≤ ∑ x : LongCodePoint 2 2, F x := by
      simpa using
        (Finset.single_le_sum
          (fun x hx => hF_nonneg x)
          (by simp : gaussianPolyObstructionX ∈
            (Finset.univ : Finset (LongCodePoint 2 2))))
    have hsum_lower' :
        ((mooPaperWolffEta 2) * (1 / 8 : ℝ)) ^ (3 : ℕ) ≤ ∑ x : LongCodePoint 2 2, F x := by
      simpa [hpoint] using hsum_lower
    exact div_le_div_of_nonneg_right hsum_lower' (by positivity)
  have hconst_pos : 0 < (((mooPaperWolffEta 2) * (1 / 8 : ℝ)) ^ (3 : ℕ)) / 4 := by
    positivity [mooPaperWolffEta_pos 2]
  exact lt_of_lt_of_le hconst_pos havg_lower

theorem
    not_MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_two :
    ¬
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma
        2 := by
  intro hbase
  have hmain :=
    hbase 1 (by positivity) 1 (1 / 4 : ℝ)
      (by positivity)
      (by norm_num)
      (R := 2)
      gaussianPolyObstruction
      gaussianPolyObstruction_nonneg
      gaussianPolyObstruction_le_one
      (by simpa using gaussianPolyObstruction_mean)
      gaussianPolyObstruction_influence_le_quarter
      gaussianPolyObstructionI
  rcases hmain with ⟨_, hmain⟩
  have hmain0 :
      Probability.avg (fun x : LongCodePoint 2 2 =>
        ∫ yr : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI → ℝ,
          longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
            (q := 2) (R := 2) (mooPaperWolffGamma 2) 1 gaussianPolyObstructionI
            gaussianPolyObstruction x yr
          ∂(Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex 2 2 gaussianPolyObstructionI =>
              gaussianReal 0 1))) ≤ 0 := by
    simpa [gaussianPolyObstructionI, gaussianPolyObstruction_influence_zero] using hmain
  exact (not_lt_of_ge hmain0) gaussianPolyObstruction_avg_integral_baseAbsDeviationCube_pos

theorem
    not_MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma_two :
    ¬
      MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma
        2 := by
  intro hlocal
  exact
    not_MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_two
      (mooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_gaussianPolyAbsDeviationCubeSelectedAtWolffGamma
        (q := 2) hlocal)

end

end UniqueGames.ConstantRegime
