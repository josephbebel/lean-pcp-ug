import Grassmann.Pseudorandom.Eq30.Delta.Support
import Grassmann.Pseudorandom.Eq30.Third.DeltaAmplitude
import Grassmann.Pseudorandom.Eq30.FourthSquare.DeltaSquare

/-!
# The `Δ_{[2:m]}` Cauchy–Schwarz step of equation (30) for one frequency tuple

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom
sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006). After the `Ψ_{7b}` step,
the paper applies Cauchy–Schwarz over the pairs `(p_{Δ_s}, q_{Δ_s})`, `s = 2, …, m`. For a fixed
frequency tuple, the four row factors depend on this pair of batches through `p`, `q`, `p + q`
and `q` respectively, so Cauchy–Schwarz for additive pairs bounds the average of their product
by the product of the square roots of four square masses (`deltaCauchyWeight`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The product `√E[f₁²] · √E[f₂] · √E[f₃²] · √E[f₄]` of the four square masses left by the
`Δ_{[2:m]}` Cauchy–Schwarz step for one frequency tuple `source`, each averaged over one
`Δ_{[2:m]}` batch. The second and fourth masses already contain the `Ψ_{7b}` average. -/
noncomputable def MainTheorem.Eq30.deltaCauchyWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (source : MainTheorem.Eq30.SourceTuple data V) : ℝ :=
  let first := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          0 delta 0))
      (MainTheorem.Eq30.Canonical.firstSource data) source.1.1
  let second := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
      gammaBarValues 0 delta source
  let third := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          0 0 delta))
      (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1
  let fourth := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues psiValues 0 delta))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
        (data.source.completeFourthFrequency source) ^ 2)
  Real.sqrt (Probability.avg (fun delta => first delta ^ 2)) *
    Real.sqrt (Probability.avg second) *
    Real.sqrt (Probability.avg (fun delta => third delta ^ 2)) *
    Real.sqrt (Probability.avg fourth)

/-- Equation (30), the `Δ_{[2:m]}` step for one frequency tuple: the average over the two
batches `deltaP`, `deltaQ` of the weight `psiCauchyWeight` is at most `deltaCauchyWeight`.
The proof checks that the four factors depend on `(deltaP, deltaQ)` only through `deltaP`,
`deltaQ`, `deltaP + deltaQ` and `deltaQ`, and applies additive-pair Cauchy–Schwarz. -/
theorem MainTheorem.Eq30.sourceWeight_delta_cauchySchwarz
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (hfourth : rows 3 = data.paperRows hnormal 3)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (source : MainTheorem.Eq30.SourceTuple data V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
            gammaBarValues deltaP deltaQ source)) ≤
      MainTheorem.Eq30.deltaCauchyWeight data hnormal B F rows outer
        gammaBarValues source := by
  classical
  unfold MainTheorem.Eq30.deltaCauchyWeight
  have hfirst (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.firstSource data) source.1.1 =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 deltaP 0))
          (MainTheorem.Eq30.Canonical.firstSource data) source.1.1 := by
    exact MainTheorem.Eq30.firstRowFiber_qDelta_independent
      data hnormal B F rows hrows outer gammaBarValues 0 deltaP deltaQ 0
      (MainTheorem.Eq30.Canonical.firstSource data) source.1.1
  have hsecond (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
          gammaBarValues deltaP deltaQ source =
        MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
          gammaBarValues 0 deltaQ source := by
    exact MainTheorem.Eq30.secondPsiSquare_pDelta_independent
      data hnormal B F rows hrows outer gammaBarValues deltaP 0 deltaQ source
  have hthird (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1 =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 (fun delta => deltaP delta + deltaQ delta)))
          (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1 := by
    exact MainTheorem.Eq30.thirdRowFiber_delta_sum
      data hnormal B F rows hrows outer gammaBarValues 0 deltaP deltaQ
      (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1
  have hfourthFiber
      (psiValues : MainTheorem.Eq30.StaticPsi data V)
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (data.source.completeFourthFrequency source) =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (data.source.completeFourthFrequency source) := by
    have hmap :
        MainTheorem.Boundary.commonAmbientCoeffMap rows 3 =
          MainTheorem.Boundary.commonAmbientCoeffMap
            (data.paperRows hnormal) 3 := by
      unfold MainTheorem.Boundary.commonAmbientCoeffMap
      rw [hfourth]
    unfold deltaFiberValue
    apply Finset.sum_congr rfl
    intro frequency _
    unfold MainTheorem.Eq30.paperRowSourceAmplitude
      MainTheorem.Eq30.paperRowSourceStaticFrequency
    rw [hmap]
  have hfourthSquare
      (psiValues : MainTheorem.Eq30.StaticPsi data V)
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      (deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (data.source.completeFourthFrequency source)) ^ 2 =
        (deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues 0 deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (data.source.completeFourthFrequency source)) ^ 2 := by
    rw [hfourthFiber]
    exact MainTheorem.Eq30.fourthRowFiber_sq_pDelta_independent
      data hnormal B F outer gammaBarValues psiValues deltaP deltaQ
      (data.source.completeFourthFrequency source)
  have hfourthAverage
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues psiValues deltaP deltaQ))
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
            (data.source.completeFourthFrequency source) ^ 2) =
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues psiValues 0 deltaQ))
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
            (data.source.completeFourthFrequency source) ^ 2) := by
    apply congrArg Probability.avg
    funext psiValues
    exact hfourthSquare psiValues deltaP deltaQ
  let first := fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            0 deltaP 0))
        (MainTheorem.Eq30.Canonical.firstSource data) source.1.1
  let secondRoot := fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Real.sqrt (MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
        gammaBarValues 0 deltaQ source)
  let third := fun delta : MainTheorem.Eq30.StaticDelta data V =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            0 0 delta))
        (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1
  let fourthRoot := fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Real.sqrt (Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues 0 deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (data.source.completeFourthFrequency source) ^ 2))
  have hweight (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
          gammaBarValues deltaP deltaQ source =
        |first deltaP| * |secondRoot deltaQ| *
          |third (deltaP + deltaQ)| * |fourthRoot deltaQ| := by
    unfold MainTheorem.Eq30.psiCauchyWeight
    dsimp only
    rw [hfirst deltaP deltaQ, hsecond deltaP deltaQ,
      hthird deltaP deltaQ, hfourthAverage deltaP deltaQ]
    rw [abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [show (fun delta => deltaP delta + deltaQ delta) = deltaP + deltaQ by
      funext delta
      rfl]
  have hleft :
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
              gammaBarValues deltaP deltaQ source)) =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            |first deltaP| * |secondRoot deltaQ| *
              |third (deltaP + deltaQ)| * |fourthRoot deltaQ|)) := by
    apply congrArg Probability.avg
    funext deltaQ
    apply congrArg Probability.avg
    funext deltaP
    exact hweight deltaP deltaQ
  rw [hleft]
  have hcs := avg_add_pair_abs_mul_le_sqrt_avgs
    first secondRoot third fourthRoot
  have hsecondNonneg (deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      0 ≤ MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
        gammaBarValues 0 deltaQ source := by
    unfold MainTheorem.Eq30.secondPsiSquare
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hfourthNonneg (deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      0 ≤ Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues 0 deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (data.source.completeFourthFrequency source) ^ 2) := by
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hsecondRootSq (deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      secondRoot deltaQ ^ 2 =
        MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
          gammaBarValues 0 deltaQ source := by
    exact Real.sq_sqrt (hsecondNonneg deltaQ)
  have hfourthRootSq (deltaQ : MainTheorem.Eq30.StaticDelta data V) :
      fourthRoot deltaQ ^ 2 =
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues psiValues 0 deltaQ))
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
            (data.source.completeFourthFrequency source) ^ 2) := by
    exact Real.sq_sqrt (hfourthNonneg deltaQ)
  simp_rw [hsecondRootSq, hfourthRootSq] at hcs
  dsimp [first, secondRoot, third, fourthRoot] at hcs
  exact hcs

end Grassmann.Pseudorandom
