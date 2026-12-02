import Grassmann.BilinearForms.Phase.TopMatrixGluing
import Grassmann.BilinearForms.PhaseKernel.Restriction

/-!
# Coset-density transfer for the complete phase kernel

This file proves the complete phase-kernel theorem (Phase I in the outline of
`Grassmann.BilinearForms.MainTheorem`): if a sign function `g` on `p × q` matrices has small
rank-at-least-two Fourier tail and its derivative phases are close to a rounded phase system
`Phi`, then the complete phase kernel of `Phi` has codimension at most one
(`finrank_quotient_completePhaseKernel_le_one_of_uniformClose`).

The analytic step is a coset-density transfer: if a restricted phase is trivial on all but a
small fraction of affine base cosets, then its global squared phase distance from one is small,
and phase separation upgrades this to exact membership in the complete kernel. Combined with
the identification of restricted phases at good basepoints (Phase G) and top-tensor gluing
(Phase H), this gives the nonconstant case `ker_le_completePhaseKernel_of_activeGlobalTensor`;
the constant case `finrank_quotient_completePhaseKernel_le_one_of_degree_zero_uniformClose`
uses robust classification on binary planes. Induction on the phase degree finishes the proof.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The complete affine-restriction identification error is nonnegative at every base
coset. -/
theorem affineRestrictionPhaseIdentificationError_nonneg
    {p q d : ℕ} (f : MatrixSpace p q → ℝ) (Phi Psi : PhaseSystem p q)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) :
    0 ≤ affineRestrictionPhaseIdentificationError f Phi Psi T₀ V := by
  unfold affineRestrictionPhaseIdentificationError affineRestrictedPhaseSystemTotalError
  apply add_nonneg
  · apply Probability.avg_nonneg
    intro X
    positivity
  · apply Finset.sum_nonneg
    intro r hr
    apply Finset.sum_nonneg
    intro t ht
    exact phaseL2DistanceSq_nonneg _ _

/-- For `eta > 0`, the fraction of affine base cosets `T₀` whose affine-restriction
identification error exceeds `eta` is at most the averaged error divided by `eta` (Markov's
inequality together with finite Fubini). -/
theorem avg_bad_affineRestrictionPhaseIdentificationError_le
    {p q d : ℕ} (f : MatrixSpace p q → ℝ) (Phi Psi : PhaseSystem p q)
    (V : MatrixSpace q d) (eta : ℝ) (heta : 0 < eta) :
    Probability.avg (fun T₀ : MatrixSpace p q ↦
      if eta ≤ affineRestrictionPhaseIdentificationError f Phi Psi T₀ V then
        1
      else
        0) ≤
      (highRankTail f + selectedDirectionPhaseSystemTotalError Phi Psi V) / eta := by
  calc
    Probability.avg (fun T₀ : MatrixSpace p q ↦
        if eta ≤ affineRestrictionPhaseIdentificationError f Phi Psi T₀ V then
          1
        else
          0) ≤
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          affineRestrictionPhaseIdentificationError f Phi Psi T₀ V) / eta :=
      Probability.avg_indicator_ge_le_div_avg _
        (fun T₀ ↦ affineRestrictionPhaseIdentificationError_nonneg
          f Phi Psi T₀ V) eta heta
    _ = (highRankTail f + selectedDirectionPhaseSystemTotalError Phi Psi V) / eta := by
      rw [avg_affineRestrictionPhaseIdentificationError]

/-- Identification at a fixed basepoint (Phase G). Assume robust classification at width `d`
with parameters `eta`, `delta`. If the affine-restriction identification error at the base
coset `T₀` is below `eta`, then the restriction of `g` has rank-at-least-two Fourier tail below
`eta` and squared `L²` distance below `eta` from the restriction of the rank-at-most-one
projection of `g`, and there is a generalized cross `G` on `p × d` matrices at Hamming distance
below `delta` from the restriction of `g` such that every ruling phase of `G` is within squared
distance `32π²δ + 2(8π² + 2)η` of the restricted phase of `Psi`. -/
theorem exists_localCross_and_phaseIdentification_of_affineRestrictionError_lt
    {p q d : ℕ} {delta eta : ℝ}
    (g : MatrixSpace p q → Sign) (Psi : PhaseSystem p q)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (hrobust : ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
      highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
        ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta)
    (herror : affineRestrictionPhaseIdentificationError
      (fun T ↦ (g T : ℝ)) (signDerivativePhaseSystem g) Psi T₀ V < eta) :
    ∃ G : Cross p d,
      highRankTail (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V) < eta ∧
      Probability.avg (fun X : MatrixSpace p d ↦
        (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V X -
          affineRestriction
            (rankAtMostOneProjection (fun T ↦ (g T : ℝ))) T₀ V X) ^ 2) < eta ∧
      hammingDistance (affineRestriction g T₀ V) (fun X ↦ G X) < delta ∧
      ∀ (r : NonzeroVector p) (t : Fin d → F2),
        phaseL2DistanceSq (G.rowRulingPhase r t)
            (affineRestrictedPhaseSystem Psi T₀ V r t) <
          32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta := by
  have hphaseTotalNonneg : 0 ≤ affineRestrictedPhaseSystemTotalError
      (signDerivativePhaseSystem g) Psi T₀ V := by
    unfold affineRestrictedPhaseSystemTotalError
    exact Finset.sum_nonneg fun r hr ↦ Finset.sum_nonneg fun t ht ↦
      phaseL2DistanceSq_nonneg _ _
  have hfunctionNonneg : 0 ≤ Probability.avg (fun X : MatrixSpace p d ↦
      (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V X -
        affineRestriction
          (rankAtMostOneProjection (fun T ↦ (g T : ℝ))) T₀ V X) ^ 2) := by
    apply Probability.avg_nonneg
    intro X
    positivity
  have hprojection : Probability.avg (fun X : MatrixSpace p d ↦
      (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V X -
        affineRestriction
          (rankAtMostOneProjection (fun T ↦ (g T : ℝ))) T₀ V X) ^ 2) < eta := by
    unfold affineRestrictionPhaseIdentificationError at herror
    linarith
  have hlocalZero : highRankTail
      (affineRestriction
        (rankAtMostOneProjection (fun T ↦ (g T : ℝ))) T₀ V) = 0 :=
    highRankTail_affineRestriction_eq_zero_of_highRankTail_eq_zero
      (rankAtMostOneProjection (fun T ↦ (g T : ℝ)))
      (highRankTail_rankAtMostOneProjection_eq_zero (fun T ↦ (g T : ℝ))) T₀ V
  have htail : highRankTail
      (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V) < eta := by
    apply lt_of_le_of_lt
      (highRankTail_le_avg_sq_sub_of_highRankTail_eq_zero
        (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V)
        (affineRestriction
          (rankAtMostOneProjection (fun T ↦ (g T : ℝ))) T₀ V) hlocalZero)
    exact hprojection
  have hphaseModel : ∀ (r : NonzeroVector p) (t : Fin d → F2),
      phaseL2DistanceSq
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V r t)
          (affineRestrictedPhaseSystem Psi T₀ V r t) < eta := by
    intro r t
    apply lt_of_le_of_lt _ herror
    unfold affineRestrictionPhaseIdentificationError affineRestrictedPhaseSystemTotalError
    apply le_trans
      (Finset.single_le_sum
        (fun t' ht' ↦ phaseL2DistanceSq_nonneg
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V r t')
          (affineRestrictedPhaseSystem Psi T₀ V r t'))
        (Finset.mem_univ t))
    apply le_trans
      (Finset.single_le_sum
        (fun r' hr' ↦ Finset.sum_nonneg fun t' ht' ↦
          phaseL2DistanceSq_nonneg
            (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V r' t')
            (affineRestrictedPhaseSystem Psi T₀ V r' t'))
        (Finset.mem_univ r))
    exact le_add_of_nonneg_left hfunctionNonneg
  obtain ⟨G, hcross⟩ := exists_cross_close_of_transpose_inductionHypothesis
    hrobust (affineRestriction g T₀ V) htail
  refine ⟨G, htail, hprojection, hcross, ?_⟩
  intro r t
  have hlocalCross :=
    G.phaseL2DistanceSq_rowRulingPhase_le_hammingDistance
      (affineRestriction g T₀ V) r t
  have hlocalCrossStrict :
      phaseL2DistanceSq (G.rowRulingPhase r t)
          (signDerivativePhaseSystem (affineRestriction g T₀ V) r t) <
        16 * Real.pi ^ 2 * delta := by
    rw [phaseL2DistanceSq_comm]
    apply lt_of_le_of_lt hlocalCross
    exact mul_lt_mul_of_pos_left hcross (by positivity)
  have htriangle := phaseL2DistanceSq_le_two_add_two
    (G.rowRulingPhase r t)
    (signDerivativePhaseSystem (affineRestriction g T₀ V) r t)
    (affineRestrictedPhaseSystem Psi T₀ V r t)
  have htruePhaseBound := phaseL2DistanceSq_restrictedSign_to_affinePhaseSystem_le
    g Psi T₀ V r t
  have hprojectionScaled :
      8 * Real.pi ^ 2 * Probability.avg (fun X : MatrixSpace p d ↦
        (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V X -
          affineRestriction
            (rankAtMostOneProjection (fun T ↦ (g T : ℝ))) T₀ V X) ^ 2) <
        8 * Real.pi ^ 2 * eta := by
    exact mul_lt_mul_of_pos_left hprojection (by positivity)
  have hphaseScaled :
      2 * phaseL2DistanceSq
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V r t)
          (affineRestrictedPhaseSystem Psi T₀ V r t) < 2 * eta := by
    exact mul_lt_mul_of_pos_left (hphaseModel r t) (by norm_num)
  have htruePhase :
      phaseL2DistanceSq
          (signDerivativePhaseSystem (affineRestriction g T₀ V) r t)
          (affineRestrictedPhaseSystem Psi T₀ V r t) <
        (8 * Real.pi ^ 2 + 2) * eta := by
    apply lt_of_le_of_lt htruePhaseBound
    nlinarith
  nlinarith

/-- Alignment of the local root with the global root (Phase I). Let `G` be a generalized cross
whose ruling phases are close to the restriction of `Phi` at the coset `T₀ + X Vᵀ`, and suppose
that the top tensor of some ruling phase of `Phi` is `c • v^(k+1)` with `c ≠ 0` and `v ∘ Vᵀ ≠ 0`.
Then the local root of `G` is the pullback `v ∘ Vᵀ` of `v`, so every restricted rounded phase
is identically one in each direction `a` with `v (V a) = 0`. -/
theorem affineRestrictedPhaseSystem_eq_one_of_active_globalTensor
    {p q d k : ℕ} (hk : 0 < k) (G : Cross p d) (Phi : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Phi a t T = 1)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (hseparate : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Phi T₀ V r t)
          (G.rowRulingPhase r t) < phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Phi T₀ V r t)
          (G.rowRulingPhase r t) < 2)
    (v : (Fin q → F2) →ₗ[F2] F2) (c : F2) (hc : c ≠ 0)
    (r₀ : NonzeroVector p)
    (hglobal : phaseCocycleTopTensor hk (Phi r₀) (hcocycle r₀) (hdegree r₀) =
      c • linearPurePower (k + 1) v)
    (hpullback : v.comp (rowMulTransposeLinearMap V) ≠ 0) :
    ∀ a, v (rowMulTranspose V a) = 0 → ∀ r z,
      affineRestrictedPhaseSystem Phi T₀ V r a z = 1 := by
  obtain ⟨localVector, hmodelKernel, _hcrossKernel, htensor⟩ :=
    G.restrictedPhaseKernel_and_cocycleTopTensor_of_close
      hk Phi hdegree hzero hcocycle hflat T₀ V hseparate htwo
  have hroot : dotFunctional localVector =
      v.comp (rowMulTransposeLinearMap V) := by
    apply localRoot_eq_comp_of_active_purePowerRestriction
      (Nat.succ_pos k)
      (phaseCocycleTopTensor hk (Phi r₀) (hcocycle r₀) (hdegree r₀))
      v c hc (rowMulTransposeLinearMap V) (dotFunctional localVector)
      hglobal (htensor r₀) hpullback
  intro a ha r z
  apply hmodelKernel a
  · rw [hroot]
    exact ha

/-- Version of `affineRestrictedPhaseSystem_eq_one_of_active_globalTensor` for a base coset `T₀`
whose identification error is below `eta`: the local cross is supplied by
`exists_localCross_and_phaseIdentification_of_affineRestrictionError_lt`, and the restricted
rounded phases are identically one in every direction `a` with `v (V a) = 0`. -/
theorem affineRestrictedPhaseSystem_eq_one_of_error_lt_and_active_globalTensor
    {p q d k : ℕ} {delta eta : ℝ} (hk : 0 < k)
    (g : MatrixSpace p q → Sign) (Phi : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Phi a t T = 1)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (hrobust : ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
      highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
        ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta)
    (herror : affineRestrictionPhaseIdentificationError
      (fun T ↦ (g T : ℝ)) (signDerivativePhaseSystem g) Phi T₀ V < eta)
    (hseparate :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) <
        phaseSeparationThresholdSq (k - 1))
    (htwo :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) < 2)
    (v : (Fin q → F2) →ₗ[F2] F2) (c : F2) (hc : c ≠ 0)
    (r₀ : NonzeroVector p)
    (hglobal : phaseCocycleTopTensor hk (Phi r₀) (hcocycle r₀) (hdegree r₀) =
      c • linearPurePower (k + 1) v)
    (hpullback : v.comp (rowMulTransposeLinearMap V) ≠ 0) :
    ∀ a, v (rowMulTranspose V a) = 0 → ∀ r z,
      affineRestrictedPhaseSystem Phi T₀ V r a z = 1 := by
  obtain ⟨G, _htail, _hprojection, _hcross, hphase⟩ :=
    exists_localCross_and_phaseIdentification_of_affineRestrictionError_lt
      g Phi T₀ V hrobust herror
  have hseparateLocal : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Phi T₀ V r t)
          (G.rowRulingPhase r t) < phaseSeparationThresholdSq (k - 1) := by
    intro r t
    rw [phaseL2DistanceSq_comm]
    nlinarith [hphase r t]
  have htwoLocal : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Phi T₀ V r t)
          (G.rowRulingPhase r t) < 2 := by
    intro r t
    rw [phaseL2DistanceSq_comm]
    nlinarith [hphase r t]
  exact affineRestrictedPhaseSystem_eq_one_of_active_globalTensor
    hk G Phi hdegree hzero hcocycle hflat T₀ V hseparateLocal htwoLocal
      v c hc r₀ hglobal hpullback

/-- The squared distance between two circle-valued functions is at most four. -/
theorem phaseL2DistanceSq_le_four
    {alpha : Type*} [Fintype alpha] [Nonempty alpha] (phi psi : alpha → Circle) :
    phaseL2DistanceSq phi psi ≤ 4 := by
  unfold phaseL2DistanceSq
  calc
    Probability.avg (fun x ↦ ‖(phi x : ℂ) - (psi x : ℂ)‖ ^ 2) ≤
        Probability.avg (fun _x : alpha ↦ 4) := by
      apply Probability.avg_le_avg
      intro x
      have hnorm : ‖(phi x : ℂ) - (psi x : ℂ)‖ ≤ 2 := by
        calc
          ‖(phi x : ℂ) - (psi x : ℂ)‖ ≤
              ‖(phi x : ℂ)‖ + ‖(psi x : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by norm_num [Circle.norm_coe]
      nlinarith [norm_nonneg ((phi x : ℂ) - (psi x : ℂ))]
    _ = 4 := Probability.avg_const 4

/-- Averaging the distance of an affine-restricted phase from one recovers its global
distance from one in the selected translation direction. -/
theorem avg_phaseL2DistanceSq_affineRestrictedPhaseSystem_one
    {p q d : ℕ} (Phi : PhaseSystem p q) (V : MatrixSpace q d)
    (r : NonzeroVector p) (t : Fin d → F2) :
    Probability.avg (fun T₀ : MatrixSpace p q ↦
      phaseL2DistanceSq (affineRestrictedPhaseSystem Phi T₀ V r t) (fun _ ↦ 1)) =
      phaseL2DistanceSq (Phi r (rowMulTranspose V t)) (fun _ ↦ 1) := by
  let One : PhaseSystem p q := fun _r _t _z ↦ 1
  have havg := avg_phaseL2DistanceSq_affineRestrictedPhaseSystem Phi One V r t
  have hOneRestricted (T₀ : MatrixSpace p q) :
      affineRestrictedPhaseSystem One T₀ V r t = fun _ ↦ 1 := by
    funext z
    rfl
  calc
    Probability.avg (fun T₀ : MatrixSpace p q ↦
        phaseL2DistanceSq (affineRestrictedPhaseSystem Phi T₀ V r t) (fun _ ↦ 1)) =
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          phaseL2DistanceSq (affineRestrictedPhaseSystem Phi T₀ V r t)
            (affineRestrictedPhaseSystem One T₀ V r t)) := by
      apply congrArg Probability.avg
      funext T₀
      rw [hOneRestricted]
    _ = phaseL2DistanceSq (Phi r (rowMulTranspose V t))
          (One r (rowMulTranspose V t)) := havg
    _ = phaseL2DistanceSq (Phi r (rowMulTranspose V t)) (fun _ ↦ 1) := rfl

/-- If an affine-restricted phase is identically one off a set of bad base cosets, its global
squared distance from one is at most four times the density of that bad set. -/
theorem phaseL2DistanceSq_le_four_mul_badCosetDensity
    {p q d : ℕ} (Phi : PhaseSystem p q) (V : MatrixSpace q d)
    (r : NonzeroVector p) (t : Fin d → F2) (bad : Finset (MatrixSpace p q))
    (hgood : ∀ T₀, T₀ ∉ bad →
      affineRestrictedPhaseSystem Phi T₀ V r t = fun _ ↦ 1) :
    phaseL2DistanceSq (Phi r (rowMulTranspose V t)) (fun _ ↦ 1) ≤
      4 * Probability.avg (fun T₀ : MatrixSpace p q ↦ if T₀ ∈ bad then 1 else 0) := by
  rw [← avg_phaseL2DistanceSq_affineRestrictedPhaseSystem_one Phi V r t]
  calc
    Probability.avg (fun T₀ : MatrixSpace p q ↦
        phaseL2DistanceSq (affineRestrictedPhaseSystem Phi T₀ V r t) (fun _ ↦ 1)) ≤
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          4 * if T₀ ∈ bad then 1 else 0) := by
      apply Probability.avg_le_avg
      intro T₀
      by_cases hT₀ : T₀ ∈ bad
      · simp only [ite_eq_left hT₀, mul_one]
        exact phaseL2DistanceSq_le_four _ _
      · rw [hgood T₀ hT₀]
        simp [hT₀]
    _ = 4 * Probability.avg (fun T₀ : MatrixSpace p q ↦
        if T₀ ∈ bad then 1 else 0) := Probability.avg_mul_left 4 _

/-- Coset-density upgrade (Phase I). If, for every ruling `r`, the restricted phase in direction
`a` is identically one at all base cosets outside a set of density below
`phaseSeparationThresholdSq k / 4`, then `V a` belongs to the complete phase kernel. -/
theorem mem_completePhaseKernel_of_affineRestricted_eq_one_off_bad
    {p q d k : ℕ} (Phi : PhaseSystem p q)
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Phi r t))
    (V : MatrixSpace q d) (a : Fin d → F2)
    (bad : NonzeroVector p → Finset (MatrixSpace p q))
    (hbad : ∀ r, Probability.avg (fun T₀ : MatrixSpace p q ↦
      if T₀ ∈ bad r then 1 else 0) < phaseSeparationThresholdSq k / 4)
    (hgood : ∀ r T₀, T₀ ∉ bad r →
      affineRestrictedPhaseSystem Phi T₀ V r a = fun _ ↦ 1) :
    rowMulTranspose V a ∈ completePhaseKernel Phi hzero hcocycle := by
  apply mem_completePhaseKernel_of_phaseSeparation k Phi hzero hcocycle
    (rowMulTranspose V a) (fun r ↦ hdegree r (rowMulTranspose V a))
  intro r
  have hdistance := phaseL2DistanceSq_le_four_mul_badCosetDensity
    Phi V r a (bad r) (hgood r)
  have hdensity := hbad r
  nlinarith [phaseSeparationThresholdSq_pos k]

/-- Hyperplane transfer along one restriction matrix `V` (Phase I). If the top tensor of some
ruling phase is `c • v^(k+1)` with `c ≠ 0` and the global identification error is small, then
`V a` lies in the complete phase kernel for every `a` with `v (V a) = 0`: the bad cosets are
sparse, every good coset is trivial in such directions, and
`mem_completePhaseKernel_of_affineRestricted_eq_one_off_bad` applies. -/
theorem mem_completePhaseKernel_of_activeGlobalTensor_and_smallError
    {p q d k : ℕ} {delta eta : ℝ} (hk : 0 < k)
    (g : MatrixSpace p q → Sign) (Phi : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Phi a t T = 1)
    (V : MatrixSpace q d) (a : Fin d → F2)
    (hrobust : ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
      highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
        ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta)
    (heta : 0 < eta)
    (hsmall :
      (highRankTail (fun T ↦ (g T : ℝ)) +
        selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Phi V) / eta <
          phaseSeparationThresholdSq k / 4)
    (hseparate :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) <
        phaseSeparationThresholdSq (k - 1))
    (htwo :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) < 2)
    (v : (Fin q → F2) →ₗ[F2] F2) (c : F2) (hc : c ≠ 0)
    (r₀ : NonzeroVector p)
    (hglobal : phaseCocycleTopTensor hk (Phi r₀) (hcocycle r₀) (hdegree r₀) =
      c • linearPurePower (k + 1) v)
    (hpullback : v.comp (rowMulTransposeLinearMap V) ≠ 0)
    (ha : v (rowMulTranspose V a) = 0) :
    rowMulTranspose V a ∈ completePhaseKernel Phi hzero hcocycle := by
  let badBase : Finset (MatrixSpace p q) := Finset.univ.filter fun T₀ ↦
    eta ≤ affineRestrictionPhaseIdentificationError
      (fun T ↦ (g T : ℝ)) (signDerivativePhaseSystem g) Phi T₀ V
  let bad : NonzeroVector p → Finset (MatrixSpace p q) := fun _r ↦ badBase
  apply mem_completePhaseKernel_of_affineRestricted_eq_one_off_bad
    Phi hzero hcocycle hdegree V a bad
  · intro r
    have hmarkov := avg_bad_affineRestrictionPhaseIdentificationError_le
      (fun T ↦ (g T : ℝ)) (signDerivativePhaseSystem g) Phi V eta heta
    apply lt_of_le_of_lt _ hsmall
    simpa [bad, badBase] using hmarkov
  · intro r T₀ hT₀
    have herror : affineRestrictionPhaseIdentificationError
        (fun T ↦ (g T : ℝ)) (signDerivativePhaseSystem g) Phi T₀ V < eta := by
      have hnot : ¬eta ≤ affineRestrictionPhaseIdentificationError
          (fun T ↦ (g T : ℝ)) (signDerivativePhaseSystem g) Phi T₀ V := by
        simpa [bad, badBase] using hT₀
      exact lt_of_not_ge hnot
    funext z
    exact affineRestrictedPhaseSystem_eq_one_of_error_lt_and_active_globalTensor
      hk g Phi hdegree hzero hcocycle hflat T₀ V hrobust herror hseparate htwo
        v c hc r₀ hglobal hpullback a ha r z

/-- Nonconstant case of the complete phase-kernel theorem. If the top tensor of some ruling phase
is `c • v^(k+1)` with `v ≠ 0` and `c ≠ 0`, then `ker v` lies in the complete phase kernel. Each
`t ∈ ker v` is handled by a restriction to two columns, one spanning `t` and one transverse to
`ker v`, followed by the coset-density upgrade. -/
theorem ker_le_completePhaseKernel_of_activeGlobalTensor
    {p q k : ℕ} {delta eta rho : ℝ} (hk : 0 < k)
    (g : MatrixSpace p q → Sign) (Phi : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Phi a t T = 1)
    (hrobust : ∀ (r : ℕ) (f : MatrixSpace 2 r → Sign),
      highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
        ∃ G : Cross 2 r, hammingDistance f (fun T ↦ G T) < delta)
    (hclose : ∀ r t,
      phaseL2DistanceSq (signDerivativePhaseSystem g r t) (Phi r t) ≤ rho)
    (heta : 0 < eta)
    (hsmall :
      (highRankTail (fun T ↦ (g T : ℝ)) +
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin 2 → F2) : ℝ) * rho) / eta <
            phaseSeparationThresholdSq k / 4)
    (hseparate :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) <
        phaseSeparationThresholdSq (k - 1))
    (htwo :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) < 2)
    (v : (Fin q → F2) →ₗ[F2] F2) (hv : v ≠ 0) (c : F2) (hc : c ≠ 0)
    (r₀ : NonzeroVector p)
    (hglobal : phaseCocycleTopTensor hk (Phi r₀) (hcocycle r₀) (hdegree r₀) =
      c • linearPurePower (k + 1) v) :
    LinearMap.ker v ≤ completePhaseKernel Phi hzero hcocycle := by
  intro t ht
  obtain ⟨s, hs⟩ := exists_binaryFunctional_eq_one_of_ne_zero v hv
  let V : MatrixSpace q 2 := twoDirectionMatrix t s
  let a : Fin 2 → F2 := fun i ↦ if i = 0 then 1 else 0
  let b : Fin 2 → F2 := fun i ↦ if i = 1 then 1 else 0
  have hVa : rowMulTranspose V a = t := by
    rw [rowMulTranspose_twoDirectionMatrix]
    simp [a]
  have hpullback : v.comp (rowMulTransposeLinearMap V) ≠ 0 := by
    intro hzeroMap
    have hb : (v.comp (rowMulTransposeLinearMap V)) b = 0 := by
      rw [hzeroMap]
      rfl
    change v (rowMulTranspose V b) = 0 at hb
    rw [rowMulTranspose_twoDirectionMatrix] at hb
    simp [b, hs] at hb
  have hselected := selectedDirectionPhaseSystemTotalError_le_of_uniform
    (signDerivativePhaseSystem g) Phi V rho hclose
  have hsum : highRankTail (fun T ↦ (g T : ℝ)) +
        selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Phi V ≤
      highRankTail (fun T ↦ (g T : ℝ)) +
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin 2 → F2) : ℝ) * rho :=
    add_le_add_right hselected _
  have hsmallV :
      (highRankTail (fun T ↦ (g T : ℝ)) +
        selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Phi V) / eta <
          phaseSeparationThresholdSq k / 4 := by
    exact (div_le_div_of_nonneg_right hsum (le_of_lt heta)).trans_lt hsmall
  rw [← hVa]
  apply mem_completePhaseKernel_of_activeGlobalTensor_and_smallError
    hk g Phi hdegree hzero hcocycle hflat V a hrobust heta hsmallV hseparate htwo
      v c hc r₀ hglobal hpullback
  rw [hVa]
  exact ht

/-- Dichotomy between Phases H and I. Under the smallness hypotheses, either every ruling phase
has degree at most `k - 1`, or there is a nonzero functional `v` such that every top tensor is a
multiple of `v^(k+1)` and `ker v` lies in the complete phase kernel. -/
theorem phaseKernelDichotomy_of_uniformClose
    {p q k : ℕ} {delta eta rho : ℝ} (hk : 0 < k)
    (g : MatrixSpace p q → Sign) (Phi : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Phi a t T = 1)
    (hrobust : ∀ d : ℕ, d ≤ max (k + 1) 2 →
      ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
        highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
          ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta)
    (hclose : ∀ r t,
      phaseL2DistanceSq (signDerivativePhaseSystem g r t) (Phi r t) ≤ rho)
    (hrho : 0 ≤ rho) (heta : 0 < eta)
    (hgluingSmall : highRankTail (fun T ↦ (g T : ℝ)) +
      (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin (max (k + 1) 2) → F2) : ℝ) * rho < eta)
    (hcosetSmall :
      (highRankTail (fun T ↦ (g T : ℝ)) +
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin 2 → F2) : ℝ) * rho) / eta <
            phaseSeparationThresholdSq k / 4)
    (hseparate :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) <
        phaseSeparationThresholdSq (k - 1))
    (htwo :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) < 2) :
    (∀ r t, PhaseDegreeAtMost (k - 1) (Phi r t)) ∨
      ∃ v : (Fin q → F2) →ₗ[F2] F2, v ≠ 0 ∧ ∃ c : NonzeroVector p → F2,
        (∀ r, phaseCocycleTopTensor hk (Phi r) (hcocycle r) (hdegree r) =
          c r • linearPurePower (k + 1) v) ∧
        LinearMap.ker v ≤ completePhaseKernel Phi hzero hcocycle ∧
        Module.finrank F2
          ((Fin q → F2) ⧸ completePhaseKernel Phi hzero hcocycle) ≤ 1 ∧
        (∀ r, c r ≠ 0 → ∀ t,
          PhaseDegreeAtMost (k - 1) (Phi r t) ↔ v t = 0) ∧
        ∃ r, c r ≠ 0 := by
  rcases phaseCocycleTopTensorGluing_of_uniformClose
      hk g Phi hdegree hcocycle hflat hrobust hclose hrho hgluingSmall hseparate htwo with
    hdrop | ⟨v, hv, c, hbundle, hdegreeKernel, hactive⟩
  · exact Or.inl hdrop
  · right
    obtain ⟨r₀, hr₀⟩ := hactive
    have hkernel : LinearMap.ker v ≤ completePhaseKernel Phi hzero hcocycle :=
      ker_le_completePhaseKernel_of_activeGlobalTensor
        hk g Phi hdegree hzero hcocycle hflat
          (hrobust 2 (Nat.le_max_right (k + 1) 2)) hclose heta hcosetSmall
            hseparate htwo v hv (c r₀) hr₀ r₀ (hbundle r₀)
    have hcodimension : Module.finrank F2
        ((Fin q → F2) ⧸ completePhaseKernel Phi hzero hcocycle) ≤ 1 :=
      finrank_quotient_le_one_of_ker_le_binaryFunctional
        (completePhaseKernel Phi hzero hcocycle) v hkernel
    exact ⟨v, hv, c, hbundle, hkernel, hcodimension,
      hdegreeKernel, ⟨r₀, hr₀⟩⟩

/-- Every exact generalized cross on a two-dimensional column space has a nonzero direction
in its complete row-ruling phase kernel. -/
theorem Cross.exists_ne_zero_mem_completeRowRulingPhaseKernel_two
    {p : ℕ} (G : Cross p 2) :
    ∃ a : Fin 2 → F2, a ≠ 0 ∧ a ∈ G.completeRowRulingPhaseKernel := by
  let K := G.completeRowRulingPhaseKernel
  have hcodimension : Module.finrank F2 ((Fin 2 → F2) ⧸ K) ≤ 1 :=
    G.finrank_quotient_completeRowRulingPhaseKernel_le_one
  by_contra hnone
  push Not at hnone
  have hK : K = ⊥ := by
    ext a
    constructor
    · intro ha
      by_contra hane
      exact hnone a hane ha
    · intro ha
      rw [ha]
      exact K.zero_mem
  have hdimension := Submodule.finrank_quotient_add_finrank K
  rw [hK] at hdimension hcodimension
  simp at hdimension hcodimension
  omega

/-- Constant case of the complete phase-kernel theorem. If every ruling phase has degree zero,
robust classification on binary planes shows that for all `x, y` some nontrivial combination
`a • x + b • y` lies in the complete phase kernel, so the kernel has codimension at most one. -/
theorem finrank_quotient_completePhaseKernel_le_one_of_degree_zero_uniformClose
    {p q : ℕ} {delta eta rho : ℝ}
    (g : MatrixSpace p q → Sign) (Phi : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost 0 (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hrobust : ∀ (r : ℕ) (f : MatrixSpace 2 r → Sign),
      highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
        ∃ G : Cross 2 r, hammingDistance f (fun T ↦ G T) < delta)
    (hclose : ∀ r t,
      phaseL2DistanceSq (signDerivativePhaseSystem g r t) (Phi r t) ≤ rho)
    (hsmall : highRankTail (fun T ↦ (g T : ℝ)) +
      (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin 2 → F2) : ℝ) * rho < eta)
    (hphaseSmall :
      32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta <
        phaseSeparationThresholdSq 0) :
    Module.finrank F2
      ((Fin q → F2) ⧸ completePhaseKernel Phi hzero hcocycle) ≤ 1 := by
  have hconstant : ∀ r t z, Phi r t z = Phi r t 0 := by
    intro r t z
    obtain ⟨c, hc⟩ := (phaseDegreeAtMost_zero_iff_const (Phi r t)).mp (hdegree r t)
    rw [congrFun hc z, congrFun hc 0]
  have hplane : ∀ x y : Fin q → F2, ∃ a b : F2,
      (a ≠ 0 ∨ b ≠ 0) ∧ ∀ r z, Phi r (a • x + b • y) z = 1 := by
    intro x y
    let V : MatrixSpace q 2 := twoDirectionMatrix x y
    have hselected := selectedDirectionPhaseSystemTotalError_le_of_uniform
      (signDerivativePhaseSystem g) Phi V rho hclose
    have hglobal : highRankTail (fun T ↦ (g T : ℝ)) +
        selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Phi V < eta := by
      apply lt_of_le_of_lt _ hsmall
      exact add_le_add_right hselected _
    obtain ⟨T₀, G, _htail, _hprojection, _hcross, hphase⟩ :=
      exists_basepoint_localCross_and_phaseIdentification_lt
        g Phi V hrobust hglobal
    obtain ⟨localDirection, hlocalDirectionNe, hlocalKernel⟩ :=
      G.exists_ne_zero_mem_completeRowRulingPhaseKernel_two
    have hglobalKernel : rowMulTranspose V localDirection ∈
        completePhaseKernel Phi hzero hcocycle := by
      apply mem_completePhaseKernel_of_phaseSeparation 0 Phi hzero hcocycle
        (rowMulTranspose V localDirection)
        (fun r ↦ hdegree r (rowMulTranspose V localDirection))
      intro r
      rw [Cross.mem_completeRowRulingPhaseKernel_iff] at hlocalKernel
      have hcrossPhase : G.rowRulingPhase r localDirection = fun _ ↦ 1 := by
        funext z
        exact hlocalKernel r z
      have hrestrictedPhase : affineRestrictedPhaseSystem Phi T₀ V r localDirection =
          fun _ ↦ Phi r (rowMulTranspose V localDirection) 0 := by
        funext z
        unfold affineRestrictedPhaseSystem pullbackPhase translatePhase
        exact hconstant r (rowMulTranspose V localDirection) _
      have hglobalPhase : Phi r (rowMulTranspose V localDirection) =
          fun _ ↦ Phi r (rowMulTranspose V localDirection) 0 := by
        funext z
        exact hconstant r (rowMulTranspose V localDirection) z
      have hlocalClose := hphase r localDirection
      rw [hcrossPhase, hrestrictedPhase] at hlocalClose
      rw [hglobalPhase, phaseL2DistanceSq_comm]
      unfold phaseL2DistanceSq at hlocalClose ⊢
      rw [Probability.avg_const] at hlocalClose ⊢
      exact hlocalClose.trans hphaseSmall
    refine ⟨localDirection 0, localDirection 1, ?_, ?_⟩
    · by_contra hboth
      push Not at hboth
      apply hlocalDirectionNe
      funext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    · intro r z
      rw [← rowMulTranspose_twoDirectionMatrix x y localDirection]
      exact hglobalKernel r z
  have hcodimension := finrank_quotient_ker_constantPhaseCocycleLinearMap_le_one
    Phi hzero hcocycle hconstant hplane
  have hkernel : LinearMap.ker
      (constantPhaseCocycleLinearMap Phi hzero hcocycle hconstant) =
        completePhaseKernel Phi hzero hcocycle := by
    ext t
    exact mem_ker_constantPhaseCocycleLinearMap_iff
      Phi hzero hcocycle hconstant t
  rw [← hkernel]
  exact hcodimension

/-- The complete phase-kernel theorem (Phase I): under the smallness hypotheses at every degree
`j ≤ k`, the complete phase kernel of `Phi` has codimension at most one. The proof is by
induction on the degree `k`. At positive degree, `phaseKernelDichotomy_of_uniformClose` either
finishes or lowers the degree of all ruling phases; at degree zero,
`finrank_quotient_completePhaseKernel_le_one_of_degree_zero_uniformClose` applies. -/
theorem finrank_quotient_completePhaseKernel_le_one_of_uniformClose
    {p q k : ℕ} {delta eta rho : ℝ}
    (g : MatrixSpace p q → Sign) (Phi : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Phi r t))
    (hzero : ∀ r z, Phi r 0 z = 1)
    (hcocycle : ∀ r s t z, Phi r (s + t) z = Phi r s (z + t) * Phi r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Phi a t T = 1)
    (hrobust : ∀ d, d ≤ max (k + 1) 2 →
      ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
        highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
          ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta)
    (hclose : ∀ r t,
      phaseL2DistanceSq (signDerivativePhaseSystem g r t) (Phi r t) ≤ rho)
    (hrho : 0 ≤ rho) (heta : 0 < eta)
    (hbaseSmall : highRankTail (fun T ↦ (g T : ℝ)) +
      (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin 2 → F2) : ℝ) * rho < eta)
    (hconstantSeparate :
      32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta <
        phaseSeparationThresholdSq 0)
    (hgluingSmall : ∀ j, 0 < j → j ≤ k →
      highRankTail (fun T ↦ (g T : ℝ)) +
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin (max (j + 1) 2) → F2) : ℝ) * rho < eta)
    (hcosetSmall : ∀ j, 0 < j → j ≤ k →
      (highRankTail (fun T ↦ (g T : ℝ)) +
        (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin 2 → F2) : ℝ) * rho) / eta <
            phaseSeparationThresholdSq j / 4)
    (hseparate : ∀ j, 0 < j → j ≤ k →
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) <
        phaseSeparationThresholdSq (j - 1))
    (htwo :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) < 2) :
    Module.finrank F2
      ((Fin q → F2) ⧸ completePhaseKernel Phi hzero hcocycle) ≤ 1 := by
  induction k with
  | zero =>
      exact finrank_quotient_completePhaseKernel_le_one_of_degree_zero_uniformClose
        g Phi hdegree hzero hcocycle
          (fun r f ↦ hrobust 2 (Nat.le_max_right 1 2) r f) hclose
          hbaseSmall hconstantSeparate
  | succ k ih =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      rcases phaseKernelDichotomy_of_uniformClose
          hk g Phi hdegree hzero hcocycle hflat
            hrobust hclose hrho heta
              (hgluingSmall (k + 1) hk (le_refl _))
              (hcosetSmall (k + 1) hk (le_refl _))
              (hseparate (k + 1) hk (le_refl _)) htwo with
        hdrop | ⟨_v, _hv, _c, _hbundle, _hkernel, hcodimension, _hrest⟩
      · apply ih hdrop
        · intro d hd
          apply hrobust d
          exact hd.trans (max_le_max (by omega) le_rfl)
        · intro j hj hjk
          exact hgluingSmall j hj (hjk.trans (Nat.le_succ k))
        · intro j hj hjk
          exact hcosetSmall j hj (hjk.trans (Nat.le_succ k))
        · intro j hj hjk
          exact hseparate j hj (hjk.trans (Nat.le_succ k))
      · exact hcodimension

end
end Grassmann.BilinearForms
