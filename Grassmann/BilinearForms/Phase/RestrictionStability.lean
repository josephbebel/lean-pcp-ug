import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Grassmann.BilinearForms.Phase.AffineRestriction
import Grassmann.BilinearForms.ConditionalRulingIdentification
import Grassmann.BilinearForms.Phase.CompatibleRounding
import Grassmann.BilinearForms.Cross.Distance
import Grassmann.BilinearForms.Phase.SystemFromTail
import Grassmann.BilinearForms.Phase.RobustBinaryFactor
import Grassmann.BilinearForms.Phase.TopDerivative
import Grassmann.BilinearForms.Cross.TransposeInduction

/-!
# Quantitative stability of restricted ruling phases

This file restricts phase systems to affine matrix families `T₀ + X Vᵀ` and proves the
estimates of Phases G and H of the robust generalized-cross theorem (the phase letters are
explained in `Grassmann.BilinearForms.MainTheorem`). Hamming closeness of two sign functions
gives squared `L²` closeness of their row-ruling derivative phases; averaging over the base
matrix `T₀` selects one basepoint at which every restricted phase is close to the restriction
of a rounded global phase system; and, combined with a nearby generalized cross on the
restriction, this forces every restricted global top tensor to be zero or one common pure power
`linearPurePower (k + 1) (dotFunctional v)`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Restrict a global phase system to the affine matrix family `T₀ + X Vᵀ`. The phase
direction is pulled back by `V`, while the phase evaluation point is also translated by the
corresponding row readout of `T₀`. -/
def affineRestrictedPhaseSystem {p q d : ℕ} (Φ : PhaseSystem p q)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) : PhaseSystem p d :=
  fun u t =>
    pullbackPhase (rowMulTransposeHom V)
      (translatePhase (rowReadout u.1 T₀) (Φ u (rowMulTranspose V t)))

/-- Normalization at the zero translation direction is preserved by affine restriction. -/
theorem affineRestrictedPhaseSystem_zero
    {p q d : ℕ} (Φ : PhaseSystem p q) (hzero : ∀ r z, Φ r 0 z = 1)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) :
    ∀ r z, affineRestrictedPhaseSystem Φ T₀ V r 0 z = 1 := by
  intro r z
  unfold affineRestrictedPhaseSystem pullbackPhase translatePhase
  have hdirection : rowMulTranspose V 0 = 0 := by
    ext j
    simp [rowMulTranspose]
  rw [hdirection, hzero]

/-- Exact flatness is preserved by affine restriction of a phase system. The restricted
flat product is the original flat product evaluated on the affine matrix family. -/
theorem phaseSystemFlatProduct_affineRestrictedPhaseSystem
    {p q d : ℕ} (Φ : PhaseSystem p q)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (a : NonzeroVector p) (t : Fin d → F2) (X : MatrixSpace p d) :
    phaseSystemFlatProduct (affineRestrictedPhaseSystem Φ T₀ V) a t X =
      phaseSystemFlatProduct Φ a (rowMulTranspose V t) (T₀ + X * V.transpose) := by
  unfold phaseSystemFlatProduct affineRestrictedPhaseSystem pullbackPhase translatePhase
  apply Finset.prod_congr rfl
  intro r hr
  rw [rowReadout_affineRestrictionPoint]
  congr 1
  change rowMulTranspose V (rowReadout r.1 X) + rowReadout r.1 T₀ =
    rowReadout r.1 T₀ + rowMulTranspose V (rowReadout r.1 X)
  exact add_comm _ _

/-- The translated cocycle law is preserved by affine restriction of a phase system. -/
theorem affineRestrictedPhaseSystem_cocycle
    {p q d : ℕ} (Φ : PhaseSystem p q)
    (hcocycle : ∀ r s t z, Φ r (s + t) z = Φ r s (z + t) * Φ r t z)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (r : NonzeroVector p) (s t z : Fin d → F2) :
    affineRestrictedPhaseSystem Φ T₀ V r (s + t) z =
      affineRestrictedPhaseSystem Φ T₀ V r s (z + t) *
        affineRestrictedPhaseSystem Φ T₀ V r t z := by
  unfold affineRestrictedPhaseSystem pullbackPhase translatePhase
  rw [rowMulTranspose_add]
  rw [hcocycle]
  congr 2
  change rowMulTranspose V z + rowReadout r.1 T₀ + rowMulTranspose V t =
    rowMulTranspose V (z + t) + rowReadout r.1 T₀
  rw [rowMulTranspose_add]
  abel

/-- The column-restriction map on row vectors, as an `F₂`-linear map. -/
def rowMulTransposeLinearMap {q d : ℕ} (V : MatrixSpace q d) :
    (Fin d → F2) →ₗ[F2] (Fin q → F2) where
  toFun := rowMulTranspose V
  map_add' := rowMulTranspose_add V
  map_smul' := by
    intro c z
    rcases f2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, show (RingHom.id F2) 0 = 0 by rfl, zero_smul]
      exact (rowMulTransposeHom V).map_zero
    · simp

@[simp] theorem rowMulTransposeLinearMap_apply {q d : ℕ} (V : MatrixSpace q d)
    (z : Fin d → F2) :
    rowMulTransposeLinearMap V z = rowMulTranspose V z := by
  rfl

/-- Affine restriction preserves the phase-degree bound, stated with the additive
instance selected by the ambient `AddCommGroup`. -/
theorem affineRestrictedPhaseSystem_degree
    {p q d k : ℕ} (Φ : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Φ r t))
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (r : NonzeroVector p) (t : Fin d → F2) :
    @PhaseDegreeAtMost (Fin d → F2)
      (inferInstance : AddCommGroup (Fin d → F2)).toAdd k
      (affineRestrictedPhaseSystem Φ T₀ V r t) := by
  have ht :=
    ((hdegree r (rowMulTranspose V t)).translate (rowReadout r.1 T₀)).pullback
      (rowMulTransposeHom V)
  unfold affineRestrictedPhaseSystem
  unfold PhaseDegreeAtMost at ht ⊢
  exact ht

/-- The `(k+1)`-linear top tensor `phaseCocycleTopTensor` of one ruling phase of the affine
restriction of `Φ`. -/
def affineRestrictedPhaseCocycleTopTensor
    {p q d k : ℕ} (hk : 0 < k) (Φ : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Φ r t))
    (hcocycle : ∀ r s t z, Φ r (s + t) z = Φ r s (z + t) * Φ r t z)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) (r : NonzeroVector p) :
    ((Fin (k + 1) → Fin d → F2) →ₘₗ[F2] F2) :=
  phaseCocycleTopTensor hk (affineRestrictedPhaseSystem Φ T₀ V r)
    (affineRestrictedPhaseSystem_cocycle Φ hcocycle T₀ V r)
    (affineRestrictedPhaseSystem_degree Φ hdegree T₀ V r)

/-- The top tensor of an affine-restricted ruling phase is the global top tensor with each of
its `k+1` slots pulled back along `rowMulTransposeLinearMap V`. -/
theorem affineRestrictedPhaseCocycleTopTensor_eq_compLinearMap
    {p q d k : ℕ} (hk : 0 < k) (Φ : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Φ r t))
    (hcocycle : ∀ r s t z, Φ r (s + t) z = Φ r s (z + t) * Φ r t z)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) (r : NonzeroVector p) :
    affineRestrictedPhaseCocycleTopTensor hk Φ hdegree hcocycle T₀ V r =
      (phaseCocycleTopTensor hk (Φ r) (hcocycle r) (hdegree r)).compLinearMap
        (fun _ ↦ rowMulTransposeLinearMap V) := by
  ext directions
  rw [MultilinearMap.compLinearMap_apply]
  unfold affineRestrictedPhaseCocycleTopTensor
  rw [phaseCocycleTopTensor_apply, phaseCocycleTopTensor_apply]
  let t := directions 0
  let a := rowReadout r.1 T₀
  let L := rowMulTransposeLinearMap V
  have hpull := topDerivativeMultilinear_pullback hk L
    (translatePhase a (Φ r (rowMulTranspose V t)))
    ((hdegree r (rowMulTranspose V t)).translate a)
  have htranslate := topDerivativeMultilinear_translate hk
    (Φ r (rowMulTranspose V t)) (hdegree r (rowMulTranspose V t)) a
  change topDerivativeMultilinear hk
      (pullbackPhase L.toAddMonoidHom
        (translatePhase a (Φ r (rowMulTranspose V t)))) _ (Fin.tail directions) =
    topDerivativeMultilinear hk (Φ r (L t)) (hdegree r (L t))
      (fun i ↦ L (Fin.tail directions i))
  rw [MultilinearMap.congr_fun hpull (Fin.tail directions)]
  rw [MultilinearMap.compLinearMap_apply]
  rw [MultilinearMap.congr_fun htranslate
    (fun i ↦ L (Fin.tail directions i))]
  rfl

/-- Averaging one affine-restricted phase-model error over the base matrix recovers exactly
the corresponding global phase-model error. -/
theorem avg_phaseL2DistanceSq_affineRestrictedPhaseSystem
    {p q d : ℕ} (Φ Ψ : PhaseSystem p q) (V : MatrixSpace q d)
    (u : NonzeroVector p) (t : Fin d → F2) :
    Probability.avg (fun T₀ : MatrixSpace p q =>
      phaseL2DistanceSq
        (affineRestrictedPhaseSystem Φ T₀ V u t)
        (affineRestrictedPhaseSystem Ψ T₀ V u t)) =
      phaseL2DistanceSq (Φ u (rowMulTranspose V t))
        (Ψ u (rowMulTranspose V t)) := by
  let error : (Fin q → F2) → ℝ := fun z =>
    ‖(Φ u (rowMulTranspose V t) z : ℂ) -
      (Ψ u (rowMulTranspose V t) z : ℂ)‖ ^ 2
  unfold phaseL2DistanceSq affineRestrictedPhaseSystem pullbackPhase translatePhase
  change Probability.avg (fun T₀ : MatrixSpace p q =>
      Probability.avg (fun z : Fin d → F2 =>
        error (rowMulTranspose V z + rowReadout u.1 T₀))) =
    Probability.avg error
  rw [Probability.avg_avg_comm]
  calc
    Probability.avg (fun z : Fin d → F2 =>
        Probability.avg (fun T₀ : MatrixSpace p q =>
          error (rowMulTranspose V z + rowReadout u.1 T₀))) =
        Probability.avg (fun _z : Fin d → F2 => Probability.avg error) := by
      apply Probability.avg_eq_of_const
      intro z
      calc
        Probability.avg (fun T₀ : MatrixSpace p q =>
            error (rowMulTranspose V z + rowReadout u.1 T₀)) =
            Probability.avg (fun a : Fin q → F2 => error (rowMulTranspose V z + a)) := by
          exact avg_comp_nonzeroRowReadout u
            (fun a => error (rowMulTranspose V z + a))
        _ = Probability.avg error := by
          simpa [Equiv.vaddConst, add_comm] using
            (Probability.avg_equiv (Equiv.vaddConst (rowMulTranspose V z)) error)
    _ = Probability.avg error := Probability.avg_const _

/-- The affine restriction of the derivative system `signDerivativePhaseSystem g` is exactly
the derivative system of the restricted function `affineRestriction g T₀ V`. -/
theorem affineRestrictedPhaseSystem_signDerivativePhaseSystem
    {p q d : ℕ} (g : MatrixSpace p q → Sign)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (u : NonzeroVector p) (t : Fin d → F2) :
    affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t =
      derivativeUnitPhase
        (rowRulingMarginal
          (affineRestriction
            (rankAtMostOneProjection (fun T => (g T : ℝ))) T₀ V) u) t := by
  exact (derivativeUnitPhase_rowRulingMarginal_affineRestriction
    (fun T => (g T : ℝ)) T₀ V u t).symm

/-- Total error of all phase directions needed on one affine restriction. -/
def affineRestrictedPhaseSystemTotalError {p q d : ℕ}
    (Φ Ψ : PhaseSystem p q) (T₀ : MatrixSpace p q) (V : MatrixSpace q d) : ℝ :=
  ∑ u : NonzeroVector p, ∑ t : Fin d → F2,
    phaseL2DistanceSq
      (affineRestrictedPhaseSystem Φ T₀ V u t)
      (affineRestrictedPhaseSystem Ψ T₀ V u t)

/-- Global phase error over exactly the derivative directions selected by `V`. -/
def selectedDirectionPhaseSystemTotalError {p q d : ℕ}
    (Φ Ψ : PhaseSystem p q) (V : MatrixSpace q d) : ℝ :=
  ∑ u : NonzeroVector p, ∑ t : Fin d → F2,
    phaseL2DistanceSq (Φ u (rowMulTranspose V t))
      (Ψ u (rowMulTranspose V t))

/-- Finite Fubini for the complete restricted phase family: the average total restricted
error is exactly the total global error in the selected derivative directions. -/
theorem avg_affineRestrictedPhaseSystemTotalError {p q d : ℕ}
    (Φ Ψ : PhaseSystem p q) (V : MatrixSpace q d) :
    Probability.avg (fun T₀ : MatrixSpace p q =>
      affineRestrictedPhaseSystemTotalError Φ Ψ T₀ V) =
      selectedDirectionPhaseSystemTotalError Φ Ψ V := by
  unfold affineRestrictedPhaseSystemTotalError selectedDirectionPhaseSystemTotalError
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  exact avg_phaseL2DistanceSq_affineRestrictedPhaseSystem Φ Ψ V u t

/-- Simultaneous basepoint selection (Phase G). If the total global model error in all
selected local directions is below `ε`, some affine base matrix makes every restricted
phase-model error individually smaller than `ε`. -/
theorem exists_basepoint_all_affineRestrictedPhaseSystem_lt
    {p q d : ℕ} (Φ Ψ : PhaseSystem p q) (V : MatrixSpace q d) (ε : ℝ)
    (hglobal : selectedDirectionPhaseSystemTotalError Φ Ψ V < ε) :
    ∃ T₀ : MatrixSpace p q, ∀ (u : NonzeroVector p) (t : Fin d → F2),
      phaseL2DistanceSq
          (affineRestrictedPhaseSystem Φ T₀ V u t)
          (affineRestrictedPhaseSystem Ψ T₀ V u t) < ε := by
  have hexists : ∃ T₀ : MatrixSpace p q,
      affineRestrictedPhaseSystemTotalError Φ Ψ T₀ V < ε := by
    by_contra hnone
    push Not at hnone
    have hlower : ε ≤ Probability.avg (fun T₀ : MatrixSpace p q =>
        affineRestrictedPhaseSystemTotalError Φ Ψ T₀ V) := by
      rw [← Probability.avg_const (α := MatrixSpace p q) ε]
      apply Probability.avg_le_avg
      exact hnone
    rw [avg_affineRestrictedPhaseSystemTotalError] at hlower
    exact (not_lt_of_ge hlower) hglobal
  obtain ⟨T₀, hT₀⟩ := hexists
  refine ⟨T₀, ?_⟩
  intro u t
  apply lt_of_le_of_lt _ hT₀
  unfold affineRestrictedPhaseSystemTotalError
  apply le_trans
    (Finset.single_le_sum
      (fun t' ht' => phaseL2DistanceSq_nonneg
        (affineRestrictedPhaseSystem Φ T₀ V u t')
        (affineRestrictedPhaseSystem Ψ T₀ V u t'))
      (Finset.mem_univ t))
  exact Finset.single_le_sum
    (fun u' hu' => Finset.sum_nonneg fun t' ht' =>
      phaseL2DistanceSq_nonneg
        (affineRestrictedPhaseSystem Φ T₀ V u' t')
        (affineRestrictedPhaseSystem Ψ T₀ V u' t'))
    (Finset.mem_univ u)

/-- A uniform global phase-model error bounds the total error in all derivative directions
selected by one `d`-dimensional restriction. -/
theorem selectedDirectionPhaseSystemTotalError_le_of_uniform
    {p q d : ℕ} (Φ Ψ : PhaseSystem p q) (V : MatrixSpace q d) (ρ : ℝ)
    (hclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) ≤ ρ) :
    selectedDirectionPhaseSystemTotalError Φ Ψ V ≤
      (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin d → F2) : ℝ) * ρ := by
  unfold selectedDirectionPhaseSystemTotalError
  calc
    (∑ u : NonzeroVector p, ∑ t : Fin d → F2,
        phaseL2DistanceSq (Φ u (rowMulTranspose V t))
          (Ψ u (rowMulTranspose V t))) ≤
        ∑ _u : NonzeroVector p, ∑ _t : Fin d → F2, ρ := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro t ht
      exact hclose u (rowMulTranspose V t)
    _ = (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin d → F2) : ℝ) * ρ := by
      simp [nsmul_eq_mul]
      ring

/-- Simultaneous basepoint selection (Phase G) from a uniform global phase-model bound `ρ`,
when `#(nonzero rows) · 2^d · ρ < ε`. -/
theorem exists_basepoint_all_affineRestrictedPhaseSystem_lt_of_uniform
    {p q d : ℕ} (Φ Ψ : PhaseSystem p q) (V : MatrixSpace q d)
    (ρ ε : ℝ) (hclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) ≤ ρ)
    (hsmall : (Fintype.card (NonzeroVector p) : ℝ) *
      (Fintype.card (Fin d → F2) : ℝ) * ρ < ε) :
    ∃ T₀ : MatrixSpace p q, ∀ (u : NonzeroVector p) (t : Fin d → F2),
      phaseL2DistanceSq
          (affineRestrictedPhaseSystem Φ T₀ V u t)
          (affineRestrictedPhaseSystem Ψ T₀ V u t) < ε := by
  apply exists_basepoint_all_affineRestrictedPhaseSystem_lt Φ Ψ V ε
  exact (selectedDirectionPhaseSystemTotalError_le_of_uniform Φ Ψ V ρ hclose).trans_lt
    hsmall

/-- The identification error at one affine basepoint: the restricted function-to-projection
squared error plus all restricted phase-model errors. -/
def affineRestrictionPhaseIdentificationError {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (Φ Ψ : PhaseSystem p q)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) : ℝ :=
  Probability.avg (fun X : MatrixSpace p d =>
    (affineRestriction f T₀ V X -
      affineRestriction (rankAtMostOneProjection f) T₀ V X) ^ 2) +
    affineRestrictedPhaseSystemTotalError Φ Ψ T₀ V

/-- The average complete identification error is exactly the global high-rank tail plus
the total global rounded-phase error in the selected derivative directions. -/
theorem avg_affineRestrictionPhaseIdentificationError {p q d : ℕ}
    (f : MatrixSpace p q → ℝ) (Φ Ψ : PhaseSystem p q) (V : MatrixSpace q d) :
    Probability.avg (fun T₀ : MatrixSpace p q =>
      affineRestrictionPhaseIdentificationError f Φ Ψ T₀ V) =
      highRankTail f + selectedDirectionPhaseSystemTotalError Φ Ψ V := by
  unfold affineRestrictionPhaseIdentificationError
  rw [Probability.avg_add, avg_affineRestriction_sq_error,
    avg_affineRestrictedPhaseSystemTotalError,
    avg_sq_sub_rankAtMostOneProjection_eq_highRankTail]

/-- Basepoint selection for the identification error. If the high-rank tail of `f` plus the
selected-direction phase error is below `ε`, some base matrix `T₀` makes the restricted
high-rank tail, the restricted projection error, and every restricted phase-model error all
smaller than `ε`. -/
theorem exists_basepoint_phaseRestrictionIdentification_lt
    {p q d : ℕ} (f : MatrixSpace p q → ℝ) (Φ Ψ : PhaseSystem p q)
    (V : MatrixSpace q d) (ε : ℝ)
    (hglobal : highRankTail f + selectedDirectionPhaseSystemTotalError Φ Ψ V < ε) :
    ∃ T₀ : MatrixSpace p q,
      highRankTail (affineRestriction f T₀ V) < ε ∧
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction f T₀ V X -
          affineRestriction (rankAtMostOneProjection f) T₀ V X) ^ 2) < ε ∧
      ∀ (u : NonzeroVector p) (t : Fin d → F2),
        phaseL2DistanceSq
            (affineRestrictedPhaseSystem Φ T₀ V u t)
            (affineRestrictedPhaseSystem Ψ T₀ V u t) < ε := by
  have hexists : ∃ T₀ : MatrixSpace p q,
      affineRestrictionPhaseIdentificationError f Φ Ψ T₀ V < ε := by
    by_contra hnone
    push Not at hnone
    have hlower : ε ≤ Probability.avg (fun T₀ : MatrixSpace p q =>
        affineRestrictionPhaseIdentificationError f Φ Ψ T₀ V) := by
      rw [← Probability.avg_const (α := MatrixSpace p q) ε]
      apply Probability.avg_le_avg
      exact hnone
    rw [avg_affineRestrictionPhaseIdentificationError] at hlower
    exact (not_lt_of_ge hlower) hglobal
  obtain ⟨T₀, hT₀⟩ := hexists
  have hphaseNonneg : 0 ≤ affineRestrictedPhaseSystemTotalError Φ Ψ T₀ V := by
    unfold affineRestrictedPhaseSystemTotalError
    exact Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun t ht =>
      phaseL2DistanceSq_nonneg
        (affineRestrictedPhaseSystem Φ T₀ V u t)
        (affineRestrictedPhaseSystem Ψ T₀ V u t)
  have hfunctionNonneg : 0 ≤ Probability.avg (fun X : MatrixSpace p d =>
      (affineRestriction f T₀ V X -
        affineRestriction (rankAtMostOneProjection f) T₀ V X) ^ 2) := by
    apply Probability.avg_nonneg
    intro X
    positivity
  have hfunction : Probability.avg (fun X : MatrixSpace p d =>
      (affineRestriction f T₀ V X -
        affineRestriction (rankAtMostOneProjection f) T₀ V X) ^ 2) < ε := by
    unfold affineRestrictionPhaseIdentificationError at hT₀
    linarith
  have hlocalZero : highRankTail
      (affineRestriction (rankAtMostOneProjection f) T₀ V) = 0 :=
    highRankTail_affineRestriction_eq_zero_of_highRankTail_eq_zero
      (rankAtMostOneProjection f) (highRankTail_rankAtMostOneProjection_eq_zero f) T₀ V
  have htail : highRankTail (affineRestriction f T₀ V) < ε := by
    apply lt_of_le_of_lt
      (highRankTail_le_avg_sq_sub_of_highRankTail_eq_zero
        (affineRestriction f T₀ V)
        (affineRestriction (rankAtMostOneProjection f) T₀ V) hlocalZero)
    exact hfunction
  refine ⟨T₀, htail, hfunction, ?_⟩
  intro u t
  apply lt_of_le_of_lt _ hT₀
  unfold affineRestrictionPhaseIdentificationError affineRestrictedPhaseSystemTotalError
  apply le_trans
    (Finset.single_le_sum
      (fun t' ht' => phaseL2DistanceSq_nonneg
        (affineRestrictedPhaseSystem Φ T₀ V u t')
        (affineRestrictedPhaseSystem Ψ T₀ V u t'))
      (Finset.mem_univ t))
  apply le_trans
    (Finset.single_le_sum
      (fun u' hu' => Finset.sum_nonneg fun t' ht' =>
        phaseL2DistanceSq_nonneg
          (affineRestrictedPhaseSystem Φ T₀ V u' t')
          (affineRestrictedPhaseSystem Ψ T₀ V u' t'))
      (Finset.mem_univ u))
  exact le_add_of_nonneg_left hfunctionNonneg

/-- The basepoint selection `exists_basepoint_phaseRestrictionIdentification_lt` from a uniform
phase-model bound `ρ`, at the cost of the factor `#(nonzero rows) · 2^d` in front of `ρ`. -/
theorem exists_basepoint_phaseRestrictionIdentification_lt_of_uniform
    {p q d : ℕ} (f : MatrixSpace p q → ℝ) (Φ Ψ : PhaseSystem p q)
    (V : MatrixSpace q d) (ρ ε : ℝ)
    (hclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) ≤ ρ)
    (hsmall : highRankTail f +
      (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin d → F2) : ℝ) * ρ < ε) :
    ∃ T₀ : MatrixSpace p q,
      highRankTail (affineRestriction f T₀ V) < ε ∧
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction f T₀ V X -
          affineRestriction (rankAtMostOneProjection f) T₀ V X) ^ 2) < ε ∧
      ∀ (u : NonzeroVector p) (t : Fin d → F2),
        phaseL2DistanceSq
            (affineRestrictedPhaseSystem Φ T₀ V u t)
            (affineRestrictedPhaseSystem Ψ T₀ V u t) < ε := by
  apply exists_basepoint_phaseRestrictionIdentification_lt f Φ Ψ V ε
  have hselected := selectedDirectionPhaseSystemTotalError_le_of_uniform
    Φ Ψ V ρ hclose
  linarith

/-- Taking one additive derivative increases normalized real squared `L²` distance by at
most a factor of four. -/
theorem avg_sq_sub_additiveDerivative_le_four_mul
    {q : ℕ} (a b : (Fin q → F2) → ℝ) (t : Fin q → F2) :
    Probability.avg (fun z =>
      (additiveDerivative t a z - additiveDerivative t b z) ^ 2) ≤
      4 * Probability.avg (fun z => (a z - b z) ^ 2) := by
  let e : (Fin q → F2) → ℝ := fun z => a z - b z
  have hderivative (z : Fin q → F2) :
      additiveDerivative t a z - additiveDerivative t b z = e (z + t) - e z := by
    unfold additiveDerivative e
    ring
  calc
    Probability.avg (fun z =>
        (additiveDerivative t a z - additiveDerivative t b z) ^ 2) =
        Probability.avg (fun z => (e (z + t) - e z) ^ 2) := by
      apply Probability.avg_eq_of_const
      intro z
      rw [hderivative]
    _ ≤ Probability.avg (fun z => 2 * e (z + t) ^ 2 + 2 * e z ^ 2) := by
      apply Probability.avg_le_avg
      intro z
      nlinarith [sq_nonneg (e (z + t) + e z)]
    _ = 4 * Probability.avg (fun z => e z ^ 2) := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
      have htranslate : Probability.avg (fun z => e (z + t) ^ 2) =
          Probability.avg (fun z => e z ^ 2) := by
        rw [show (fun z => e (z + t) ^ 2) =
            fun z => e ((Equiv.vaddConst t) z) ^ 2 by
          funext z
          simp [Equiv.vaddConst, add_comm]]
        exact Probability.avg_equiv (Equiv.vaddConst t) (fun z => e z ^ 2)
      rw [htranslate]
      ring
    _ = 4 * Probability.avg (fun z => (a z - b z) ^ 2) := by rfl

/-- The real-frequency circle exponential is `π`-Lipschitz in chordal distance. -/
theorem norm_realExponential_sub_le_pi_mul_abs (x y : ℝ) :
    ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
        Complex.exp (Real.pi * (y : ℂ) * Complex.I)‖ ≤
      Real.pi * |x - y| := by
  have hfactor :
      Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
          Complex.exp (Real.pi * (y : ℂ) * Complex.I) =
        Complex.exp (Real.pi * (y : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [hfactor, norm_mul, Complex.norm_exp]
  have himaginary : (Real.pi * (y : ℂ) * Complex.I).re = 0 := by
    simp
  rw [himaginary, Real.exp_zero, one_mul]
  calc
    ‖Complex.exp (Complex.I * ((Real.pi * (x - y) : ℝ) : ℂ)) - 1‖ ≤
        ‖Real.pi * (x - y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = Real.pi * |x - y| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]

/-- Exact derivative unit phases are Lipschitz in normalized squared `L²`, with the
directional derivative contributing the factor four. -/
theorem phaseL2DistanceSq_derivativeUnitPhase_le_four_pi_sq_mul
    {q : ℕ} (a b : (Fin q → F2) → ℝ) (t : Fin q → F2) :
    phaseL2DistanceSq (derivativeUnitPhase a t) (derivativeUnitPhase b t) ≤
      4 * Real.pi ^ 2 * Probability.avg (fun z => (a z - b z) ^ 2) := by
  unfold phaseL2DistanceSq
  calc
    Probability.avg (fun z =>
        ‖((derivativeUnitPhase a t z : Circle) : ℂ) -
          ((derivativeUnitPhase b t z : Circle) : ℂ)‖ ^ 2) ≤
        Probability.avg (fun z =>
          Real.pi ^ 2 *
            (additiveDerivative t a z - additiveDerivative t b z) ^ 2) := by
      apply Probability.avg_le_avg
      intro z
      calc
        ‖((derivativeUnitPhase a t z : Circle) : ℂ) -
            ((derivativeUnitPhase b t z : Circle) : ℂ)‖ ^ 2 ≤
            (Real.pi *
              |additiveDerivative t a z - additiveDerivative t b z|) ^ 2 := by
          apply (sq_le_sq₀ (norm_nonneg _)
            (mul_nonneg (le_of_lt Real.pi_pos)
              (abs_nonneg (additiveDerivative t a z - additiveDerivative t b z)))).2
          exact norm_realExponential_sub_le_pi_mul_abs
            (additiveDerivative t a z) (additiveDerivative t b z)
        _ = Real.pi ^ 2 *
            (additiveDerivative t a z - additiveDerivative t b z) ^ 2 := by
          rw [mul_pow, sq_abs]
    _ = Real.pi ^ 2 * Probability.avg (fun z =>
        (additiveDerivative t a z - additiveDerivative t b z) ^ 2) := by
      rw [Probability.avg_mul_left]
    _ ≤ Real.pi ^ 2 * (4 * Probability.avg (fun z => (a z - b z) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left
        (avg_sq_sub_additiveDerivative_le_four_mul a b t)
      positivity
    _ = 4 * Real.pi ^ 2 * Probability.avg (fun z => (a z - b z) ^ 2) := by
      ring

/-- Centering a conditional row mean does not change any of its derivative unit phases. -/
theorem derivativeUnitPhase_rowRulingMarginal_eq_conditionalRowAverage
    {p q : ℕ} (f : MatrixSpace p q → ℝ) (u : NonzeroVector p)
    (t : Fin q → F2) :
    derivativeUnitPhase (rowRulingMarginal f u) t =
      derivativeUnitPhase (conditionalRowAverage u.1 f) t := by
  have hmargin : rowRulingMarginal f u =
      fun z => conditionalRowAverage u.1 f z - Probability.avg f := by
    funext z
    exact rowRulingMarginal_eq_conditionalRowAverage_sub_avg f u z
  rw [hmargin]
  funext z
  have hderivative :
      additiveDerivative t (fun y => conditionalRowAverage u.1 f y - Probability.avg f) z =
        additiveDerivative t (conditionalRowAverage u.1 f) z := by
    simp only [additiveDerivative]
    ring
  apply Subtype.ext
  simp only [derivativeUnitPhase_coe, derivativePhase, hderivative]

/-- Real squared `L²` error controls the exact derivative phases of every row-ruling
marginal. -/
theorem phaseL2DistanceSq_rowRulingPhase_le_four_pi_sq_mul_avg_sq
    {p q : ℕ} (f g : MatrixSpace p q → ℝ)
    (u : NonzeroVector p) (t : Fin q → F2) :
    phaseL2DistanceSq
        (derivativeUnitPhase (rowRulingMarginal f u) t)
        (derivativeUnitPhase (rowRulingMarginal g u) t) ≤
      4 * Real.pi ^ 2 * Probability.avg (fun T => (f T - g T) ^ 2) := by
  rw [derivativeUnitPhase_rowRulingMarginal_eq_conditionalRowAverage,
    derivativeUnitPhase_rowRulingMarginal_eq_conditionalRowAverage]
  calc
    phaseL2DistanceSq
        (derivativeUnitPhase (conditionalRowAverage u.1 f) t)
        (derivativeUnitPhase (conditionalRowAverage u.1 g) t) ≤
        4 * Real.pi ^ 2 * Probability.avg (fun z =>
          (conditionalRowAverage u.1 f z - conditionalRowAverage u.1 g z) ^ 2) :=
      phaseL2DistanceSq_derivativeUnitPhase_le_four_pi_sq_mul _ _ t
    _ ≤ 4 * Real.pi ^ 2 * Probability.avg (fun T => (f T - g T) ^ 2) := by
      apply mul_le_mul_of_nonneg_left
        (avg_sq_sub_conditionalRowAverage_le u f g)
      positivity

/-- At a fixed affine basepoint, the exact derivative phase of the restricted Boolean
function is close to the affine restriction of any global phase model. The two terms are
respectively the restricted projection error and the restricted global phase-model error. -/
theorem phaseL2DistanceSq_restrictedSign_to_affinePhaseSystem_le
    {p q d : ℕ} (g : MatrixSpace p q → Sign) (Ψ : PhaseSystem p q)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (u : NonzeroVector p) (t : Fin d → F2) :
    phaseL2DistanceSq
        (signDerivativePhaseSystem (affineRestriction g T₀ V) u t)
        (affineRestrictedPhaseSystem Ψ T₀ V u t) ≤
      8 * Real.pi ^ 2 * Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction (fun T => (g T : ℝ)) T₀ V X -
          affineRestriction
            (rankAtMostOneProjection (fun T => (g T : ℝ))) T₀ V X) ^ 2) +
      2 * phaseL2DistanceSq
        (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t)
        (affineRestrictedPhaseSystem Ψ T₀ V u t) := by
  let localReal : MatrixSpace p d → ℝ := fun X =>
    ((affineRestriction g T₀ V X : Sign) : ℝ)
  let projected : MatrixSpace p d → ℝ :=
    affineRestriction (rankAtMostOneProjection (fun T => (g T : ℝ))) T₀ V
  have htrue : affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t =
      derivativeUnitPhase (rowRulingMarginal projected u) t := by
    exact affineRestrictedPhaseSystem_signDerivativePhaseSystem g T₀ V u t
  have hprojection :
      phaseL2DistanceSq
          (signDerivativePhaseSystem (affineRestriction g T₀ V) u t)
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t) ≤
        4 * Real.pi ^ 2 * Probability.avg (fun X => (localReal X - projected X) ^ 2) := by
    rw [htrue]
    exact phaseL2DistanceSq_rowRulingPhase_le_four_pi_sq_mul_avg_sq
      localReal projected u t
  calc
    phaseL2DistanceSq
        (signDerivativePhaseSystem (affineRestriction g T₀ V) u t)
        (affineRestrictedPhaseSystem Ψ T₀ V u t) ≤
        2 * phaseL2DistanceSq
          (signDerivativePhaseSystem (affineRestriction g T₀ V) u t)
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t) +
        2 * phaseL2DistanceSq
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t)
          (affineRestrictedPhaseSystem Ψ T₀ V u t) :=
      phaseL2DistanceSq_le_two_add_two _ _ _
    _ ≤ 2 * (4 * Real.pi ^ 2 * Probability.avg (fun X =>
          (localReal X - projected X) ^ 2)) +
        2 * phaseL2DistanceSq
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t)
          (affineRestrictedPhaseSystem Ψ T₀ V u t) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hprojection (by norm_num)) le_rfl
    _ = 8 * Real.pi ^ 2 * Probability.avg (fun X : MatrixSpace p d =>
          (affineRestriction (fun T => (g T : ℝ)) T₀ V X -
            affineRestriction
              (rankAtMostOneProjection (fun T => (g T : ℝ))) T₀ V X) ^ 2) +
        2 * phaseL2DistanceSq
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t)
          (affineRestrictedPhaseSystem Ψ T₀ V u t) := by
      dsimp [localReal, projected, affineRestriction]
      ring

/-- Basepoint selection for a sign function. If the high-rank tail of `g` plus the
selected-direction error of its derivative system against `Ψ` is below `ε`, some base matrix
`T₀` makes the restricted high-rank tail and projection error smaller than `ε` and puts every
derivative phase of the restricted Boolean function `affineRestriction g T₀ V` within
squared distance `(8π² + 2)ε` of the corresponding restriction of `Ψ`. -/
theorem exists_basepoint_restrictedSignPhaseSystem_lt
    {p q d : ℕ} (g : MatrixSpace p q → Sign) (Ψ : PhaseSystem p q)
    (V : MatrixSpace q d) (ε : ℝ)
    (hglobal : highRankTail (fun T => (g T : ℝ)) +
      selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Ψ V < ε) :
    ∃ T₀ : MatrixSpace p q,
      highRankTail (affineRestriction (fun T => (g T : ℝ)) T₀ V) < ε ∧
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction (fun T => (g T : ℝ)) T₀ V X -
          affineRestriction
            (rankAtMostOneProjection (fun T => (g T : ℝ))) T₀ V X) ^ 2) < ε ∧
      ∀ (u : NonzeroVector p) (t : Fin d → F2),
        phaseL2DistanceSq
            (signDerivativePhaseSystem (affineRestriction g T₀ V) u t)
            (affineRestrictedPhaseSystem Ψ T₀ V u t) <
          (8 * Real.pi ^ 2 + 2) * ε := by
  obtain ⟨T₀, htail, hfunction, hphase⟩ :=
    exists_basepoint_phaseRestrictionIdentification_lt
      (fun T => (g T : ℝ)) (signDerivativePhaseSystem g) Ψ V ε hglobal
  refine ⟨T₀, htail, hfunction, ?_⟩
  intro u t
  have hbound := phaseL2DistanceSq_restrictedSign_to_affinePhaseSystem_le
    g Ψ T₀ V u t
  have hfunctionScaled :
      8 * Real.pi ^ 2 * Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction (fun T => (g T : ℝ)) T₀ V X -
          affineRestriction
            (rankAtMostOneProjection (fun T => (g T : ℝ))) T₀ V X) ^ 2) <
        8 * Real.pi ^ 2 * ε := by
    exact mul_lt_mul_of_pos_left hfunction (by positivity)
  have hphaseScaled :
      2 * phaseL2DistanceSq
          (affineRestrictedPhaseSystem (signDerivativePhaseSystem g) T₀ V u t)
          (affineRestrictedPhaseSystem Ψ T₀ V u t) < 2 * ε := by
    exact mul_lt_mul_of_pos_left (hphase u t) (by norm_num)
  apply lt_of_le_of_lt hbound
  nlinarith

/-- The basepoint selection `exists_basepoint_restrictedSignPhaseSystem_lt` from a uniform
bound `ρ` on the phase errors, at the cost of the factor `#(nonzero rows) · 2^d` in front of
`ρ`. -/
theorem exists_basepoint_restrictedSignPhaseSystem_lt_of_uniform
    {p q d : ℕ} (g : MatrixSpace p q → Sign) (Ψ : PhaseSystem p q)
    (V : MatrixSpace q d) (ρ ε : ℝ)
    (hclose : ∀ u t,
      phaseL2DistanceSq (signDerivativePhaseSystem g u t) (Ψ u t) ≤ ρ)
    (hsmall : highRankTail (fun T => (g T : ℝ)) +
      (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin d → F2) : ℝ) * ρ < ε) :
    ∃ T₀ : MatrixSpace p q,
      highRankTail (affineRestriction (fun T => (g T : ℝ)) T₀ V) < ε ∧
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction (fun T => (g T : ℝ)) T₀ V X -
          affineRestriction
            (rankAtMostOneProjection (fun T => (g T : ℝ))) T₀ V X) ^ 2) < ε ∧
      ∀ (u : NonzeroVector p) (t : Fin d → F2),
        phaseL2DistanceSq
            (signDerivativePhaseSystem (affineRestriction g T₀ V) u t)
            (affineRestrictedPhaseSystem Ψ T₀ V u t) <
          (8 * Real.pi ^ 2 + 2) * ε := by
  apply exists_basepoint_restrictedSignPhaseSystem_lt g Ψ V ε
  have hselected := selectedDirectionPhaseSystemTotalError_le_of_uniform
    (signDerivativePhaseSystem g) Ψ V ρ hclose
  linarith

/-- Hamming-close sign functions have close row-ruling derivative phases: for every ruling `u`
and direction `t`, the squared `L²` distance is at most `16π²` times the Hamming distance. -/
theorem phaseL2DistanceSq_rowRulingPhase_le_hammingDistance
    {p q : ℕ} (f g : MatrixSpace p q → Sign)
    (u : NonzeroVector p) (t : Fin q → F2) :
    phaseL2DistanceSq
        (derivativeUnitPhase (rowRulingMarginal (fun T => (f T : ℝ)) u) t)
        (derivativeUnitPhase (rowRulingMarginal (fun T => (g T : ℝ)) u) t) ≤
      16 * Real.pi ^ 2 * hammingDistance f g := by
  calc
    phaseL2DistanceSq
        (derivativeUnitPhase (rowRulingMarginal (fun T => (f T : ℝ)) u) t)
        (derivativeUnitPhase (rowRulingMarginal (fun T => (g T : ℝ)) u) t) ≤
        4 * Real.pi ^ 2 * Probability.avg (fun T =>
        (((f T : Sign) : ℝ) - ((g T : Sign) : ℝ)) ^ 2) := by
      exact phaseL2DistanceSq_rowRulingPhase_le_four_pi_sq_mul_avg_sq
        (fun T => (f T : ℝ)) (fun T => (g T : ℝ)) u t
    _ = 16 * Real.pi ^ 2 * hammingDistance f g := by
      rw [avg_sq_sub_sign_eq_four_mul_hammingDistance]
      ring

/-- The bound `phaseL2DistanceSq_rowRulingPhase_le_hammingDistance` with the ruling phases of a
generalized cross `G` on the right. -/
theorem Cross.phaseL2DistanceSq_rowRulingPhase_le_hammingDistance
    {p q : ℕ} (f : MatrixSpace p q → Sign) (G : Cross p q)
    (u : NonzeroVector p) (t : Fin q → F2) :
    phaseL2DistanceSq
        (derivativeUnitPhase (rowRulingMarginal (fun T => (f T : ℝ)) u) t)
        (G.rowRulingPhase u t) ≤
      16 * Real.pi ^ 2 * hammingDistance f (fun T => G T) := by
  unfold Cross.rowRulingPhase
  exact Grassmann.BilinearForms.phaseL2DistanceSq_rowRulingPhase_le_hammingDistance
    f (fun T => G T) u t

/-- If `64π²` times the Hamming distance from `f` to the cross `G` is below the degree-`k`
separation threshold, then every ruling phase of `f` is within a quarter of that threshold of
the corresponding ruling phase of `G`. -/
theorem Cross.phaseL2DistanceSq_rowRulingPhase_lt_quarter_separation
    {p q k : ℕ} (f : MatrixSpace p q → Sign) (G : Cross p q)
    (hsmall : 64 * Real.pi ^ 2 * hammingDistance f (fun T => G T) <
      phaseSeparationThresholdSq k)
    (u : NonzeroVector p) (t : Fin q → F2) :
    phaseL2DistanceSq
        (derivativeUnitPhase (rowRulingMarginal (fun T => (f T : ℝ)) u) t)
        (G.rowRulingPhase u t) <
      phaseSeparationThresholdSq k / 4 := by
  have hbound := G.phaseL2DistanceSq_rowRulingPhase_le_hammingDistance f u t
  nlinarith

/-- Local classification of restricted top tensors (Phase H), for a cross whose ruling phases
have degree at most `k`. If every ruling phase of the local cross `G` is within the separation
threshold of the corresponding affine restriction of a global phase, then all restricted
global highest tensors lie on one local pure-power line. -/
theorem Cross.restrictedTopDerivative_localClassification_of_close_affineRestricted
    {p q d k : ℕ} (hk : 0 < k) (G : Cross p d) (Ψ : PhaseSystem p q)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) (t : Fin d → F2)
    (hglobalDegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k (Ψ r (rowMulTranspose V t)))
    (hlocalDegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k (G.rowRulingPhase r t))
    (hclose : ∀ r : NonzeroVector p,
      phaseL2DistanceSq (G.rowRulingPhase r t)
          (affineRestrictedPhaseSystem Ψ T₀ V r t) <
        phaseSeparationThresholdSq k) :
    ∃ v : Fin d → F2, ∀ r : NonzeroVector p,
      (topDerivativeMultilinear hk
          (Ψ r (rowMulTranspose V t)) (hglobalDegree r)).compLinearMap
            (fun _ => rowMulTransposeLinearMap V) = 0 ∨
        (topDerivativeMultilinear hk
            (Ψ r (rowMulTranspose V t)) (hglobalDegree r)).compLinearMap
              (fun _ => rowMulTransposeLinearMap V) =
          linearPurePower k (dotFunctional v) := by
  have hidentification (r : NonzeroVector p) :
      topDerivativeMultilinear hk (G.rowRulingPhase r t) (hlocalDegree r) =
        (topDerivativeMultilinear hk
          (Ψ r (rowMulTranspose V t)) (hglobalDegree r)).compLinearMap
            (fun _ => rowMulTransposeLinearMap V) := by
    apply topDerivativeMultilinear_eq_compLinearMap_of_close_affinePullback
      hk (Ψ r (rowMulTranspose V t)) (G.rowRulingPhase r t)
        (hglobalDegree r) (hlocalDegree r) (rowMulTransposeLinearMap V)
        (rowReadout r.1 T₀)
    exact hclose r
  obtain ⟨v, hv⟩ := G.topDerivativeMultilinear_localClassification hk t hlocalDegree
  refine ⟨v, ?_⟩
  intro r
  rw [← hidentification r]
  exact hv r

/-- Classification of restricted top tensors (Phases G and H) without a degree bound on the
nearby cross. Unlike
`Cross.restrictedTopDerivative_localClassification_of_close_affineRestricted`, bounded degree
and exact flatness are assumed only of the global phase system `Ψ`. -/
theorem Cross.restrictedTopDerivative_modelClassification_of_close_affineRestricted
    {p q d k : ℕ} (hk : 0 < k) (G : Cross p d) (Ψ : PhaseSystem p q)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d) (t : Fin d → F2)
    (hglobalDegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k (Ψ r (rowMulTranspose V t)))
    (hglobalFlat : ∀ a : NonzeroVector p, ∀ s T,
      phaseSystemFlatProduct Ψ a s T = 1)
    (hseparate : ∀ r : NonzeroVector p,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Ψ T₀ V r t)
          (G.rowRulingPhase r t) < phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r : NonzeroVector p,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Ψ T₀ V r t)
          (G.rowRulingPhase r t) < 2) :
    ∃ v : Fin d → F2, ∀ r : NonzeroVector p,
      (topDerivativeMultilinear hk
          (Ψ r (rowMulTranspose V t)) (hglobalDegree r)).compLinearMap
            (fun _ ↦ rowMulTransposeLinearMap V) = 0 ∨
        (topDerivativeMultilinear hk
            (Ψ r (rowMulTranspose V t)) (hglobalDegree r)).compLinearMap
              (fun _ ↦ rowMulTransposeLinearMap V) =
          linearPurePower k (dotFunctional v) := by
  let Ψrestricted : PhaseSystem p d := affineRestrictedPhaseSystem Ψ T₀ V
  let hrestrictedDegree : ∀ r : NonzeroVector p,
      PhaseDegreeAtMost k (Ψrestricted r t) := fun r ↦
    ((hglobalDegree r).translate (rowReadout r.1 T₀)).pullback
      (rowMulTransposeHom V)
  have hrestrictedFlat : ∀ a : NonzeroVector p, ∀ X,
      phaseSystemFlatProduct Ψrestricted a t X = 1 := by
    intro a X
    rw [phaseSystemFlatProduct_affineRestrictedPhaseSystem]
    exact hglobalFlat a (rowMulTranspose V t) (T₀ + X * V.transpose)
  obtain ⟨v, hv⟩ := G.topDerivativeMultilinear_modelClassification_of_close
    hk t Ψrestricted hrestrictedDegree hrestrictedFlat hseparate htwo
  refine ⟨v, ?_⟩
  intro r
  have hidentification :
      topDerivativeMultilinear hk (Ψrestricted r t) (hrestrictedDegree r) =
        (topDerivativeMultilinear hk
          (Ψ r (rowMulTranspose V t)) (hglobalDegree r)).compLinearMap
            (fun _ ↦ rowMulTransposeLinearMap V) := by
    calc
      topDerivativeMultilinear hk (Ψrestricted r t) (hrestrictedDegree r) =
          (topDerivativeMultilinear hk
            (translatePhase (rowReadout r.1 T₀)
              (Ψ r (rowMulTranspose V t)))
            ((hglobalDegree r).translate (rowReadout r.1 T₀))).compLinearMap
              (fun _ ↦ rowMulTransposeLinearMap V) := by
        exact topDerivativeMultilinear_pullback hk (rowMulTransposeLinearMap V)
          (translatePhase (rowReadout r.1 T₀) (Ψ r (rowMulTranspose V t)))
            ((hglobalDegree r).translate (rowReadout r.1 T₀))
      _ = (topDerivativeMultilinear hk
            (Ψ r (rowMulTranspose V t)) (hglobalDegree r)).compLinearMap
              (fun _ ↦ rowMulTransposeLinearMap V) := by
        rw [topDerivativeMultilinear_translate]
  rw [← hidentification]
  exact hv r

/-- Restricted top-tensor classification for all rulings and directions at once (Phase H). If
every restricted phase of `Φ` is close to the corresponding ruling phase of the local cross
`G`, there is `v` whose kernel lies in the complete ruling-phase kernel of `G` and such that
every top tensor of `Φ` restricted along `V` is zero or `linearPurePower (k + 1)
(dotFunctional v)`. No degree hypothesis is imposed on `G`. -/
theorem Cross.restrictedPhaseCocycleTopTensor_modelClassification_of_close
    {p q d k : ℕ} (hk : 0 < k) (G : Cross p d) (Φ : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Φ r t))
    (hcocycle : ∀ r s t z, Φ r (s + t) z = Φ r s (z + t) * Φ r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Φ a t T = 1)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (hseparate : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Φ T₀ V r t)
          (G.rowRulingPhase r t) < phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Φ T₀ V r t)
          (G.rowRulingPhase r t) < 2) :
    ∃ v : Fin d → F2,
      LinearMap.ker (dotFunctional v) ≤ G.completeRowRulingPhaseKernel ∧ ∀ r,
        (phaseCocycleTopTensor hk (Φ r) (hcocycle r) (hdegree r)).compLinearMap
              (fun _ ↦ rowMulTransposeLinearMap V) = 0 ∨
          (phaseCocycleTopTensor hk (Φ r) (hcocycle r) (hdegree r)).compLinearMap
                (fun _ ↦ rowMulTransposeLinearMap V) =
            linearPurePower (k + 1) (dotFunctional v) := by
  let Φrestricted : PhaseSystem p d := affineRestrictedPhaseSystem Φ T₀ V
  let hrestrictedDegree : ∀ r t, PhaseDegreeAtMost k (Φrestricted r t) := fun r t ↦
    ((hdegree r (rowMulTranspose V t)).translate (rowReadout r.1 T₀)).pullback
      (rowMulTransposeHom V)
  have hrestrictedCocycle : ∀ r s t z,
      Φrestricted r (s + t) z = Φrestricted r s (z + t) * Φrestricted r t z := by
    exact affineRestrictedPhaseSystem_cocycle Φ hcocycle T₀ V
  have hrestrictedFlat : ∀ a : NonzeroVector p, ∀ t X,
      phaseSystemFlatProduct Φrestricted a t X = 1 := by
    intro a t X
    rw [phaseSystemFlatProduct_affineRestrictedPhaseSystem]
    exact hflat a (rowMulTranspose V t) (T₀ + X * V.transpose)
  obtain ⟨v, hkernel, hv⟩ := G.phaseCocycleTopTensor_modelClassification_of_close
    hk Φrestricted hrestrictedDegree hrestrictedCocycle hrestrictedFlat hseparate htwo
  refine ⟨v, hkernel, ?_⟩
  intro r
  rw [← affineRestrictedPhaseCocycleTopTensor_eq_compLinearMap
    hk Φ hdegree hcocycle T₀ V r]
  exact hv r

/-- The conclusion of `Cross.restrictedPhaseCocycleTopTensor_modelClassification_of_close`,
plus: every restricted phase of `Φ` in a direction of the hyperplane `ker (dotFunctional v)` is
identically one (Phases H and I). -/
theorem Cross.restrictedPhaseKernel_and_cocycleTopTensor_of_close
    {p q d k : ℕ} (hk : 0 < k) (G : Cross p d) (Φ : PhaseSystem p q)
    (hdegree : ∀ r t, PhaseDegreeAtMost k (Φ r t))
    (hzero : ∀ r z, Φ r 0 z = 1)
    (hcocycle : ∀ r s t z, Φ r (s + t) z = Φ r s (z + t) * Φ r t z)
    (hflat : ∀ a : NonzeroVector p, ∀ t T,
      phaseSystemFlatProduct Φ a t T = 1)
    (T₀ : MatrixSpace p q) (V : MatrixSpace q d)
    (hseparate : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Φ T₀ V r t)
          (G.rowRulingPhase r t) < phaseSeparationThresholdSq (k - 1))
    (htwo : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Φ T₀ V r t)
          (G.rowRulingPhase r t) < 2) :
    ∃ v : Fin d → F2,
      (∀ a, dotFunctional v a = 0 → ∀ r z,
        affineRestrictedPhaseSystem Φ T₀ V r a z = 1) ∧
      LinearMap.ker (dotFunctional v) ≤ G.completeRowRulingPhaseKernel ∧ ∀ r,
        (phaseCocycleTopTensor hk (Φ r) (hcocycle r) (hdegree r)).compLinearMap
              (fun _ ↦ rowMulTransposeLinearMap V) = 0 ∨
          (phaseCocycleTopTensor hk (Φ r) (hcocycle r) (hdegree r)).compLinearMap
                (fun _ ↦ rowMulTransposeLinearMap V) =
            linearPurePower (k + 1) (dotFunctional v) := by
  obtain ⟨v, hcrossKernel, htensor⟩ :=
    G.restrictedPhaseCocycleTopTensor_modelClassification_of_close
      hk Φ hdegree hcocycle hflat T₀ V hseparate htwo
  let Φrestricted : PhaseSystem p d := affineRestrictedPhaseSystem Φ T₀ V
  let hrestrictedDegree : ∀ r t, PhaseDegreeAtMost k (Φrestricted r t) := fun r t ↦
    ((hdegree r (rowMulTranspose V t)).translate (rowReadout r.1 T₀)).pullback
      (rowMulTransposeHom V)
  have hrestrictedZero : ∀ r z, Φrestricted r 0 z = 1 :=
    affineRestrictedPhaseSystem_zero Φ hzero T₀ V
  have hrestrictedCocycle : ∀ r s t z,
      Φrestricted r (s + t) z = Φrestricted r s (z + t) * Φrestricted r t z :=
    affineRestrictedPhaseSystem_cocycle Φ hcocycle T₀ V
  have hmodelKernel : LinearMap.ker (dotFunctional v) ≤
      completePhaseKernel Φrestricted hrestrictedZero hrestrictedCocycle :=
    G.ker_le_completePhaseKernel_of_close hk Φrestricted hrestrictedZero
      hrestrictedCocycle hrestrictedDegree v hcrossKernel hseparate
  refine ⟨v, ?_, hcrossKernel, htensor⟩
  intro a ha r z
  exact hmodelKernel ha r z

/-- Basepoint selection together with a local cross (Phase G). Assuming the robust theorem at
row width `d` (`hrobust`), some basepoint `T₀` has small restricted tail and projection error,
a generalized cross `G` within Hamming distance `δ` of the restriction of `g`, and every ruling
phase of `G` within `32π²δ + 2(8π² + 2)η` of the corresponding restriction of `Ψ`. The robust
hypothesis is applied after transposing the `p × d` restriction to row width `d`, as in the
strong induction on row width. -/
theorem exists_basepoint_localCross_and_phaseIdentification_lt
    {p q d : ℕ} {δ η : ℝ}
    (g : MatrixSpace p q → Sign) (Ψ : PhaseSystem p q) (V : MatrixSpace q d)
    (hrobust : ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
      highRankTail (fun T => ((f T : Sign) : ℝ)) < η →
        ∃ G : Cross d r, hammingDistance f (fun T => G T) < δ)
    (hglobal : highRankTail (fun T => (g T : ℝ)) +
      selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Ψ V < η) :
    ∃ T₀ : MatrixSpace p q, ∃ G : Cross p d,
      highRankTail (affineRestriction (fun T => (g T : ℝ)) T₀ V) < η ∧
      Probability.avg (fun X : MatrixSpace p d =>
        (affineRestriction (fun T => (g T : ℝ)) T₀ V X -
          affineRestriction
            (rankAtMostOneProjection (fun T => (g T : ℝ))) T₀ V X) ^ 2) < η ∧
      hammingDistance (affineRestriction g T₀ V) (fun X => G X) < δ ∧
      ∀ (u : NonzeroVector p) (t : Fin d → F2),
        phaseL2DistanceSq (G.rowRulingPhase u t)
            (affineRestrictedPhaseSystem Ψ T₀ V u t) <
          32 * Real.pi ^ 2 * δ + 2 * (8 * Real.pi ^ 2 + 2) * η := by
  obtain ⟨T₀, htail, hprojection, hphase⟩ :=
    exists_basepoint_restrictedSignPhaseSystem_lt g Ψ V η hglobal
  obtain ⟨G, hcross⟩ := exists_cross_close_of_transpose_inductionHypothesis
    hrobust (affineRestriction g T₀ V) htail
  refine ⟨T₀, G, htail, hprojection, hcross, ?_⟩
  intro u t
  have hlocalCross :=
    G.phaseL2DistanceSq_rowRulingPhase_le_hammingDistance
      (affineRestriction g T₀ V) u t
  have hlocalCrossStrict :
      phaseL2DistanceSq (G.rowRulingPhase u t)
          (signDerivativePhaseSystem (affineRestriction g T₀ V) u t) <
        16 * Real.pi ^ 2 * δ := by
    rw [phaseL2DistanceSq_comm]
    apply lt_of_le_of_lt hlocalCross
    exact mul_lt_mul_of_pos_left hcross (by positivity)
  have htriangle := phaseL2DistanceSq_le_two_add_two
    (G.rowRulingPhase u t)
    (signDerivativePhaseSystem (affineRestriction g T₀ V) u t)
    (affineRestrictedPhaseSystem Ψ T₀ V u t)
  nlinarith [hphase u t]

/-- Restricted top-tensor classification with the basepoint and the local cross eliminated
(Phase H). Under the robust hypothesis at row width `d` and the separation inequalities, there
is `v` such that every top tensor of `Ψ` restricted along `V` is zero or
`linearPurePower (k + 1) (dotFunctional v)`. -/
theorem exists_restrictedPhaseCocycleTopTensorClassification
    {p q d k : ℕ} {delta eta : ℝ} (hk : 0 < k)
    (g : MatrixSpace p q → Sign) (Ψ : PhaseSystem p q) (V : MatrixSpace q d)
    (hΨdegree : ∀ r s, PhaseDegreeAtMost k (Ψ r s))
    (hΨcocycle : ∀ r s t z, Ψ r (s + t) z = Ψ r s (z + t) * Ψ r t z)
    (hΨflat : ∀ a : NonzeroVector p, ∀ s T,
      phaseSystemFlatProduct Ψ a s T = 1)
    (hrobust : ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
      highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
        ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta)
    (hglobal : highRankTail (fun T ↦ (g T : ℝ)) +
      selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Ψ V < eta)
    (hseparate :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) <
        phaseSeparationThresholdSq (k - 1))
    (htwo :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) < 2) :
    ∃ v : Fin d → F2, ∀ r : NonzeroVector p,
      (phaseCocycleTopTensor hk (Ψ r) (hΨcocycle r) (hΨdegree r)).compLinearMap
            (fun _ ↦ rowMulTransposeLinearMap V) = 0 ∨
        (phaseCocycleTopTensor hk (Ψ r) (hΨcocycle r) (hΨdegree r)).compLinearMap
              (fun _ ↦ rowMulTransposeLinearMap V) =
          linearPurePower (k + 1) (dotFunctional v) := by
  obtain ⟨T₀, G, htail, hprojection, hcross, hphase⟩ :=
    exists_basepoint_localCross_and_phaseIdentification_lt
      g Ψ V hrobust hglobal
  have hseparateLocal : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Ψ T₀ V r t)
          (G.rowRulingPhase r t) < phaseSeparationThresholdSq (k - 1) := by
    intro r t
    rw [phaseL2DistanceSq_comm]
    nlinarith [hphase r t]
  have htwoLocal : ∀ r t,
      4 * phaseL2DistanceSq (affineRestrictedPhaseSystem Ψ T₀ V r t)
          (G.rowRulingPhase r t) < 2 := by
    intro r t
    rw [phaseL2DistanceSq_comm]
    nlinarith [hphase r t]
  obtain ⟨v, _hkernel, hv⟩ :=
    G.restrictedPhaseCocycleTopTensor_modelClassification_of_close
      hk Ψ hΨdegree hΨcocycle hΨflat T₀ V hseparateLocal htwoLocal
  exact ⟨v, hv⟩

/-- Phases G and H combined. Under the robust hypothesis at row width `d` and the separation
inequalities, some basepoint `T₀` and cross `G` satisfy the conclusion of
`exists_basepoint_localCross_and_phaseIdentification_lt` (without the phase bound), together
with a vector `v` whose hyperplane kills every restricted phase of `Ψ`, whose kernel lies in
the complete ruling-phase kernel of `G`, and such that every restricted top tensor of `Ψ` is
zero or `linearPurePower (k + 1) (dotFunctional v)`. -/
theorem exists_basepoint_localCross_and_modelTopClassification
    {p q d k : ℕ} {delta eta : ℝ} (hk : 0 < k)
    (g : MatrixSpace p q → Sign) (Ψ : PhaseSystem p q) (V : MatrixSpace q d)
    (hΨdegree : ∀ r s, PhaseDegreeAtMost k (Ψ r s))
    (hΨzero : ∀ r z, Ψ r 0 z = 1)
    (hΨcocycle : ∀ r s t z, Ψ r (s + t) z = Ψ r s (z + t) * Ψ r t z)
    (hΨflat : ∀ a : NonzeroVector p, ∀ s T,
      phaseSystemFlatProduct Ψ a s T = 1)
    (hrobust : ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
      highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
        ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta)
    (hglobal : highRankTail (fun T ↦ (g T : ℝ)) +
      selectedDirectionPhaseSystemTotalError (signDerivativePhaseSystem g) Ψ V < eta)
    (hseparate :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) <
        phaseSeparationThresholdSq (k - 1))
    (htwo :
      4 * (32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta) < 2) :
    ∃ T₀ : MatrixSpace p q, ∃ G : Cross p d,
      highRankTail (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V) < eta ∧
      Probability.avg (fun X : MatrixSpace p d ↦
        (affineRestriction (fun T ↦ (g T : ℝ)) T₀ V X -
          affineRestriction
            (rankAtMostOneProjection (fun T ↦ (g T : ℝ))) T₀ V X) ^ 2) < eta ∧
      hammingDistance (affineRestriction g T₀ V) (fun X ↦ G X) < delta ∧
      ∃ v : Fin d → F2,
        (∀ a, dotFunctional v a = 0 → ∀ r z,
          affineRestrictedPhaseSystem Ψ T₀ V r a z = 1) ∧
        LinearMap.ker (dotFunctional v) ≤ G.completeRowRulingPhaseKernel ∧
          ∀ r : NonzeroVector p,
            (phaseCocycleTopTensor hk (Ψ r) (hΨcocycle r) (hΨdegree r)).compLinearMap
                  (fun _ ↦ rowMulTransposeLinearMap V) = 0 ∨
              (phaseCocycleTopTensor hk (Ψ r)
                  (hΨcocycle r) (hΨdegree r)).compLinearMap
                    (fun _ ↦ rowMulTransposeLinearMap V) =
                linearPurePower (k + 1) (dotFunctional v) := by
  obtain ⟨T₀, G, htail, hprojection, hcross, hphase⟩ :=
    exists_basepoint_localCross_and_phaseIdentification_lt
      g Ψ V hrobust hglobal
  refine ⟨T₀, G, htail, hprojection, hcross, ?_⟩
  apply G.restrictedPhaseKernel_and_cocycleTopTensor_of_close
    hk Ψ hΨdegree hΨzero hΨcocycle hΨflat T₀ V
  · intro r t
    rw [phaseL2DistanceSq_comm]
    nlinarith [hphase r t]
  · intro r t
    rw [phaseL2DistanceSq_comm]
    nlinarith [hphase r t]

end
end Grassmann.BilinearForms
