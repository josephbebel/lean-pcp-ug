import Grassmann.BilinearForms.PhaseKernel.CosetDensity

/-!
# Parameters for the complete phase-kernel theorem

This file chooses the scales used in the complete phase-kernel theorem (Phase I in the outline of
`Grassmann.BilinearForms.MainTheorem`): the lower-width approximation accuracy `delta`, the
lower-width Fourier-tail threshold `eta`, the phase-rounding error `rho` and the Fourier-tail
bound `epsilon`. The choices depend only on the row width `p` and the phase degree `k`, not on
the column width (`exists_phaseIParameters`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Choice of four scales. Given `theta, etaLower > 0`, `A ≥ 0` and `Cdelta, Ceta > 0`, there are
`delta = theta / (32 Cdelta)` and positive `eta ≤ etaLower`, `rho < eta`, `epsilon < eta` with
`4(Cdelta · delta + Ceta · eta) < theta`, `epsilon + A rho < eta` and
`(epsilon + A rho) / eta < theta / 4`. -/
theorem exists_phaseIScales
    {theta etaLower A Cdelta Ceta : ℝ}
    (htheta : 0 < theta) (hetaLower : 0 < etaLower) (hA : 0 ≤ A)
    (hCdelta : 0 < Cdelta) (hCeta : 0 < Ceta) :
    ∃ delta eta rho epsilon : ℝ,
      0 < delta ∧ delta = theta / (32 * Cdelta) ∧
      0 < eta ∧ eta ≤ etaLower ∧ 0 < rho ∧ 0 < epsilon ∧
      rho < eta ∧ epsilon < eta ∧
      4 * (Cdelta * delta + Ceta * eta) < theta ∧
      epsilon + A * rho < eta ∧
      (epsilon + A * rho) / eta < theta / 4 := by
  let eta : ℝ := min (etaLower / 2) (theta / (32 * Ceta))
  let delta : ℝ := theta / (32 * Cdelta)
  let scale : ℝ := min 1 (theta / 4)
  let epsilon : ℝ := eta * scale / 8
  let rho : ℝ := eta * scale / (8 * (A + 1))
  have heta : 0 < eta := by
    dsimp [eta]
    positivity
  have hetaLe : eta ≤ etaLower := by
    calc
      eta ≤ etaLower / 2 := min_le_left _ _
      _ ≤ etaLower := by linarith
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  have hscale : 0 < scale := by
    dsimp [scale]
    positivity
  have hscaleOne : scale ≤ 1 := min_le_left _ _
  have hscaleTheta : scale ≤ theta / 4 := min_le_right _ _
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    positivity
  have hrho : 0 < rho := by
    dsimp [rho]
    positivity
  have hrhoEta : rho < eta := by
    have hnumerator : 0 ≤ eta * scale := mul_nonneg heta.le hscale.le
    have hdenominator : (8 : ℝ) ≤ 8 * (A + 1) := by nlinarith
    have hrhoLe : rho ≤ eta * scale / 8 := by
      dsimp [rho]
      exact div_le_div_of_nonneg_left hnumerator (by norm_num) hdenominator
    have hscaleLe : eta * scale ≤ eta := by nlinarith
    nlinarith
  have hepsilonEta : epsilon < eta := by
    dsimp [epsilon]
    have hscaleLe : eta * scale ≤ eta := by nlinarith
    nlinarith
  have hetaSecond : eta ≤ theta / (32 * Ceta) := min_le_right _ _
  have hCetaEta : Ceta * eta ≤ theta / 32 := by
    have hscaled := mul_le_mul_of_nonneg_left hetaSecond hCeta.le
    field_simp at hscaled ⊢
    nlinarith
  have hCdeltaDelta : Cdelta * delta = theta / 32 := by
    dsimp [delta]
    field_simp
  have hphase : 4 * (Cdelta * delta + Ceta * eta) < theta := by
    rw [hCdeltaDelta]
    nlinarith
  have hAratio : A / (A + 1) < 1 := by
    exact (div_lt_one (by linarith)).2 (by linarith)
  have hArho : A * rho < eta * scale / 8 := by
    dsimp [rho]
    rw [show A * (eta * scale / (8 * (A + 1))) =
      eta * scale / 8 * (A / (A + 1)) by field_simp]
    exact mul_lt_of_lt_one_right (by positivity) hAratio
  have hsumScale : epsilon + A * rho < eta * scale / 4 := by
    dsimp [epsilon]
    nlinarith
  have hsumEta : epsilon + A * rho < eta := by
    have hscaled : eta * scale ≤ eta := by
      nlinarith
    nlinarith
  have hratio : (epsilon + A * rho) / eta < theta / 4 := by
    have hratioScale : (epsilon + A * rho) / eta < scale / 4 := by
      rw [div_lt_iff₀ heta]
      nlinarith
    nlinarith
  exact ⟨delta, eta, rho, epsilon, hdelta, rfl, heta, hetaLe, hrho, hepsilon,
    hrhoEta, hepsilonEta, hphase, hsumEta, hratio⟩

/-- The phase-separation threshold `phaseSeparationThresholdSq d` decreases as the degree `d`
increases. -/
theorem phaseSeparationThresholdSq_antitone :
    Antitone phaseSeparationThresholdSq := by
  intro a b hab
  obtain ⟨c, rfl⟩ := Nat.le.dest hab
  induction c with
  | zero => simp
  | succ c ih =>
      have hstep : phaseSeparationThresholdSq (a + c + 1) ≤
          phaseSeparationThresholdSq (a + c) := by
        have hrecurrence := four_mul_phaseSeparationThresholdSq_succ (a + c)
        have hpos := phaseSeparationThresholdSq_pos (a + c + 1)
        nlinarith
      rw [Nat.add_succ]
      exact hstep.trans (ih (Nat.le_add_right a c))

/-- The number of functions `Fin a → F₂` is monotone in `a`; the proof restricts functions on
`Fin b` to `Fin a`. -/
theorem card_binaryFunctions_mono {a b : ℕ} (hab : a ≤ b) :
    Fintype.card (Fin a → F2) ≤ Fintype.card (Fin b → F2) := by
  let restrict : (Fin b → F2) → (Fin a → F2) := fun f i ↦
    f ⟨i, i.isLt.trans_le hab⟩
  apply Fintype.card_le_of_surjective restrict
  intro f
  let extend : Fin b → F2 := fun j ↦
    if h : j.val < a then f ⟨j, h⟩ else 0
  refine ⟨extend, ?_⟩
  funext i
  simp [restrict, extend, i.isLt]

/-- The accuracy `phaseSeparationThresholdSq k / (32 · 32π²)` required of lower-width generalized
crosses in Phase I. It depends only on `k`, so it can be fixed before the lower-width
Fourier-tail threshold is chosen. -/
def phaseILocalCrossAccuracy (k : ℕ) : ℝ :=
  phaseSeparationThresholdSq k / (32 * (32 * Real.pi ^ 2))

theorem phaseILocalCrossAccuracy_pos (k : ℕ) :
    0 < phaseILocalCrossAccuracy k := by
  unfold phaseILocalCrossAccuracy
  apply div_pos (phaseSeparationThresholdSq_pos k)
  have hpi := Real.pi_pos
  positivity

/-- Parameter choice for Phase I at row width `p` and degree `k`. For every `etaLower > 0` there
are `delta = phaseILocalCrossAccuracy k` and positive `eta ≤ etaLower`, `rho`, `epsilon` that
satisfy, at every degree `j ≤ k`, the inequalities of the constant case, of top-tensor gluing,
of bad-coset density, and of phase separation. -/
theorem exists_phaseIParameters (p k : ℕ) {etaLower : ℝ} (hetaLower : 0 < etaLower) :
    ∃ delta eta rho epsilon : ℝ,
      0 < delta ∧ delta = phaseILocalCrossAccuracy k ∧
      0 < eta ∧ eta ≤ etaLower ∧ 0 < rho ∧ 0 < epsilon ∧
      rho < eta ∧ epsilon < eta ∧
      epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin 2 → F2) : ℝ) * rho < eta ∧
      32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta <
        phaseSeparationThresholdSq 0 ∧
      (∀ j, 0 < j → j ≤ k →
        epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin (max (j + 1) 2) → F2) : ℝ) * rho < eta) ∧
      (∀ j, 0 < j → j ≤ k →
        (epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin 2 → F2) : ℝ) * rho) / eta <
            phaseSeparationThresholdSq j / 4) ∧
      (∀ j, 0 < j → j ≤ k →
        4 * (32 * Real.pi ^ 2 * delta +
          2 * (8 * Real.pi ^ 2 + 2) * eta) <
            phaseSeparationThresholdSq (j - 1)) ∧
      4 * (32 * Real.pi ^ 2 * delta +
        2 * (8 * Real.pi ^ 2 + 2) * eta) < 2 := by
  let A : ℝ := (Fintype.card (NonzeroVector p) : ℝ) *
    (Fintype.card (Fin (k + 2) → F2) : ℝ)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  obtain ⟨delta, eta, rho, epsilon, hdelta, hdeltaDef, heta, hetaLe, hrho, hepsilon,
      hrhoEta, hepsilonEta, hphase, habsolute, hrelative⟩ := exists_phaseIScales
    (phaseSeparationThresholdSq_pos k) hetaLower hA
      (by positivity : 0 < (32 * Real.pi ^ 2 : ℝ))
      (by positivity : 0 < (2 * (8 * Real.pi ^ 2 + 2) : ℝ))
  have hcoefficient {d : ℕ} (hd : d ≤ k + 2) :
      (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin d → F2) : ℝ) ≤ A := by
    unfold A
    gcongr
    exact_mod_cast card_binaryFunctions_mono hd
  have hsum {d : ℕ} (hd : d ≤ k + 2) :
      epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
          (Fintype.card (Fin d → F2) : ℝ) * rho < eta := by
    have hcoefficient' := hcoefficient hd
    have hscaled := mul_le_mul_of_nonneg_right hcoefficient' hrho.le
    nlinarith
  have hbase := hsum (show 2 ≤ k + 2 by omega)
  have herrorNonneg : 0 ≤
      32 * Real.pi ^ 2 * delta + 2 * (8 * Real.pi ^ 2 + 2) * eta := by
    positivity
  have hdeltaAccuracy : delta = phaseILocalCrossAccuracy k := by
    rw [hdeltaDef]
    rfl
  refine ⟨delta, eta, rho, epsilon, hdelta, hdeltaAccuracy, heta, hetaLe, hrho, hepsilon,
    hrhoEta, hepsilonEta, hbase, ?_, ?_, ?_, ?_, ?_⟩
  · have hthreshold := phaseSeparationThresholdSq_antitone (Nat.zero_le k)
    nlinarith
  · intro j hj hjk
    apply hsum
    omega
  · intro j hj hjk
    have hnumerator : epsilon + (Fintype.card (NonzeroVector p) : ℝ) *
        (Fintype.card (Fin 2 → F2) : ℝ) * rho ≤ epsilon + A * rho := by
      have hcoefficient' := hcoefficient (show 2 ≤ k + 2 by omega)
      have hscaled := mul_le_mul_of_nonneg_right hcoefficient' hrho.le
      nlinarith
    have hquotient := div_le_div_of_nonneg_right hnumerator heta.le
    have hthreshold := phaseSeparationThresholdSq_antitone hjk
    exact hquotient.trans_lt (hrelative.trans_le (div_le_div_of_nonneg_right
      hthreshold (by norm_num)))
  · intro j hj hjk
    have hthreshold := phaseSeparationThresholdSq_antitone
      (show j - 1 ≤ k by omega)
    exact hphase.trans_le hthreshold
  · exact hphase.trans_le (phaseSeparationThresholdSq_le_two k)

/-- A common threshold for finitely many widths: if for each width `d ≤ n` some `eta > 0` makes
every sign function with Fourier tail below `eta` lie within `delta` of a generalized cross, then
one `eta > 0` works for all `d ≤ n` simultaneously. -/
theorem exists_common_lowerWidthRobustThreshold
    (n : ℕ) (delta : ℝ)
    (hrobust : ∀ d, d ≤ n → ∃ eta : ℝ, 0 < eta ∧
      ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
        highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
          ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ d, d ≤ n → ∀ (r : ℕ) (f : MatrixSpace d r → Sign),
        highRankTail (fun T ↦ ((f T : Sign) : ℝ)) < eta →
          ∃ G : Cross d r, hammingDistance f (fun T ↦ G T) < delta := by
  induction n with
  | zero =>
      obtain ⟨eta, heta, hzero⟩ := hrobust 0 le_rfl
      refine ⟨eta, heta, ?_⟩
      intro d hd
      have hdZero : d = 0 := by omega
      subst d
      exact hzero
  | succ n ih =>
      obtain ⟨etaBelow, hetaBelow, hbelow⟩ := ih fun d hd ↦
        hrobust d (hd.trans (Nat.le_succ n))
      obtain ⟨etaLast, hetaLast, hlast⟩ := hrobust (n + 1) le_rfl
      let eta := min etaBelow etaLast
      have heta : 0 < eta := by
        dsimp [eta]
        positivity
      refine ⟨eta, heta, ?_⟩
      intro d hd r f htail
      by_cases hdLast : d = n + 1
      · subst d
        apply hlast r f
        exact htail.trans_le (min_le_right _ _)
      · apply hbelow d (by omega) r f
        exact htail.trans_le (min_le_left _ _)

end
end Grassmann.BilinearForms
