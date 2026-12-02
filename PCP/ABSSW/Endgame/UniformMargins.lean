import PCP.ABSSW.Endgame.ParameterSelection

/-!
# A uniform rejection threshold for corrected Algorithm 8

At interpolation arity six, the field/grid bound controls the degree losses
uniformly. The remaining error terms are at most fixed multiples of the
global rejection rate.
-/

namespace PCP.ABSSW

noncomputable section

/-- A fixed soundness gap for the corrected Section 7 verifier with `c = 6`. -/
def section7SoundnessGap : ℝ := 1 / 1000000000000000000000

theorem section7SoundnessGap_pos : 0 < section7SoundnessGap := by
  norm_num [section7SoundnessGap]

theorem newLDTTheorem41Budget_six_le {rho G : ℝ}
    (hrho : rho ≤ 1) (hG : 0 ≤ G) :
    newLDTTheorem41Budget 6 rho G ≤ 1000000000 * G := by
  have he : newLDTTheorem41Budget 6 rho G = 369 * G + 516610332 * (rho * G) := by
    norm_num [newLDTTheorem41Budget]
    ring
  have hm : rho * G ≤ G := mul_le_of_le_one_left hG hrho
  rw [he]
  linarith only [hm, hG]

theorem newLCFixedPointFailureBound_six_le {F : Type*} [Fintype F]
    (b : ℕ) {R delta : ℝ} (hR : 0 ≤ R) :
    newLCFixedPointFailureBound (F := F) 6 b R delta ≤
      3000000000 * R + 2 * delta + (b : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  let rho : ℝ := ((Fintype.card F - 7 : ℕ) : ℝ) / Fintype.card F
  have hrho : rho ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast Nat.sub_le (Fintype.card F) 7
  have he : newLCFixedPointFailureBound (F := F) 6 b R delta =
      3 * newLDTTheorem41Budget 6 rho R - 138 * R + 2 * delta +
        (b : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
    norm_num [newLCFixedPointFailureBound, newLDTTheorem41Budget, rho]
    ring
  rw [he]
  linarith only [newLDTTheorem41Budget_six_le hrho hR, hR]

/-- Bound all degree losses in the corrected endgame by fractions independent of the
sizes of the field and grid. -/
theorem algorithm8Corrected_degreeRatios_le {q b p h : ℕ}
    (hq : 12 * b + 4 * p * h + 2 ≤ q) :
    (b : ℝ) / (q : ℝ) ≤ 1 / 4 ∧
      (b : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1 / 8 ∧
      ((p * h : ℕ) : ℝ) / (q : ℝ) ≤ 1 / 4 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqm : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < q - 1 by omega)
  have hb : 4 * b ≤ q := by omega
  have hb' : 8 * b ≤ q - 1 := by omega
  have hp : 4 * (p * h) ≤ q := by
    rw [mul_assoc 4 p h] at hq
    omega
  refine ⟨(div_le_iff₀ hq0).2 ?_, (div_le_iff₀ hqm).2 ?_, (div_le_iff₀ hq0).2 ?_⟩
  · have hbR : 4 * (b : ℝ) ≤ q := by exact_mod_cast hb
    linarith only [hbR]
  · have hbR : 8 * (b : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hb'
    linarith only [hbR]
  · have hpR : 4 * ((p * h : ℕ) : ℝ) ≤ q := by exact_mod_cast hp
    linarith only [hpR]

/-- Every rejection rate at most the fixed Section 7 gap satisfies the checked numerical
margins. The field/grid hypothesis is the same one used for the pointwise gap. -/
theorem algorithm8CorrectedFiniteExactMargins_of_le_section7SoundnessGap
    {F : Type*} [Fintype F] (d edgeDegree : ℕ) (H : Finset F)
    (hcard :
      12 * (4 * 6 * d) +
          4 * max (max (4 * 6 * d) (12 * 6 * d))
            (max (4 * 6 * d) (edgeDegree + 12 * 6 * d)) * H.card + 2 ≤
        Fintype.card F)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G ≤ section7SoundnessGap) :
    algorithm8CorrectedFiniteExactMargins (F := F) 6 d edgeDegree H G := by
  let q := Fintype.card F
  let b := 4 * 6 * d
  let pv := max b (12 * 6 * d)
  let pp := max b (edgeDegree + 12 * 6 * d)
  let rho : ℝ := ((q - 7 : ℕ) : ℝ) / q
  let M := newLDTTheorem41Budget 6 rho G
  let S := 2 * (G + G / (1 / 20 : ℝ) + 4 * M) + G
  let base := (b : ℝ) / ((q - 1 : ℕ) : ℝ)
  let L := newLCFixedPointFailureBound (F := F) 6 b S (2 * S)
  have hcard' : 12 * b + 4 * max pv pp * H.card + 2 ≤ q := hcard
  obtain ⟨hb, hb', hp⟩ := algorithm8Corrected_degreeRatios_le hcard'
  have hpv : ((pv * H.card : ℕ) : ℝ) / (q : ℝ) ≤ 1 / 4 := by
    exact (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_right H.card (le_max_left pv pp)) (by positivity)).trans hp
  have hpp : ((pp * H.card : ℕ) : ℝ) / (q : ℝ) ≤ 1 / 4 := by
    exact (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_right H.card (le_max_right pv pp)) (by positivity)).trans hp
  have hrho : rho ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast Nat.sub_le q 7
  have hM0 : 0 ≤ M := by
    dsimp [M, rho, newLDTTheorem41Budget]
    positivity
  have hM : M ≤ 1000000000 * G := newLDTTheorem41Budget_six_le hrho hG
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hS : S ≤ 10000000000 * G := by
    dsimp [S]
    linarith only [hM, hG]
  have hL : L ≤ 4000000000 * S + base := by
    dsimp only [L, base]
    linarith only [newLCFixedPointFailureBound_six_le (F := F) b (delta := 2 * S) hS0, hS0]
  have hbase : base ≤ 1 / 8 := hb'
  have hbudget : 2 * (S + L + 2 * S) < (3 : ℝ) / 4 := by
    have hbound : 2 * (S + L + 2 * S) ≤ 100000000000000000000 * G + 1 / 4 := by
      linarith only [hL, hS, hbase, hG]
    unfold section7SoundnessGap at hsmall
    linarith only [hbound, hsmall]
  have hclaim : 2 * (G + 6 * (3 * G + G / (1 / 20 : ℝ) + 4 * M)) < 3 / 4 := by
    unfold section7SoundnessGap at hsmall
    linarith only [hM, hsmall]
  rw [algorithm8CorrectedFiniteExactMargins]
  change 4 * M ≤ 1 / 100000 ∧
    2 * (G + 6 * (3 * G + G / (1 / 20 : ℝ) + 4 * M)) < 1 - (b : ℝ) / q ∧
    2 * (S + L) < 1 - (b : ℝ) / q ∧
    2 * (S + L + 2 * S) < 1 - ((pv * H.card : ℕ) : ℝ) / q ∧
    2 * (S + L + 2 * S) < 1 - ((pp * H.card : ℕ) : ℝ) / q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold section7SoundnessGap at hsmall
    linarith only [hM, hsmall]
  · linarith only [hclaim, hb]
  · linarith only [hbudget, hS0, hb]
  · linarith only [hbudget, hpv]
  · linarith only [hbudget, hpp]

end

end PCP.ABSSW
