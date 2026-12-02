import UniqueGames.ConstantRegime.InfluenceList.Averaged.Overlap
import Invariance.Mossel.LongCode.RelaxedInput
import UniqueGames.InfluenceList.BorellMargin
import UniqueGames.ConstantRegime.InfluenceList.NoCommonExistence

/-!
# Averaging thresholded product-overlap soundness

Some Mossel inputs are naturally stated as a threshold theorem: below a
compatible product-overlap threshold `κ`, a local edge has value at most `σ`.
For averaged outer soundness it is more useful to have a linear bound in the
actual overlap.  This file proves that conversion using the universal local
bound `value ≤ 1`, then feeds it into the averaged product-overlap composition.
-/

namespace Invariance
section
open Invariance.Mossel
open Gaussian

open scoped BigOperators
open UniqueGames
open UniqueGames.ConstantRegime

noncomputable section

/--
A thresholded product-overlap theorem gives a linear product-overlap theorem.

If the local value is at most `σ` whenever the endpoint score overlap is at
most `κ`, and local values are always at most `1`, then
`value ≤ σ + ((1 - σ) / κ) * overlap`.
-/
theorem _root_.UniqueGames.ConstantRegime.exists_productInfluenceLocalBound_of_partitionProductOverlapSoundness
    {q : ℕ} [NeZero q] {ρ σ : ℝ}
    (H : PartitionProductOverlapSoundnessQary q ρ σ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hσ_le_one : σ ≤ 1) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ,
      0 ≤ Λ ∧ LongCodeProductInfluenceLocalBound q ρ σ Λ Ldeg := by
  rcases H with ⟨Ldeg, κ, hκ, hlocal⟩
  let Λ : ℝ := (1 - σ) / κ
  have hΛ_nonneg : 0 ≤ Λ := by
    unfold Λ
    exact div_nonneg (by linarith) (le_of_lt hκ)
  refine ⟨Ldeg, Λ, hΛ_nonneg, ?_⟩
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  let overlap : ℝ :=
    longCodeInfluenceScoreOverlap (q := q) (R := R) Ldeg π h0 h1
  have hoverlap_nonneg : 0 ≤ overlap := by
    exact longCodeInfluenceScoreOverlap_nonneg
      (q := q) (R := R) Ldeg π h0 h1
  by_cases hoverlap_le : overlap ≤ κ
  · have hvalue :=
      hlocal (R := R) π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
        (by simpa [overlap] using hoverlap_le)
    have hpenalty_nonneg : 0 ≤ Λ * overlap :=
      mul_nonneg hΛ_nonneg hoverlap_nonneg
    calc
      longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
          ≤ σ := hvalue
      _ ≤ σ + Λ *
            longCodeInfluenceScoreOverlap (q := q) (R := R) Ldeg π h0 h1 := by
          have : σ ≤ σ + Λ * overlap := by
            linarith
          simpa [overlap] using this
  · have hoverlap_gt : κ < overlap := lt_of_not_ge hoverlap_le
    have hvalue_le_one :
        longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
          ≤ 1 :=
      longCodeTransportedPartitionCrossAcceptance_le_one
        (q := q) (R := R) hρ π h0non h1non h0sum h1sum
    have hscaled :
        1 - σ ≤ Λ * overlap := by
      have hunit_le_div : 1 ≤ overlap / κ := by
        rw [le_div_iff₀ hκ]
        nlinarith [le_of_lt hoverlap_gt]
      calc
        1 - σ = (1 - σ) * 1 := by ring
        _ ≤ (1 - σ) * (overlap / κ) :=
            mul_le_mul_of_nonneg_left hunit_le_div (by linarith)
        _ = Λ * overlap := by
            unfold Λ
            field_simp [ne_of_gt hκ]
    calc
      longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
          ≤ 1 := hvalue_le_one
      _ ≤ σ + Λ *
            longCodeInfluenceScoreOverlap (q := q) (R := R) Ldeg π h0 h1 := by
          simpa [overlap] using (by linarith : 1 ≤ σ + Λ * overlap)

/--
The standard ConstantRegime no-common existence theorem supplies Mossel's
relaxed two-function input.  The only bookkeeping is the q-fiber error split:
asking the ConstantRegime theorem for total local error `q * ε` gives the
fiber benchmark `J_ρ(1/q,1/q) + ε`.
-/
theorem _root_.UniqueGames.ConstantRegime.relaxedMISTNoCommonBound_of_twoFunctionNoCommonExistence
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (H : TwoFunctionNoCommonInfluenceInvarianceExistsQary q ρ) :
    RelaxedMISTNoCommonBoundQary q ρ := by
  refine ⟨?_⟩
  intro ε hε
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hscaled : 0 < (q : ℝ) * ε := mul_pos hq_pos hε
  rcases H hscaled with ⟨L, θ, hθ, hnoCommon⟩
  have hbenchmark :
      longCodeBorellFiberBenchmark q ρ ((q : ℝ) * ε)
        = borellJ (1 / q) (1 / q) ρ + ε := by
    unfold longCodeBorellFiberBenchmark borelGamma
    field_simp [hq_ne]
  refine ⟨L, θ, hθ, ?_⟩
  rw [hbenchmark] at hnoCommon
  exact hnoCommon

section
open UniqueGames.ConstantRegime.PermutationOuter

variable {R : ℕ} [NeZero R] (G : UniqueGames.PermutationOuter R)

/--
Averaged folded soundness from a thresholded product-overlap theorem.

The threshold theorem is first linearized by
`exists_productInfluenceLocalBound_of_partitionProductOverlapSoundness`; the
outer list-soundness budget is then spent on the averaged score overlap.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageFoldedSoundness_finalError_of_partitionProductOverlapSoundness
    {q : ℕ} [NeZero q] {ρ σ η : ℝ}
    (H : PartitionProductOverlapSoundnessQary q ρ σ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hσ_le_one : σ ≤ 1)
    (hη : 0 < η) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ, ∃ ν0 : ℝ,
      0 ≤ Λ ∧
        0 < θ ∧
          0 < ν0 ∧
            ∀ {ν : ℝ} {N : ℕ},
              0 ≤ ν →
              ν ≤ ν0 →
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
              ∀ F : G.FoldedProofFamily q,
                G.foldedInnerValue (q := q) ρ F ≤ σ + η := by
  rcases exists_productInfluenceLocalBound_of_partitionProductOverlapSoundness
      (q := q) (ρ := ρ) (σ := σ) H hρ hσ_le_one with
    ⟨Ldeg, Λ, hΛ, hprod⟩
  let B : ℝ := longCodeInfluenceScoreBudget q Ldeg
  have hB : 0 ≤ B :=
    longCodeInfluenceScoreBudget_nonneg q Ldeg
  have hΛ_one_pos : 0 < Λ + 1 := by
    linarith
  have htarget_pos : 0 < (η / 2) / (Λ + 1) := by
    positivity
  rcases exists_pos_threshold_two_mul_budget_le hB htarget_pos with
    ⟨θ, hθ, hθ_budget⟩
  let ν0 : ℝ := (η / 2) / ((Λ + 1) * (B ^ (2 : ℕ) + 1))
  have hBsq_nonneg : 0 ≤ B ^ (2 : ℕ) := sq_nonneg B
  have hBsq_one_pos : 0 < B ^ (2 : ℕ) + 1 := by
    nlinarith
  have hν0_den_pos : 0 < (Λ + 1) * (B ^ (2 : ℕ) + 1) :=
    mul_pos hΛ_one_pos hBsq_one_pos
  have hν0_pos : 0 < ν0 := by
    unfold ν0
    positivity
  refine ⟨Ldeg, Λ, θ, ν0, hΛ, hθ, hν0_pos, ?_⟩
  intro ν N hν_nonneg hν_le hListSound hN F
  have hbase :=
    foldedInnerValue_le_of_productInfluence_averageListSound (G := G)
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (ν := ν) (Ldeg := Ldeg) (N := N)
      hprod hΛ hListSound F hθ hN
  have hsmallThreshold :
      Λ * ((1 + 1) * B * θ) ≤ η / 2 := by
    have hrewrite : (1 + 1) * B * θ = θ * B + θ * B := by
      ring
    have hsum_nonneg : 0 ≤ θ * B + θ * B :=
      add_nonneg
        (mul_nonneg (le_of_lt hθ) hB)
        (mul_nonneg (le_of_lt hθ) hB)
    have hmul :
        Λ * (θ * B + θ * B) ≤ (Λ + 1) * ((η / 2) / (Λ + 1)) := by
      have hleft :
          Λ * (θ * B + θ * B)
            ≤ (Λ + 1) * (θ * B + θ * B) :=
        mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
      have hright :
          (Λ + 1) * (θ * B + θ * B)
            ≤ (Λ + 1) * ((η / 2) / (Λ + 1)) :=
        mul_le_mul_of_nonneg_left hθ_budget (le_of_lt hΛ_one_pos)
      exact hleft.trans hright
    have hcancel :
        (Λ + 1) * ((η / 2) / (Λ + 1)) = η / 2 := by
      field_simp [ne_of_gt hΛ_one_pos]
    rw [hrewrite]
    simpa [hcancel] using hmul
  have hsmallList :
      Λ * (B ^ (2 : ℕ) * ν) ≤ η / 2 := by
    have hν0_cancel :
        ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν0 = η / 2 := by
      unfold ν0
      field_simp [ne_of_gt hν0_den_pos]
    have hν_scaled :
        ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν ≤ η / 2 := by
      have hmul :=
        mul_le_mul_of_nonneg_left hν_le (le_of_lt hν0_den_pos)
      rw [hν0_cancel] at hmul
      exact hmul
    have hleft_le :
        Λ * (B ^ (2 : ℕ) * ν)
          ≤ ((Λ + 1) * (B ^ (2 : ℕ) + 1)) * ν := by
      nlinarith [hΛ, hν_nonneg, hBsq_nonneg]
    exact hleft_le.trans hν_scaled
  calc
    G.foldedInnerValue (q := q) ρ F
        ≤ σ +
            Λ *
              ((1 + 1) * longCodeInfluenceScoreBudget q Ldeg * θ +
                (longCodeInfluenceScoreBudget q Ldeg) ^ (2 : ℕ) * ν) := hbase
    _ =
        σ + (Λ * ((1 + 1) * B * θ) + Λ * (B ^ (2 : ℕ) * ν)) := by
        simp [B]
        ring
    _ ≤ σ + η := by
        linarith

/--
Averaged folded soundness from Mossel's relaxed two-function/no-common input.

This is the averaged analogue of the pointwise relaxed-MIST endpoint: it keeps
the compatible product overlap averaged over outer edges and spends the list
soundness budget directly on that average.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageFoldedSoundness_finalError_of_relaxedMIST
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : RelaxedMISTNoCommonBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hbenchmark :
      (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2 ≤ 1) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ, ∃ ν0 : ℝ,
      0 ≤ Λ ∧
        0 < θ ∧
          0 < ν0 ∧
            ∀ {ν : ℝ} {N : ℕ},
              0 ≤ ν →
              ν ≤ ν0 →
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
              ∀ F : G.FoldedProofFamily q,
                G.foldedInnerValue (q := q) ρ F
                  ≤ (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
  let ηhalf : ℝ := η / 2
  have hηhalf : 0 < ηhalf := by
    unfold ηhalf
    positivity
  have Hpartition :
      PartitionProductOverlapSoundnessQary q ρ
        ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + ηhalf) :=
    partitionProductOverlapSoundness_of_relaxedMIST
      (q := q) (ρ := ρ) (η := ηhalf) H hηhalf
  rcases exists_averageFoldedSoundness_finalError_of_partitionProductOverlapSoundness
      (G := G) (q := q) (ρ := ρ)
      (σ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + ηhalf)
      (η := ηhalf) Hpartition hρ (by simpa [ηhalf] using hbenchmark)
      hηhalf with
    ⟨Ldeg, Λ, θ, ν0, hΛ, hθ, hν0, hsound⟩
  refine ⟨Ldeg, Λ, θ, ν0, hΛ, hθ, hν0, ?_⟩
  intro ν N hν_nonneg hν_le hListSound hN F
  have hbase := hsound hν_nonneg hν_le hListSound hN F
  calc
    G.foldedInnerValue (q := q) ρ F
        ≤ ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + ηhalf) + ηhalf := hbase
    _ = (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
        unfold ηhalf
        ring

/--
Averaged folded soundness from the actual q-ary two-function no-common
existence theorem.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageFoldedSoundness_finalError_of_twoFunctionNoCommonExistence
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : TwoFunctionNoCommonInfluenceInvarianceExistsQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hbenchmark :
      (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η / 2 ≤ 1) :
    ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ, ∃ ν0 : ℝ,
      0 ≤ Λ ∧
        0 < θ ∧
          0 < ν0 ∧
            ∀ {ν : ℝ} {N : ℕ},
              0 ≤ ν →
              ν ≤ ν0 →
              G.ListSound N ν →
              (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
              ∀ F : G.FoldedProofFamily q,
                G.foldedInnerValue (q := q) ρ F
                  ≤ (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
  exact exists_averageFoldedSoundness_finalError_of_relaxedMIST
    (G := G) (q := q) (ρ := ρ) (η := η)
    (relaxedMISTNoCommonBound_of_twoFunctionNoCommonExistence
      (q := q) (ρ := ρ) H)
    hρ hη hbenchmark

/--
Final averaged YES/NO gap from the actual q-ary no-common influence theorem.

This is the averaged-product analogue of the main long-code endpoint: the
ConstantRegime no-common theorem supplies the local Mossel/MOO analytic input,
the averaged product-overlap argument supplies soundness against all folded
proofs, and the honest dictator proof gives completeness.
-/
theorem _root_.UniqueGames.ConstantRegime.PermutationOuter.exists_averageGapBounds_of_twoFunctionNoCommonExistence_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal epsOut epsFinal : ℝ}
    (H :
      TwoFunctionNoCommonInfluenceInvarianceExistsQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ Λ : ℝ, ∃ θ : ℝ, ∃ ν0 : ℝ,
        0 ≤ Λ ∧
          0 < θ ∧
            0 < ν0 ∧
              ∀ {ν : ℝ} {N : ℕ},
                0 ≤ ν →
                ν ≤ ν0 →
                G.ListSound N ν →
                (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ) →
                  (∃ F : G.FoldedProofFamily q,
                      1 - epsFinal ≤
                        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                    (∀ F : G.FoldedProofFamily q,
                      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                        ≤
                      1 - longCodeBorellPartitionMargin q
                        (longCodeRhoOfAlpha α) epsLocal) := by
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ_unit :
      0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1 :=
    longCodeRhoOfAlpha_unitInterval hα_unit
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsLocal_lt_gap
  have hbenchmark :
      (q : ℝ) * borellJ (1 / q) (1 / q) (longCodeRhoOfAlpha α) +
          epsLocal / 2 ≤ 1 := by
    have hgap :
        (q : ℝ) * borelGamma (longCodeRhoOfAlpha α) (1 / q) +
            epsLocal < 1 := by
      linarith
    have hrewrite :
        (q : ℝ) * borellJ (1 / q) (1 / q) (longCodeRhoOfAlpha α) =
          (q : ℝ) * borelGamma (longCodeRhoOfAlpha α) (1 / q) := by
      simp [borelGamma]
    rw [hrewrite]
    linarith
  rcases exists_averageFoldedSoundness_finalError_of_twoFunctionNoCommonExistence
      (G := G) (q := q) (ρ := longCodeRhoOfAlpha α) (η := epsLocal)
      H hρ_unit hepsLocal_pos hbenchmark with
    ⟨Ldeg, Λ, θ, ν0, hΛ, hθ, hν0, hsound⟩
  refine ⟨hmargin_pos, Ldeg, Λ, θ, ν0, hΛ, hθ, hν0, ?_⟩
  intro ν N hν_nonneg hν_le hListSound hN
  constructor
  · rcases hOuterComplete with ⟨lab, houter⟩
    refine ⟨G.dictatorProofFamily (q := q) lab, ?_⟩
    have hdict :=
      G.dictator_foldedInnerValue_ge_one_sub_losses
        (q := q) (ρ := longCodeRhoOfAlpha α)
        hρ_unit hepsOut lab houter
    have htarget :
        1 - epsFinal ≤
          1 - epsOut -
            longCodeDictatorCompletenessLoss q (longCodeRhoOfAlpha α) := by
      rw [longCodeDictatorCompletenessLoss_rhoOfAlpha_eq]
      linarith
    exact htarget.trans hdict
  · intro F
    have hF := hsound hν_nonneg hν_le hListSound hN F
    have hbench :
        (q : ℝ) * borellJ (1 / q) (1 / q) (longCodeRhoOfAlpha α) +
            epsLocal =
          longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal := by
      unfold longCodeBorellPartitionBenchmark borelGamma
      ring
    have hFbench :
        G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
          ≤
        longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal := by
      rw [← hbench]
      exact hF
    calc
      G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
          ≤
        longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) epsLocal := hFbench
      _ =
        1 - longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal := by
          exact longCodeBorellPartitionBenchmark_eq_one_sub_margin
            q (longCodeRhoOfAlpha α) epsLocal

end

end

end
end Invariance
