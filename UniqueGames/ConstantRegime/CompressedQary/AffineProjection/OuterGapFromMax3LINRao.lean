import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterGapFromMax3LIN
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterTensor

/-!
# Rao-instantiated affine projection outer gap families

This file removes the remaining abstract parallel-repetition input from the bounded-occurrence
Max-3LIN to affine-projection outer route.  It uses the concrete tensor repetition construction
for affine projection outers together with Rao's sharp all-`n` parallel repetition theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v w

/-- The fixed base soundness gap after Max-3LIN is converted to an affine projection outer. -/
def baseProjectionGapF2 : ℝ :=
  1 - baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2

theorem baseProjectionGapF2_pos : 0 < baseProjectionGapF2 := by
  unfold baseProjectionGapF2
  exact sub_pos.mpr baseProjectionSoundnessF2_fixed_lt_one

theorem baseProjectionGapF2_le_one : baseProjectionGapF2 ≤ 1 := by
  unfold baseProjectionGapF2
  have hnonneg : 0 ≤ baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2 := by
    norm_num [baseProjectionSoundnessF2, baseProjectionMax3LINSlackF2]
  linarith

theorem one_sub_baseProjectionGapF2 :
    1 - baseProjectionGapF2 =
      baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2 := by
  rw [baseProjectionGapF2]
  ring

/-- A Rao repetition count for the fixed F2 base affine-projection gap. -/
noncomputable def affineProjectionOuterRaoRepetitionCountF2
    (target : ℝ) (htarget : 0 < target) : ℕ :=
  Classical.choose
    (Games.Rao.exists_raoTheorem4Sharp_real_pow_le
      (ε := baseProjectionGapF2) (δ := target)
      baseProjectionGapF2_pos baseProjectionGapF2_le_one htarget)

theorem affineProjectionOuterRaoRepetitionCountF2_spec
    (target : ℝ) (htarget : 0 < target) :
    (1 - baseProjectionGapF2 / 2) ^
        (Games.Rao.raoTheorem4SharpRealAlpha * baseProjectionGapF2 *
          (affineProjectionOuterRaoRepetitionCountF2 target htarget : ℝ)) ≤
      target := by
  exact Classical.choose_spec
    (Games.Rao.exists_raoTheorem4Sharp_real_pow_le
      (ε := baseProjectionGapF2) (δ := target)
      baseProjectionGapF2_pos baseProjectionGapF2_le_one htarget)

namespace BoundedOccurrenceMax3LINHardness

variable {Source : Type w} {IsYes : Source → Prop}

/--
Concrete Task III outer gap family from bounded-occurrence Max-3LIN hardness and Rao parallel
repetition.

The only remaining side condition is the mild nonemptiness of the equation set emitted by the
Max-3LIN reduction; it is needed so the edge-sampled parallel-repetition value is the ordinary
uniform value over a nonempty incidence space.
-/
def affineProjectionOuterGapReductionFamilyRao
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (hEq_nonempty :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source), Nonempty (H.reduce η hη φ).Eq) :
    AffineProjectionOuterGapReductionFamily.{v, u, w} 2 Source IsYes where
  reduce ε s hε hs φ :=
    let k := affineProjectionOuterRaoRepetitionCountF2 s hs
    let η := affineProjectionGapMax3LINEta ε k
    let hη : 0 < η := affineProjectionGapMax3LINEta_pos hε k
    ⟨AffineProjectionOuter.tensorEdgeDim 3 k,
      (H.affineProjectionOuter η hη φ).tensorRepeat k⟩
  rightDegreeBound ε s hε hs := by
    let k := affineProjectionOuterRaoRepetitionCountF2 s hs
    let η := affineProjectionGapMax3LINEta ε k
    let hη : 0 < η := affineProjectionGapMax3LINEta_pos hε k
    refine ⟨(3 * H.occurrenceBound η hη) ^ k, ?_⟩
    intro φ
    change
      ((H.affineProjectionOuter η hη φ).tensorRepeat k).RightDegreeBound
        ((3 * H.occurrenceBound η hη) ^ k)
    exact (H.affineProjectionOuter η hη φ).tensorRepeat_rightDegreeBound
      (H.affineProjectionOuter_rightDegreeBound η hη φ)
  completeness ε s hε hs φ hyes := by
    let k := affineProjectionOuterRaoRepetitionCountF2 s hs
    let η := affineProjectionGapMax3LINEta ε k
    let hη : 0 < η := affineProjectionGapMax3LINEta_pos hε k
    let : Nonempty (H.affineProjectionOuter η hη φ).U := by
      change Nonempty (H.reduce η hη φ).Eq
      exact hEq_nonempty η hη φ
    have hbase :
        ∃ labU : (H.affineProjectionOuter η hη φ).LeftLabeling,
        ∃ labV : (H.affineProjectionOuter η hη φ).RightLabeling,
          1 - η ≤ (H.affineProjectionOuter η hη φ).value labU labV :=
      H.affineProjectionOuter_completeness η hη φ hyes
    rcases AffineProjectionOuter.tensorRepeat_preservesCompletenessOneMinus
        (G := H.affineProjectionOuter η hη φ) (n := k) hbase with
      ⟨labU, labV, hrep⟩
    refine ⟨labU, labV, ?_⟩
    change
      1 - ε ≤
        ((H.affineProjectionOuter η hη φ).tensorRepeat k).value labU labV
    have hketa : (k : ℝ) * η ≤ ε :=
      nat_mul_affineProjectionGapMax3LINEta_le hε k
    exact le_trans (by linarith) hrep
  soundness ε s hε hs φ hno := by
    let k := affineProjectionOuterRaoRepetitionCountF2 s hs
    let η := affineProjectionGapMax3LINEta ε k
    let hη : 0 < η := affineProjectionGapMax3LINEta_pos hε k
    let : Nonempty (H.affineProjectionOuter η hη φ).U := by
      change Nonempty (H.reduce η hη φ).Eq
      exact hEq_nonempty η hη φ
    have hbase :
        ∀ labU : (H.affineProjectionOuter η hη φ).LeftLabeling,
        ∀ labV : (H.affineProjectionOuter η hη φ).RightLabeling,
          (H.affineProjectionOuter η hη φ).value labU labV ≤
            1 - baseProjectionGapF2 := by
      intro labU labV
      have hsound := H.affineProjectionOuter_soundness η hη φ hno labU labV
      have hη_le := affineProjectionGapMax3LINEta_le_baseSlack ε k
      calc
        (H.affineProjectionOuter η hη φ).value labU labV ≤
            baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2 :=
          le_trans hsound (baseProjectionSoundnessF2_le_of_le hη_le)
        _ = 1 - baseProjectionGapF2 := by
          rw [one_sub_baseProjectionGapF2]
    intro labU labV
    change
      ((H.affineProjectionOuter η hη φ).tensorRepeat k).value labU labV ≤ s
    exact le_trans
      (AffineProjectionOuter.tensorRepeat_soundness_theorem4_sharp_real_exp_of_ordinarySound
        (G := H.affineProjectionOuter η hη φ) (n := k)
        baseProjectionGapF2_pos hbase labU labV)
      (affineProjectionOuterRaoRepetitionCountF2_spec s hs)

end BoundedOccurrenceMax3LINHardness

end

end UniqueGames.ConstantRegime
