import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Max3LIN

/-!
# Affine projection outer gap families from Max-3LIN

Task III reduces the remaining outer-hardness input to two external ingredients:

* bounded-occurrence Max-3LIN hardness over `F₂`, already exposed as
  `BoundedOccurrenceMax3LINHardness`;
* a uniform parallel-repetition theorem for affine projection outers.

The repetition interface is intentionally uniform in the base game.  This is needed because the
gap-family output also carries a source-independent right-degree bound.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

universe u v w

/-- Base projection-game soundness obtained from the F₂ Max-3LIN conversion. -/
def baseProjectionSoundnessF2 (η : ℝ) : ℝ :=
  5 / 6 + η / 3

/-- The fixed Max-3LIN slack used before parallel repetition. -/
def baseProjectionMax3LINSlackF2 : ℝ :=
  1 / 4

theorem baseProjectionSoundnessF2_le_of_le {η η' : ℝ} (hη : η ≤ η') :
    baseProjectionSoundnessF2 η ≤ baseProjectionSoundnessF2 η' := by
  unfold baseProjectionSoundnessF2
  linarith

theorem baseProjectionSoundnessF2_fixed_lt_one :
    baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2 < 1 := by
  norm_num [baseProjectionSoundnessF2, baseProjectionMax3LINSlackF2]

/--
Abstract uniform parallel repetition for affine projection outer games over one fixed field.

The uniform soundness field chooses a single repetition count for all base games with soundness
at most `s0`; this is what lets the resulting gap family keep a uniform right-degree bound.
-/
structure AffineProjectionOuterUniformParallelRepetitionTheorem (q : ℕ) [NeZero q] where
  tensorRepeat :
    ∀ {D : ℕ}, AffineProjectionOuter.{u, v} q D →
      ℕ → Σ D' : ℕ, AffineProjectionOuter.{u, v} q D'
  preservesCompletenessOneMinus :
    ∀ {D : ℕ} (G : AffineProjectionOuter.{u, v} q D) (k : ℕ) {η : ℝ},
      (∃ labU : G.LeftLabeling, ∃ labV : G.RightLabeling,
        1 - η ≤ G.value labU labV) →
      ∃ labU : ((tensorRepeat G k).2).LeftLabeling,
      ∃ labV : ((tensorRepeat G k).2).RightLabeling,
        1 - (k : ℝ) * η ≤ ((tensorRepeat G k).2).value labU labV
  uniformSoundness :
    ∀ {s0 target : ℝ}, s0 < 1 → 0 < target →
      ∃ k : ℕ, ∀ {D : ℕ} (G : AffineProjectionOuter.{u, v} q D),
        (∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
          G.value labU labV ≤ s0) →
        ∀ labU : ((tensorRepeat G k).2).LeftLabeling,
        ∀ labV : ((tensorRepeat G k).2).RightLabeling,
          ((tensorRepeat G k).2).value labU labV ≤ target
  rightDegree :
    ∀ {D : ℕ} (G : AffineProjectionOuter.{u, v} q D) (B k : ℕ),
      G.RightDegreeBound B →
        ((tensorRepeat G k).2).RightDegreeBound (B ^ k)

namespace AffineProjectionOuterUniformParallelRepetitionTheorem

variable {q : ℕ} [NeZero q]

/-- The uniform repetition count supplied by the soundness field at the fixed F₂ base gap. -/
noncomputable def soundnessRepetitionCountF2
    (PR : AffineProjectionOuterUniformParallelRepetitionTheorem 2)
    (target : ℝ) (htarget : 0 < target) : ℕ :=
  Classical.choose
    (PR.uniformSoundness
      (s0 := baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2)
      baseProjectionSoundnessF2_fixed_lt_one htarget)

theorem soundness_of_soundnessRepetitionCountF2
    (PR : AffineProjectionOuterUniformParallelRepetitionTheorem 2)
    (target : ℝ) (htarget : 0 < target)
    {D : ℕ} (G : AffineProjectionOuter.{u, v} 2 D)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
        G.value labU labV ≤ baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2) :
    ∀ labU :
        ((PR.tensorRepeat G (PR.soundnessRepetitionCountF2 target htarget)).2).LeftLabeling,
    ∀ labV :
        ((PR.tensorRepeat G (PR.soundnessRepetitionCountF2 target htarget)).2).RightLabeling,
      ((PR.tensorRepeat G (PR.soundnessRepetitionCountF2 target htarget)).2).value labU labV
        ≤ target := by
  exact Classical.choose_spec
    (PR.uniformSoundness
      (s0 := baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2)
      baseProjectionSoundnessF2_fixed_lt_one htarget)
    G hSound

end AffineProjectionOuterUniformParallelRepetitionTheorem

/--
The Max-3LIN slack used for a requested completeness error and repetition count.

It is capped by the fixed base slack for soundness and by `ε / (2 * (k + 1))` for completeness.
-/
def affineProjectionGapMax3LINEta (ε : ℝ) (k : ℕ) : ℝ :=
  min baseProjectionMax3LINSlackF2 (ε / (2 * ((k : ℝ) + 1)))

theorem affineProjectionGapMax3LINEta_pos {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    0 < affineProjectionGapMax3LINEta ε k := by
  unfold affineProjectionGapMax3LINEta baseProjectionMax3LINSlackF2
  exact lt_min (by norm_num) (div_pos hε (by positivity))

theorem affineProjectionGapMax3LINEta_le_baseSlack (ε : ℝ) (k : ℕ) :
    affineProjectionGapMax3LINEta ε k ≤ baseProjectionMax3LINSlackF2 := by
  unfold affineProjectionGapMax3LINEta
  exact min_le_left _ _

theorem nat_mul_affineProjectionGapMax3LINEta_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (k : ℝ) * affineProjectionGapMax3LINEta ε k ≤ ε := by
  have hη_le :
      affineProjectionGapMax3LINEta ε k ≤ ε / (2 * ((k : ℝ) + 1)) := by
    unfold affineProjectionGapMax3LINEta
    exact min_le_right _ _
  have hk_nonneg : 0 ≤ (k : ℝ) := by positivity
  have hmul_le :
      (k : ℝ) * affineProjectionGapMax3LINEta ε k ≤
        (k : ℝ) * (ε / (2 * ((k : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hη_le hk_nonneg
  have hden_pos : 0 < 2 * ((k : ℝ) + 1) := by positivity
  have hfrac_le : (k : ℝ) / (2 * ((k : ℝ) + 1)) ≤ 1 := by
    have hle : (k : ℝ) ≤ 2 * ((k : ℝ) + 1) := by nlinarith [hk_nonneg]
    exact div_le_one_of_le₀ hle (le_of_lt hden_pos)
  have hmain :
      (k : ℝ) * (ε / (2 * ((k : ℝ) + 1))) ≤ ε := by
    calc
      (k : ℝ) * (ε / (2 * ((k : ℝ) + 1))) =
          ε * ((k : ℝ) / (2 * ((k : ℝ) + 1))) := by
            ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac_le (le_of_lt hε)
      _ = ε := by ring
  exact le_trans hmul_le hmain

namespace BoundedOccurrenceMax3LINHardness

variable {Source : Type w} {IsYes : Source → Prop}

/--
Conditional Task III outer gap family from F₂ bounded-occurrence Max-3LIN hardness and uniform
affine-projection parallel repetition.
-/
def affineProjectionOuterGapReductionFamily
    (H : BoundedOccurrenceMax3LINHardness.{u, v, w} Source IsYes)
    (PR : AffineProjectionOuterUniformParallelRepetitionTheorem.{v, u} 2)
    (hEq_nonempty :
      ∀ (η : ℝ) (hη : 0 < η) (φ : Source), Nonempty (H.reduce η hη φ).Eq) :
    AffineProjectionOuterGapReductionFamily.{v, u, w} 2 Source IsYes where
  reduce ε s hε hs φ :=
    let k := PR.soundnessRepetitionCountF2 s hs
    let η := affineProjectionGapMax3LINEta ε k
    PR.tensorRepeat (H.affineProjectionOuter η (affineProjectionGapMax3LINEta_pos hε k) φ) k
  rightDegreeBound ε s hε hs := by
    let k := PR.soundnessRepetitionCountF2 s hs
    let η := affineProjectionGapMax3LINEta ε k
    let hη : 0 < η := affineProjectionGapMax3LINEta_pos hε k
    refine ⟨(3 * H.occurrenceBound η hη) ^ k, ?_⟩
    intro φ
    change
      ((PR.tensorRepeat (H.affineProjectionOuter η hη φ) k).2).RightDegreeBound
        ((3 * H.occurrenceBound η hη) ^ k)
    exact PR.rightDegree (H.affineProjectionOuter η hη φ)
      (3 * H.occurrenceBound η hη) k
      (H.affineProjectionOuter_rightDegreeBound η hη φ)
  completeness ε s hε hs φ hyes := by
    let k := PR.soundnessRepetitionCountF2 s hs
    let η := affineProjectionGapMax3LINEta ε k
    let hη : 0 < η := affineProjectionGapMax3LINEta_pos hε k
    have hbase :
        ∃ labU : (H.affineProjectionOuter η hη φ).LeftLabeling,
        ∃ labV : (H.affineProjectionOuter η hη φ).RightLabeling,
          1 - η ≤ (H.affineProjectionOuter η hη φ).value labU labV :=
      H.affineProjectionOuter_completeness η hη φ hyes
    rcases PR.preservesCompletenessOneMinus
        (H.affineProjectionOuter η hη φ) k hbase with
      ⟨labU, labV, hrep⟩
    refine ⟨labU, labV, ?_⟩
    change 1 - ε ≤ ((PR.tensorRepeat (H.affineProjectionOuter η hη φ) k).2).value labU labV
    have hketa : (k : ℝ) * η ≤ ε :=
      nat_mul_affineProjectionGapMax3LINEta_le hε k
    exact le_trans (by linarith) hrep
  soundness ε s hε hs φ hno := by
    let k := PR.soundnessRepetitionCountF2 s hs
    let η := affineProjectionGapMax3LINEta ε k
    let hη : 0 < η := affineProjectionGapMax3LINEta_pos hε k
    have : Nonempty (H.reduce η hη φ).Eq := hEq_nonempty η hη φ
    have hbase :
        ∀ labU : (H.affineProjectionOuter η hη φ).LeftLabeling,
        ∀ labV : (H.affineProjectionOuter η hη φ).RightLabeling,
          (H.affineProjectionOuter η hη φ).value labU labV ≤
            baseProjectionSoundnessF2 baseProjectionMax3LINSlackF2 := by
      intro labU labV
      have hsound := H.affineProjectionOuter_soundness η hη φ hno labU labV
      have hη_le := affineProjectionGapMax3LINEta_le_baseSlack ε k
      exact le_trans hsound (baseProjectionSoundnessF2_le_of_le hη_le)
    change
      ∀ labU : ((PR.tensorRepeat (H.affineProjectionOuter η hη φ) k).2).LeftLabeling,
      ∀ labV : ((PR.tensorRepeat (H.affineProjectionOuter η hη φ) k).2).RightLabeling,
        ((PR.tensorRepeat (H.affineProjectionOuter η hη φ) k).2).value labU labV ≤ s
    exact PR.soundness_of_soundnessRepetitionCountF2 s hs
      (H.affineProjectionOuter η hη φ) hbase

end BoundedOccurrenceMax3LINHardness

end

end UniqueGames.ConstantRegime
