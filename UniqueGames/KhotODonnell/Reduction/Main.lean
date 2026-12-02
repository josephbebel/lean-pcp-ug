import UniqueGames.KhotODonnell.Reduction.Soundness

/-!
# Unique Games to Max-Cut-Gain: the value transfer

The reduction behind Theorem 3 of Khot–O'Donnell (*SDP gaps and UGC-hardness for Max-Cut-Gain*,
§5.5), as a single unconditional statement about the constructed
instance (`uniqueGames_maxCutGain_gap`), with its completeness and soundness halves
`koReduction_completeness` and `koReduction_soundness`.

It has the same shape as `UniqueGames.uniqueGames_max3Lin_gap` (`UniqueGames.Basic`): a
**pointwise value transfer** for one explicit map, with the parameters existentially quantified
and nothing claimed about NP-hardness or polynomial time.
`UniqueGames.DKKMS.GapReduces` carries no computability requirement, so a `GapReduces` statement
could be discharged with no Khot–O'Donnell content at all; the mathematical content is in the two
implications stated here.

In cut fraction, the completeness threshold is `1/2 + ε/8` at outer value `1/2` and the soundness
threshold is `1/2 + koGoodThreshold ε = 1/2 + Θ(ε/log(1/ε))`, so the gap is the `Θ(log(1/ε))`
factor that matches the Charikar–Wirth algorithm.

The soundness argument uses the Rademacher lower-tail estimate
`Probability.exists_rademacher_lower_tail`.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {R D : ℕ} (G : LongCodeOuter R D) [Nonempty G.U] [NeZero D] [DecidableEq G.V]

/-- **Completeness of the reduction.**  An outer labelling of value at least `1/2` yields a cut of
the constructed Max-Cut-Gain instance with value at least `1/2 + ε/8`. -/
theorem koReduction_completeness {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : 1 / 2 ≤ longCodeOuterValue G labU labV) :
    ∃ t : KOVertex G → Bool,
      1 / 2 + eps / 8 ≤ (koOperator eps G heps0 heps1).cutFraction t :=
  ⟨koDictatorCut G labV, koCutFraction_ge_of_half eps G labU labV heps0 heps1 hval⟩

/-- **Soundness of the reduction.**  A cut of the constructed instance with value at least
`1/2 + koGoodThreshold ε` yields an outer labelling (`labU`, `labV`) of value at least
`koGamma ε`. -/
theorem koReduction_soundness [NeZero R] {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (heps1 : eps ≤ 1 / 2) (t : KOVertex G → Bool)
    (hcut : 1 / 2 + koGoodThreshold eps
      ≤ (koOperator eps G (le_of_lt heps) heps1).cutFraction t) :
    ∃ labU : G.U → Fin R, ∃ labV : G.V → Fin R,
      koGamma eps ≤ longCodeOuterValue G labU labV := by
  refine exists_outerLabeling_of_avgGain_gt G heps heps' t ?_
  rw [← koOperator_gain_eq_cloud eps G (le_of_lt heps) heps1 t]
  have h := (koOperator eps G (le_of_lt heps) heps1).cutFraction_eq_half_add_half_gain t
  linarith

/-- The soundness constant `koGamma ε` is positive for `0 < ε ≤ 1/100`.  It depends only on `ε`
(through `koSoundnessConst` and `log(1/ε)`), never on the outer instance. -/
theorem koGamma_pos {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100) : 0 < koGamma eps := by
  have hL0 : 0 < Real.log (1 / eps) := Real.log_pos ((one_lt_div heps).mpr (by linarith))
  have hCpos := koSoundnessConst_pos
  have hθ : 0 < koInflThreshold eps := by unfold koInflThreshold; positivity
  have hβ : 0 < koGoodThreshold eps := by unfold koGoodThreshold; positivity
  have hMpos : 0 < koListBound eps := by
    unfold koListBound
    exact Nat.ceil_pos.mpr (by positivity)
  have hM : (0 : ℝ) < (koListBound eps : ℝ) := by exact_mod_cast hMpos
  unfold koGamma
  positivity

/-- **Unique Games to Max-Cut-Gain.**  For `0 < ε ≤ 1/100` there is `γ > 0` such that, for every
left-regular outer unique game `G`: if some labelling has value at least `1/2`, then
`koOperator ε G` has a cut of fraction at least `1/2 + ε/8`; and if `koOperator ε G` has a cut of
fraction at least `1/2 + koGoodThreshold ε` (`= 1/2 + Θ(ε/log(1/ε))`), then some labelling of `G`
has value at least `γ`. -/
theorem uniqueGames_maxCutGain_gap {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {R D : ℕ} [NeZero R] (G : LongCodeOuter R D) [Nonempty G.U] [NeZero D] [DecidableEq G.V],
        (∀ labU labV, 1 / 2 ≤ longCodeOuterValue G labU labV →
          ∃ t : KOVertex G → Bool,
            1 / 2 + eps / 8
              ≤ (koOperator eps G (le_of_lt heps) (by linarith)).cutFraction t)
        ∧ (∀ t : KOVertex G → Bool,
            1 / 2 + koGoodThreshold eps
              ≤ (koOperator eps G (le_of_lt heps) (by linarith)).cutFraction t →
            ∃ labU labV, γ ≤ longCodeOuterValue G labU labV) := by
  refine ⟨koGamma eps, koGamma_pos heps heps', ?_⟩
  intro R D _ G _ _ _
  refine ⟨fun labU labV hval => ?_, fun t hcut => ?_⟩
  · exact koReduction_completeness G (le_of_lt heps) (by linarith) labU labV hval
  · exact koReduction_soundness G heps heps' (by linarith) t hcut

end

end UniqueGames.KhotODonnell
