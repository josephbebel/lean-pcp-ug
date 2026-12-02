import UniqueGames.BKS.Chart.DecoderTransport
import UniqueGames.BKS.GrassmannTest.FixedFlagAveraging
import UniqueGames.BKS.Chart.NiceSets

/-!
# Regularizing a decoded shortcode interval to a fixed Grassmann flag

The decoder transport of Barak–Kothari–Steurer (BKS)
(`quarter_mul_decoderDensity_le_intervalAgreement`) gives agreement on the Grassmann interval cut
out by the left and right constraints of a nice set.  The complexity of that interval is at most
the number of constraints, so flag averaging (`exists_fixedFlag_avgOn_ge_of_complexity_le`)
selects a zoom-in of dimension exactly `R` and a zoom-out of codimension exactly `R`, as required
by the main hypothesis of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), without losing any further
density.
-/

noncomputable section

namespace UniqueGames.BKS

open ConstantRegime Grassmann.Pseudorandom DKKMS

open Boolean Grassmann
open Classical in
/-- **BKS decoder-to-fixed-flag transport.**  If `T` is a nonempty nice set of complexity at most
`R`, with `R ≤ ell` and `R ≤ m`, there are subspaces `Q ≤ W` with `dim Q = R` and
`dim W = ell + m - R` on whose zoom window the assignment agrees with the restriction of the
ambient decoder functional at rate at least a quarter of the shortcode decoder density. -/
theorem exists_fixedFlag_agrWith_ge_decoderDensity
    {ell m R : ℕ} (T : NiceSet ell m) (hT : Nonempty T.Carrier)
    (hcomplex : T.complexity ≤ R)
    (hRell : R ≤ ell) (hRtail : R + ell ≤ ell + m)
    (F : Assignment ell (ChartAmbient ell m))
    (z : Fin m → F2) (u : Fin ell → F2) :
    ∃ Q W : Submodule F2 (ChartAmbient ell m),
      Q ≤ W ∧ Module.finrank F2 Q = R ∧
        Module.finrank F2 W = ell + m - R ∧
          (1 : ℝ) / 4 * decoderDensity T (chartLabeling F) z u ≤
            agrWith F Q
              ⟨W, globalRes (rightConstraintFunctional z u) W⟩ := by
  let A := leftConstraintSpan T.left
  let B := rightConstraintKernel T.right
  let g := rightConstraintFunctional z u
  let indicator : GrVertex ell (ChartAmbient ell m) → ℝ := fun L =>
    if F L = globalRes g L.1 then 1 else 0
  let M : T.Carrier := Classical.choice hT
  have hM := (NiceSet.Holds_iff T M.1).mp M.2
  have hAB : A ≤ B := by
    dsimp only [A, B]
    exact hM.2.trans hM.1
  have hintervalComplexity :
      Module.finrank F2 A + submoduleCodim B ≤ R := by
    have hleft := finrank_leftConstraintSpan_le T.left
    have hright := submoduleCodim_rightConstraintKernel_le T.right
    dsimp only [A, B]
    unfold NiceSet.complexity at hcomplex
    omega
  have hV : Module.finrank F2 (ChartAmbient ell m) = ell + m := by
    simp [ChartAmbient]
  obtain ⟨Q, W, hQW, hQ, hW, hflag⟩ :=
    exists_fixedFlag_avgOn_ge_of_complexity_le
      hV hAB hintervalComplexity hRell hRtail indicator
  refine ⟨Q, W, hQW, hQ, hW, ?_⟩
  have hdecoder :
      (1 : ℝ) / 4 * decoderDensity T (chartLabeling F) z u ≤
        Probability.avgOn (zoom ell A B) indicator := by
    simpa only [A, B, g, indicator, zoom_eq_grSlice] using
      quarter_mul_decoderDensity_le_intervalAgreement T hT F z u
  calc
    (1 : ℝ) / 4 * decoderDensity T (chartLabeling F) z u ≤
        Probability.avgOn (zoom ell A B) indicator := hdecoder
    _ ≤ Probability.avgOn (zoom ell Q W) indicator := hflag
    _ = agrWith F Q ⟨W, globalRes g W⟩ := by
      unfold agrWith
      apply avgOn_congr
      intro L hL
      have hLW : (L : Submodule F2 (ChartAmbient ell m)) ≤ W :=
        (mem_zoom.1 hL).2
      dsimp only [indicator]
      rw [agreesWith, dite_eq_left hLW, resLE_globalRes]
      -- the two `if`s carry different `Decidable` instances, so `rw` cannot close this by `rfl`
      congr 1

end UniqueGames.BKS
