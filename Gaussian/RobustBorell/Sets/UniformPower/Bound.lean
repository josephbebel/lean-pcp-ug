import Gaussian.RobustBorell.Sets.CorrelationTransfer
import Gaussian.RobustBorell.Sets.UniformPower.Constants
import Gaussian.RobustBorell.Sets.UniformPower.LargeScale
import Gaussian.RobustBorell.Sets.UniformPower.ScaleSetup
import Gaussian.RobustBorell.Sets.UniformPower.SmallScaleSetup
import Gaussian.RobustBorell.Sets.UniformPower.SmallBranches
import Gaussian.RobustBorell.Sets.UniformPower.Setup
import Gaussian.RobustBorell.PaperMoment.Witness.TimeRevBounds
import Gaussian.RobustBorell.Assembly.DegenerateSlopeExclusion
import Gaussian.RobustBorell.Sets.UniformFacts
import Gaussian.RobustBorell.TimeReversal.PowerBounds

/-!
# The robust Borell inequality for sets with exponent `1/4 - ε`

This file proves the set case of Theorem 1.5 of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*: for every `0 < ε < 1/4` there are `ρ0 < 1` and `C > 0` such that every
measurable `A` with `γ(A) = 1/2` and noise stability deficit `δ > 0` at correlation
`ρ ∈ (ρ0, 1)` has a halfspace `H` with `γ(H) = 1/2` and

`γ(A △ H) ≤ C * (δ / √(1-ρ))^(1/4 - ε)`.

With `X = δ / √(1-ρ)`, the case `X > Xcut` is absorbed into `C` (`γ(A △ H) ≤ 1`). For small `X`
the proof changes the correlation to `θ ∈ [sin(ε/2), sin ε]`
(`robust_gaussian_stability_set_change_rho_explicitBranchWitnessKminMixed`) and bounds each case of
the time-reversal conclusion by `C * X^(1/4 - ε)`; the case of small noise stability at `θ` is
impossible for `X ≤ Xcut`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

/-!
## The uniform bound
-/

set_option maxHeartbeats 1000000

/-- Theorem 1.5 of Mossel–Neeman for sets: for `0 < ε < 1/4` there are `ρ0 < 1` and `C > 0` such
that for every `n`, every measurable `A ⊆ ℝⁿ` with `γ(A) = 1/2`, every `ρ` with `ρ0 < ρ < 1` and
`0 < ρ`, and every `δ > 0` with `S_ρ(A) ≥ J(1/2, 1/2; ρ) - δ`, there is a halfspace
`H = {x | ⟪a, x⟫ ≥ b}` with `γ(H) = 1/2` and `γ(A △ H) ≤ C * (δ / √(1-ρ))^(1/4 - ε)`. -/
theorem robust_gaussian_stability_set_borellTex_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {A : Set (Fin n → ℝ)} {ρ δ : ℝ},
        MeasurableSet A →
          gaussianMeasure' n A = (1 / 2 : ℝ) →
            ρ0 < ρ →
              (0 < ρ ∧ ρ < 1) →
                0 < δ →
                  gaussianNoiseStabilitySet (n := n) A ρ ≥
                      borellJ (1/2) (1/2) ρ - δ →
                    ∃ a : Fin n → ℝ, ∃ b : ℝ,
                      gaussianMeasure' n {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} = (1 / 2 : ℝ) ∧
                      gaussianMeasure' n
                          (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
                        C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) := by
  classical
  let ρ0 : ℝ := UniformPower.rho0 ε
  let q : ℝ := UniformPower.q ε
  let p : ℝ := UniformPower.p ε
  -- The cutoff `Xcut` on `X = δ/√(1-ρ)`; below it the third case is impossible.
  let gap : ℝ := UniformPower.gap ε
  let Xcut : ℝ := UniformPower.xcut ε
  let Cbig : ℝ := UniformPower.cbig ε
  let Csame : ℝ := UniformPower.csame ε
  let Cab : ℝ := UniformPower.cab ε
  set C : ℝ := UniformPower.c ε with hC_def
  let setup : UniformPowerFactPack ε := uniformPower_factPack hε hε_lt
  have hp_pos : 0 < p := by
    simpa [p, setup] using setup.hp_pos
  have hp0 : 0 ≤ p := le_of_lt hp_pos
  have hp_le_one : p ≤ 1 := by
    simpa [p, setup] using setup.hp_le_one
  have hq_pos : 0 < q := by
    simpa [q, setup] using setup.hq_pos
  have hq0 : 0 ≤ q := le_of_lt hq_pos
  have hscale_pos : 0 < RobustSetBorell.closeTRScaleConst ε := by
    simpa [setup] using setup.hscale_pos
  have hclose_pos : 0 < RobustSetBorell.closeTRConst ε := by
    simpa [setup] using setup.hclose_pos
  have hKpos : 0 < RobustSetBorell.Ktrans := RobustSetBorell.Ktrans_pos
  have hgap_pos : 0 < gap := by
    simpa [gap, setup] using setup.hgap_pos
  have hXcut_pos : 0 < Xcut := by
    simpa [Xcut, setup] using setup.hXcut_pos
  have hXcut_le_crit :
      Xcut ≤
        (((gap / 2) /
              (RobustSetBorell.closeTRConst ε * (RobustSetBorell.Ktrans ^ p))) ^ (1 / p) : ℝ) := by
    simpa [Xcut, gap, p, setup] using setup.hXcut_le_crit
  have hCbig_pos : 0 < Cbig := by
    simpa [Cbig, setup] using setup.hCbig_pos
  refine ⟨ρ0, C, ?_, ?_, ?_⟩
  · dsimp [ρ0]
    simpa [UniformPower.rho0, setup] using setup.hrho0_lt_one
  · have hCbig_le : Cbig ≤ C := by
      simpa [hC_def, Cbig, C] using UniformPower.cbig_le_c ε
    exact lt_of_lt_of_le hCbig_pos hCbig_le
  · intro n A ρ δ hA hμ hρ0 hρ hδ hnear
    have hε_piDiv2 : ε < Real.pi / 2 :=
      RobustSetBorell.eps_lt_pi_div_two_of_lt_quarter (hε_lt := hε_lt)
    let scale : NormalizedScaleData ρ δ := normalizedScaleData hρ hδ
    let X : ℝ := scale.X
    have hX0 : 0 ≤ X := by simpa [X, scale] using scale.hX0
    have hXpos : 0 < X := by simpa [X, scale] using scale.hXpos
    -- Large scale, `Xcut < X`: absorbed by `Cbig`.
    by_cases hXcut : Xcut < X
    · -- `1 ≤ C * X^q`, independent of the halfspace.
      have hC_le : 1 ≤ C * X ^ q := by
        have hmain :=
          UniformPower.one_le_c_mul_rpow_of_xcut_lt
            (ε := ε) (X := X) hε hε_lt hX0 (by simpa [Xcut] using hXcut)
        simpa [hC_def, Xcut, q, C] using hmain
      rcases
        exists_halfspace_bound_largeScale (C := C) (X := X) (q := q) hC_le hμ with
        ⟨a, b, hμB, hsymm⟩
      refine ⟨a, b, hμB, ?_⟩
      simpa [X, q, UniformPower.q, scale.hX_def] using hsymm
    · -- Small scale: change the correlation to `θ` and apply the set theorem at `θ`.
      have hX_le : X ≤ Xcut := le_of_not_gt hXcut
      let d : SmallScaleBranchData n A ε ρ δ :=
        smallScale_branch_data
          (hε := hε) (hε_lt := hε_lt) (hA := hA) (hμ := hμ)
          (hρ0 := by simpa [ρ0] using hρ0) (hρ := hρ) (hδ := hδ) (hnear := hnear)
      have hδθ_le : d.δθ ≤ RobustSetBorell.Ktrans * X :=
        d.deltaTransfer_le hρ hδ (by simpa [X, scale] using scale.hX_def)
      have hδθ_half : d.δθ ≤ (1 / 2 : ℝ) :=
        d.deltaTransfer_half hX_le hδθ_le
      have hδθ_gap : d.δθ ≤ gap / 2 := by
        simpa [gap] using d.deltaTransfer_gap hX_le hδθ_le
      have hcloseTR_le : d.εcloseTR ≤ RobustSetBorell.closeTRConst ε * d.δθ ^ p := by
        simpa [p] using
          d.closeTR_le
            (hε := hε) (hε_lt := hε_lt) (hε_piDiv2 := hε_piDiv2)
            (hscale_pos := hscale_pos) (hδθ_half := hδθ_half)
      have hεclose_gap : d.εcloseTR ≤ gap / 2 := by
        simpa [gap, p] using
          d.closeTR_gap
            (hε := hε) (hp_pos := by simpa [p] using hp_pos)
            (hX0 := hX0) (hX_le := hX_le) (hclose_pos := hclose_pos)
            (hδθ_le := hδθ_le) (hcloseTR_le := by simpa [p] using hcloseTR_le)

      rcases d.hbranches with hsame | hrest
      · rcases hsame with ⟨hs_eq, hL2, hsymm⟩
        have hC_le : Csame ≤ C := by
          simpa [hC_def, Csame] using UniformPower.csame_le_c ε
        refine ⟨d.a, d.b, d.hμB, ?_⟩
        have hsame_bound :
            gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, d.a i * x i ≥ d.b}) ≤
              Csame * X ^ q := by
          exact sameTime_branch_bound
            (hε := hε) (hε_lt := hε_lt) (hε_piDiv2 := hε_piDiv2)
            (hθwin := d.hθwin) (hX0 := hX0) (hδθ_pos := d.hδθ_pos) (hδθ_half := hδθ_half)
            (hclose_pos := hclose_pos) (hcloseTR_le := hcloseTR_le) (hδθ_le := hδθ_le)
            (hsymm := by simpa [section6TimeRevRHS] using hsymm)
        -- `Y` names `X ^ q` so that it is not unfolded.
        let Y : ℝ := X ^ q
        have hY0 : 0 ≤ Y := by
          dsimp [Y]
          exact Real.rpow_nonneg hX0 q
        have hCX : Csame * Y ≤ C * Y := by
          simpa [hC_def, C, UniformPower.c, Csame, Y, q] using
            UniformPower.mul_rpow_le_c_mul_rpow (ε := ε) (K := Csame) (X := X)
              (by simpa [Csame] using UniformPower.csame_le_c ε) hX0
        have hfinalY :
            gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, d.a i * x i ≥ d.b}) ≤
              C * Y :=
          le_trans hsame_bound hCX
        have hfinal :
            gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, d.a i * x i ≥ d.b}) ≤
              C * (X ^ q) := by
          -- `change` is much cheaper than `simp` here.
          change
            gaussianMeasure' n (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, d.a i * x i ≥ d.b}) ≤
              C * Y
          exact hfinalY
        -- `dsimp` is much cheaper than `simp` here.
        dsimp [q] at hfinal
        exact hfinal
      · rcases hrest with hsmall | hcoarse
        · rcases hsmall with ⟨hs_pos, hL2, hsymm⟩
          -- Bound the small-`s` error `εAB`.
          set εAB : ℝ := smallSSetWitnessMeanHalf (section6_paperBaseTime d.θ) d.εcloseTR d.δθ
          have hεAB_le : εAB ≤ RobustSetBorell.smallSConst ε * d.δθ ^ p := by
            simpa [εAB, p] using
              smallS_witness_bound_of_data
                (d := d) (hε := hε) (hε_lt := hε_lt) (hε_piDiv2 := hε_piDiv2)
                (hδθ_half := hδθ_half) (hcloseTR_le := by simpa [p] using hcloseTR_le)
          have hCab_le : Cab ≤ C := by
            simpa [hC_def, Cab] using UniformPower.cab_le_c ε
          refine ⟨d.a, d.b, d.hμB, ?_⟩
          have hcab_bound :
              gaussianMeasure' n
                  (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, d.a i * x i ≥ d.b}) ≤
                Cab * X ^ q := by
            exact smallS_branch_bound
              (hε := hε) (hε_lt := hε_lt) (hε_piDiv2 := hε_piDiv2)
              (hθwin := d.hθwin) (hX0 := hX0) (hδθ_pos := d.hδθ_pos) (hδθ_half := hδθ_half)
              (hεAB_le := hεAB_le) (hδθ_le := hδθ_le) (hsymm := hsymm)
          have hCabX : Cab * X ^ q ≤ C * X ^ q :=
            by
              simpa [hC_def, C, Cab, q] using
                UniformPower.mul_rpow_le_c_mul_rpow (ε := ε) (K := Cab) (X := X)
                  (by simpa [hC_def, Cab] using UniformPower.cab_le_c ε) hX0
          exact le_trans hcab_bound hCabX
        · -- The third case is excluded for `X ≤ Xcut`.
          rcases hcoarse with ⟨hst_le, hsymm_le⟩
          exact False.elim <|
            coarse_branch_false
              (hε := hε) (hε_piDiv2 := hε_piDiv2) (hθwin := d.hθwin)
              (hnear_θ := d.hnear_θ) (hst_le := hst_le)
              (hεclose_gap := hεclose_gap) (hδθ_gap := hδθ_gap)

set_option maxHeartbeats 200000

end BorellTexUniform

end

end Gaussian.RobustBorell
