import Invariance.Mossel.MIST.Final
import Invariance.Mossel.LongCode.PaddedProjection.QuantitativeOverlap

/-!
# Quantitative relaxed Majority Is Stablest bounds

This file states quantitative forms of Mossel's two-function Majority Is Stablest (MIST)
theorem, with the degree cutoff and influence threshold given as explicit functions of the
error `ε`:

* `QuantitativeAllLowMISTBound`: the bound under the hypothesis that both functions have
  small low-degree influence in every coordinate (Mossel's Theorem 6.3); it is constructed from
  that theorem in `QuantitativeAllLowMISTBound.of_mosselGlobal`.
* `QuantitativeRelaxedMISTNoCommonBound`: the relaxed bound of Mossel's Proposition 1.15,
  where in every coordinate only one of the two functions needs small low-degree influence.

From the relaxed bound the file derives the uniform product-overlap bounds
`UniformProductOverlapGrowthBounds`, with overlap threshold `κ(ε) = θ(ε)²`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

/-- The error `min ε (1/2)` at which Mossel's Theorem 6.3 is applied; its explicit threshold
is stated for errors at most `1/2`. -/
def quantitativeMISTSmallError (ε : ℝ) : ℝ :=
  min ε (1 / 2)

theorem quantitativeMISTSmallError_pos {ε : ℝ} (hε : 0 < ε) :
    0 < quantitativeMISTSmallError ε := by
  unfold quantitativeMISTSmallError
  exact lt_min hε (by norm_num)

theorem quantitativeMISTSmallError_le_self (ε : ℝ) :
    quantitativeMISTSmallError ε ≤ ε := by
  unfold quantitativeMISTSmallError
  exact min_le_left _ _

theorem quantitativeMISTSmallError_le_half (ε : ℝ) :
    quantitativeMISTSmallError ε ≤ 1 / 2 := by
  unfold quantitativeMISTSmallError
  exact min_le_right _ _

/--
Quantitative all-low two-function MIST bound.

A degree cutoff `LBound ε` and a threshold `theta ε > 0` such that, for every sequence of finite
correlated spaces `PXY i` whose nonzero atoms have mass at least `α` and whose maximal
correlation is at most `ρ`, every length `N`, and all `[0,1]`-valued `f, g` whose
degree-`LBound ε` influences are at most `theta ε` in every coordinate,
`E[f g] ≤ stabThrMax₂ r (E f) (E g) + ε`. The bound is uniform over the product length and the
sequence of spaces.
-/
structure QuantitativeAllLowMISTBound
    (α ρ r : ℝ) : Type where
  LBound : ℝ → ℕ
  theta : ℝ → ℝ
  theta_pos : ∀ {ε : ℝ}, 0 < ε → 0 < theta ε
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ}
        (PXY : ℕ → FiniteProbabilityMass (X × Y))
        (EX : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperLeftMarginalSeq PXY i) m)
        (EY : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperRightMarginalSeq PXY i) m),
        (∀ i : ℕ, FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
        (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
        ∀ (N : ℕ)
          (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          (∀ i : Fin (N + 1),
            max
                (mistPaperLeftBlockInfluence PXY EX N (LBound ε) f i)
                (mistPaperRightBlockInfluence PXY EY N (LBound ε) g i)
              ≤ theta ε) →
          FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
            ≤
          stabThrMax₂ r
            ((FiniteProbabilityMass.marginalLeft
              (mistPaperPairSource PXY N)).avg f)
            ((FiniteProbabilityMass.marginalRight
              (mistPaperPairSource PXY N)).avg g) + ε

namespace QuantitativeAllLowMISTBound

variable {α ρ r : ℝ}

/--
Mossel's Theorem 6.3, with its explicit threshold `τ`, as a quantitative all-low MIST bound,
for `0 < α ≤ 1/2` and `0 ≤ ρ ≤ r < 1`.

The theorem is applied at error `min ε (1/2)`, so its explicit threshold is available for every
`ε > 0`; the resulting bound `+ min ε (1/2)` is then weakened to `+ ε`.
-/
def of_mosselGlobal
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρr : ρ ≤ r) (hr1 : r < 1) :
    QuantitativeAllLowMISTBound α ρ r := by
  classical
  let Cₘ : ℝ :=
    Classical.choose
      exists_constant_mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix_explicitTau.{0, 0}
  have hGlobal :=
    Classical.choose_spec
      exists_constant_mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix_explicitTau.{0, 0}
  refine
    { LBound := fun ε =>
        mistPaperLowDegreeCutoff α
          (mistPaperExplicitTau Cₘ α r (quantitativeMISTSmallError ε))
      theta := fun ε =>
        mistPaperExplicitTau Cₘ α r (quantitativeMISTSmallError ε)
      theta_pos := ?_
      bound := ?_ }
  · intro ε hε
    exact mistPaperExplicitTau_pos (quantitativeMISTSmallError_pos hε)
  · intro ε hε X Y _instX _instY m PXY EX EY hatom hcorr N f g hfg hInf
    let δ : ℝ := quantitativeMISTSmallError ε
    have hδ0 : 0 < δ := quantitativeMISTSmallError_pos hε
    have hδhalf : δ ≤ 1 / 2 := quantitativeMISTSmallError_le_half ε
    have hδle : δ ≤ ε := quantitativeMISTSmallError_le_self ε
    have hr0 : 0 ≤ r := hρ0.trans hρr
    have hcorr_r :
        ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) r := by
      intro i
      exact FiniteProbabilityMass.maxCorrelationAtMost_mono (hcorr i) hρr
    have hpack :=
      hGlobal.2 (PXY := PXY) (EX := EX) (EY := EY)
        hα0 hαhalf hr0 hr1 hδ0 hδhalf hatom hcorr_r
    have hLow :
        MistPaperLowDegreeInfluence PXY EX EY N α
          (mistPaperExplicitTau Cₘ α r δ) f g := by
      simpa [MistPaperLowDegreeInfluence, mistPaperLeftBlockInfluence,
        mistPaperRightBlockInfluence, δ] using hInf
    have htwo := hpack.2.2 N f g hfg hLow
    exact htwo.2.trans (by linarith)

end QuantitativeAllLowMISTBound

/--
Quantitative relaxed (no-common) two-function MIST bound, the form of Mossel's Proposition 1.15
with explicit degree and threshold functions.

The conclusion is that of `QuantitativeAllLowMISTBound`, under the weaker hypothesis
`MistPaperBlockNoCommon`: in every coordinate, the smaller of the two degree-`LBound ε`
influences of `f` and `g` is at most `theta ε`. The structure fixes no hypotheses on
`α, ρ, r`; `QuantitativeRelaxedMISTNoCommonBound.of_allLow` constructs one from a
`QuantitativeAllLowMISTBound` when `ρ ≤ r` and `0 < r < 1`.
-/
structure QuantitativeRelaxedMISTNoCommonBound
    (α ρ r : ℝ) : Type where
  LBound : ℝ → ℕ
  theta : ℝ → ℝ
  theta_pos : ∀ {ε : ℝ}, 0 < ε → 0 < theta ε
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ}
        (PXY : ℕ → FiniteProbabilityMass (X × Y))
        (EX : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperLeftMarginalSeq PXY i) m)
        (EY : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperRightMarginalSeq PXY i) m),
        (∀ i : ℕ, FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
        (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
        ∀ (N : ℕ)
          (f : NonemptyTensorPowerType X N → ℝ)
          (g : NonemptyTensorPowerType Y N → ℝ),
          PairFunctionsMemIccLeftRight f g →
          MistPaperBlockNoCommon PXY EX EY N (LBound ε) f g (theta ε) →
          FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
            ≤
          stabThrMax₂ r
            ((FiniteProbabilityMass.marginalLeft
              (mistPaperPairSource PXY N)).avg f)
            ((FiniteProbabilityMass.marginalRight
              (mistPaperPairSource PXY N)).avg g) + ε

namespace QuantitativeRelaxedMISTNoCommonBound

variable {α ρ r : ℝ}

/-- The product-overlap threshold `θ(ε)²` associated to the relaxed MIST threshold `θ(ε)`. -/
def kappaLower (H : QuantitativeRelaxedMISTNoCommonBound α ρ r)
    (ε : ℝ) : ℝ :=
  H.theta ε ^ (2 : ℕ)

/-- Positivity of the product-overlap threshold. -/
theorem kappaLower_pos
    (H : QuantitativeRelaxedMISTNoCommonBound α ρ r)
    {ε : ℝ} (hε : 0 < ε) :
    0 < H.kappaLower ε := by
  unfold kappaLower
  exact pow_pos (H.theta_pos hε) 2

/-- If `θ ≥ 0` and `a * b ≤ θ²`, then `min a b ≤ θ`. -/
theorem min_le_of_mul_le_sq
    {a b θ : ℝ} (hθ : 0 ≤ θ)
    (hab : a * b ≤ θ ^ (2 : ℕ)) :
    min a b ≤ θ := by
  by_cases haθ : a ≤ θ
  · exact le_trans (min_le_left a b) haθ
  · by_cases hbθ : b ≤ θ
    · exact le_trans (min_le_right a b) hbθ
    · have hθa : θ < a := lt_of_not_ge haθ
      have hθb : θ < b := lt_of_not_ge hbθ
      have hb_pos : 0 < b := lt_of_le_of_lt hθ hθb
      have hmul_lt : θ * θ < a * b :=
        (mul_le_mul_of_nonneg_left (le_of_lt hθb) hθ).trans_lt
          (mul_lt_mul_of_pos_right hθa hb_pos)
      have hsq_lt : θ ^ (2 : ℕ) < a * b := by
        simpa [pow_two] using hmul_lt
      linarith

/--
If the block product overlap `∑ i, Inf_i(f) * Inf_i(g)` of the degree-`L` influence profiles is
at most `θ²` (with `θ ≥ 0`), then the no-common condition holds with threshold `θ`.
-/
theorem mistPaperBlockNoCommon_of_productOverlap_le_sq
    {X Y : Type} [Fintype X] [Fintype Y] {m N L : ℕ}
    {PXY : ℕ → FiniteProbabilityMass (X × Y)}
    {EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m}
    {EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m}
    {f : NonemptyTensorPowerType X N → ℝ}
    {g : NonemptyTensorPowerType Y N → ℝ}
    {θ : ℝ}
    (hθ : 0 ≤ θ)
    (hoverlap :
      mistPaperBlockProductOverlap PXY EX EY N L f g ≤ θ ^ (2 : ℕ)) :
    MistPaperBlockNoCommon PXY EX EY N L f g θ := by
  intro i
  let A : ℝ := mistPaperLeftBlockInfluence PXY EX N L f i
  let B : ℝ := mistPaperRightBlockInfluence PXY EY N L g i
  have hterm_le :
      A * B ≤ mistPaperBlockProductOverlap PXY EX EY N L f g := by
    unfold mistPaperBlockProductOverlap
    exact Finset.single_le_sum
      (fun j _hj =>
        mul_nonneg
          (mistPaperLeftBlockInfluence_nonneg PXY EX N L f j)
          (mistPaperRightBlockInfluence_nonneg PXY EY N L g j))
      (Finset.mem_univ i)
  have hterm_sq : A * B ≤ θ ^ (2 : ℕ) :=
    hterm_le.trans hoverlap
  exact min_le_of_mul_le_sq hθ hterm_sq

/--
A quantitative relaxed MIST bound gives, at each error `ε > 0`, a uniform product-overlap
witness with degree `LBound ε` and overlap threshold `κ = θ(ε)²`.
-/
def uniformProductOverlapWitness
    (H : QuantitativeRelaxedMISTNoCommonBound α ρ r)
    {ε : ℝ} (hε : 0 < ε) :
    UniformProductOverlapWitness α ρ r ε where
  L := H.LBound ε
  kappa := H.kappaLower ε
  kappa_pos := H.kappaLower_pos hε
  bound := by
    intro X Y _instX _instY m PXY EX EY hatom hcorr N f g hfg hoverlap
    have hnoCommon :
        MistPaperBlockNoCommon PXY EX EY N (H.LBound ε) f g (H.theta ε) :=
      mistPaperBlockNoCommon_of_productOverlap_le_sq
        (θ := H.theta ε)
        (hθ := le_of_lt (H.theta_pos hε))
        (hoverlap := by
          simpa [kappaLower] using hoverlap)
    exact H.bound hε PXY EX EY hatom hcorr N f g hfg hnoCommon

/--
The witnesses of `uniformProductOverlapWitness`, collected into a quantitative uniform
product-overlap bound.
-/
def quantitativeProductOverlap
    (H : QuantitativeRelaxedMISTNoCommonBound α ρ r) :
    QuantitativeUniformProductOverlapUpperBoundFromAtomCorrelation α ρ r where
  witness hε := H.uniformProductOverlapWitness hε

/--
A quantitative relaxed MIST bound gives the product-overlap growth bounds, with degree bound
`LBound ε` and `κ_lower(ε) = θ(ε)²`, both attained exactly by the witnesses.
-/
def uniformProductOverlapGrowthBounds
    (H : QuantitativeRelaxedMISTNoCommonBound α ρ r) :
    UniformProductOverlapGrowthBounds α ρ r where
  quantitative := H.quantitativeProductOverlap
  LBound := H.LBound
  kappaLower := H.kappaLower
  kappaLower_pos hε := H.kappaLower_pos hε
  L_le := fun _ => le_rfl
  kappaLower_le := fun _ => le_rfl

end QuantitativeRelaxedMISTNoCommonBound

namespace UniformProductOverlapGrowthBounds

/-- Product-overlap growth bounds from quantitative relaxed MIST. -/
def of_quantitativeRelaxedMIST
    {α ρ r : ℝ}
    (H : QuantitativeRelaxedMISTNoCommonBound α ρ r) :
    UniformProductOverlapGrowthBounds α ρ r :=
  H.uniformProductOverlapGrowthBounds

end UniformProductOverlapGrowthBounds

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
