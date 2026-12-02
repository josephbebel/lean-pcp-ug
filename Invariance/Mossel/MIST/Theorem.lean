import Invariance.Mossel.MIST.FinitePrefixVariance

/-!
# Statement of Mossel's two-function Majority Is Stablest theorem for a fixed prefix

This file states Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions"
(a Majority Is Stablest type bound, MIST in Lean names), in the left/right correlated-space form
of the paper, in terms of the paper's hypotheses rather than the coefficient models used in the
proof:

* a sequence of finite correlated spaces,
* a uniform lower bound `α` on nonzero atom masses,
* a uniform maximal-correlation bound `ρ`,
* `[0, 1]`-valued functions on the left and right product spaces,
* low-degree influences at most `τ` at the paper's cutoff degree `log(1/τ) log(1/α)`,

with the two-sided Gaussian threshold bound as conclusion.

In `mossel_thm_MIST_paper` the number of coordinates `N + 1` is fixed before `τ` is chosen, so
`τ` may depend on `N`. The proof is the finite-prefix variance argument: once the cutoff degree
exceeds `N`, influences at most `τ` force both variances to be at most `(N + 1) τ ≤ ε`. The
statement with `τ` independent of the number of coordinates is
`mossel_thm_MIST_paper_final_uniformPrefix` in `Invariance.Mossel.MIST.Final`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/-- The sequence of left marginals of a sequence of finite correlated spaces. -/
def paperLeftMarginalSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y)) :
    ℕ → FiniteProbabilityMass X :=
  fun i : ℕ => FiniteProbabilityMass.marginalLeft (PXY i)

/-- The sequence of right marginals of a sequence of finite correlated spaces. -/
def paperRightMarginalSeq
    (PXY : ℕ → FiniteProbabilityMass (X × Y)) :
    ℕ → FiniteProbabilityMass Y :=
  fun i : ℕ => FiniteProbabilityMass.marginalRight (PXY i)

/--
The displayed low-degree cutoff in Mossel's Theorem 6.3:
`log(1/τ) log(1/α)`, converted to a natural-number degree.
-/
def mistPaperLowDegreeCutoff (α τ : ℝ) : ℕ :=
  Nat.floor (Real.log (1 / τ) * Real.log (1 / α))

/--
For `0 < α ≤ 1/2`, `ε > 0` and a fixed `N`, there is `0 < τ < 1/2` such that the cutoff
`mistPaperLowDegreeCutoff α τ` is at least `N + 1` and `(N + 1) τ ≤ ε`.
-/
theorem exists_tau_mistPaperLowDegreeCutoff_fullPrefix
    {α ε : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hε : 0 < ε) (N : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      N + 1 ≤ mistPaperLowDegreeCutoff α τ ∧
        ((N + 1 : ℕ) : ℝ) * τ ≤ ε := by
  let L : ℝ := Real.log (1 / α)
  have hone_lt_inv : 1 < 1 / α := by
    have htwo_le : (2 : ℝ) ≤ 1 / α := by
      rw [le_div_iff₀ hα0]
      nlinarith
    nlinarith
  have hLpos : 0 < L := by
    dsimp [L]
    exact Real.log_pos hone_lt_inv
  let A : ℝ := (((N + 2 : ℕ) : ℝ) / L)
  let τ : ℝ :=
    min (1 / 4)
      (min (ε / (((N + 1 : ℕ) : ℝ))) (Real.exp (-A)))
  have hNpos : 0 < (((N + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.succ_pos N
  have hτpos : 0 < τ := by
    dsimp [τ]
    exact lt_min (by norm_num)
      (lt_min (div_pos hε hNpos) (Real.exp_pos _))
  refine ⟨τ, hτpos, ?_, ?_, ?_⟩
  · have hτ_le_quarter : τ ≤ 1 / 4 := by
      dsimp [τ]
      exact min_le_left _ _
    linarith
  · have hτ_le_exp : τ ≤ Real.exp (-A) := by
      dsimp [τ]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hlog_lower : A ≤ Real.log (1 / τ) := by
      rw [Real.le_log_iff_exp_le (by positivity : 0 < 1 / τ)]
      have hmul : τ * Real.exp A ≤ 1 := by
        calc
          τ * Real.exp A ≤ Real.exp (-A) * Real.exp A :=
            mul_le_mul_of_nonneg_right hτ_le_exp (le_of_lt (Real.exp_pos A))
          _ = 1 := by
            rw [← Real.exp_add]
            ring_nf
            exact Real.exp_zero
      rw [le_div_iff₀ hτpos]
      nlinarith
    have hprod_lower :
        (((N + 2 : ℕ) : ℝ)) ≤ Real.log (1 / τ) * L := by
      have hmul := mul_le_mul_of_nonneg_right hlog_lower hLpos.le
      have hA_mul : A * L = (((N + 2 : ℕ) : ℝ)) := by
        dsimp [A]
        field_simp [ne_of_gt hLpos]
      linarith
    have hN1 :
        (((N + 1 : ℕ) : ℝ)) ≤ Real.log (1 / τ) * Real.log (1 / α) := by
      have hsucc : (((N + 1 : ℕ) : ℝ)) ≤ (((N + 2 : ℕ) : ℝ)) := by
        exact_mod_cast Nat.succ_le_succ (Nat.le_succ N)
      dsimp [L] at hprod_lower
      linarith
    exact Nat.le_floor hN1
  · have hτ_le_eps : τ ≤ ε / (((N + 1 : ℕ) : ℝ)) := by
      dsimp [τ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    calc
      (((N + 1 : ℕ) : ℝ)) * τ
          ≤ (((N + 1 : ℕ) : ℝ)) *
              (ε / (((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hτ_le_eps hNpos.le
      _ = ε := by
            field_simp [ne_of_gt hNpos]

/-- The joint law on `X^{N+1} × Y^{N+1}` of `N + 1` independent pairs, the `i`-th distributed
as `PXY i`. -/
def mistPaperPairSource
    (PXY : ℕ → FiniteProbabilityMass (X × Y)) (N : ℕ) :
    FiniteProbabilityMass
      (NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N) :=
  FiniteProbabilityMass.pairTensorPrefixMass PXY N

/--
The low-degree influence hypothesis of Mossel's Theorem 6.3 for a left/right pair: for every
coordinate `i`, `max(Inf_i^{≤d}(f), Inf_i^{≤d}(g)) ≤ τ` with `d = mistPaperLowDegreeCutoff α τ`,
the influences computed in the coefficient models of `f` and `g` for the ensembles `EX`, `EY`.
-/
def MistPaperLowDegreeInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (N : ℕ) (α τ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop :=
  ∀ i : Fin (N + 1),
    max
        ((pairLeftSourceModel EX N f).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i)
        ((pairRightSourceModel EY N g).lowDegreeInfluence
          (mistPaperLowDegreeCutoff α τ) i)
      ≤ τ

/--
The two-sided conclusion of Mossel's Theorem 6.3 on the prefix of length `N + 1`, with
`μ = E[f]`, `ν = E[g]`:
`stabThrMin₂ ρ μ ν - ε ≤ E[f g] ≤ stabThrMax₂ ρ μ ν + ε` under the joint law
`mistPaperPairSource PXY N`.
-/
def MistPaperTwoFunctionConclusion
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (N : ℕ) (ρ ε : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) : Prop :=
  stabThrMin₂ ρ
      ((FiniteProbabilityMass.marginalLeft (mistPaperPairSource PXY N)).avg f)
      ((FiniteProbabilityMass.marginalRight (mistPaperPairSource PXY N)).avg g) - ε
    ≤
      FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g ∧
  FiniteProbabilityMass.pairAvg (mistPaperPairSource PXY N) f g
    ≤
      stabThrMax₂ ρ
        ((FiniteProbabilityMass.marginalLeft (mistPaperPairSource PXY N)).avg f)
        ((FiniteProbabilityMass.marginalRight (mistPaperPairSource PXY N)).avg g) + ε

/--
Mossel's Theorem 6.3, for a fixed number `N + 1` of coordinates: for `0 < α ≤ 1/2`,
`0 ≤ ρ < 1` and `ε > 0` there is `0 < τ < 1/2` such that every pair of `[0, 1]`-valued functions
whose degree-`≤ log(1/τ) log(1/α)` influences are at most `τ` satisfies the two-sided Gaussian
stability bound `MistPaperTwoFunctionConclusion`.

The threshold `τ` depends on `N`, and the proof does not use the atom bound `hatom` or the
maximal-correlation bound `hρ`: it chooses `τ` so small that both functions have variance at most
`ε`, and then `E[f g]` is within `ε` of `E[f] E[g]`, which lies between `stabThrMin₂` and
`stabThrMax₂`. See `mossel_thm_MIST_paper_final_uniformPrefix` for the paper's statement with
`τ` independent of the dimension.
-/
theorem mossel_thm_MIST_paper
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ρ ε : ℝ}
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε)
    (hatom : ∀ i : ℕ,
      FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α)
    (hρ : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  have _ := hatom
  have _ := hρ
  rcases exists_tau_mistPaperLowDegreeCutoff_fullPrefix
      hα0 hαhalf hε N with
    ⟨τ, hτpos, hτhalf, hcut, hbudget⟩
  refine ⟨τ, hτpos, hτhalf, ?_⟩
  intro f g hfg hInf
  let p := mistPaperPairSource PXY N
  let μ := (FiniteProbabilityMass.marginalLeft p).avg f
  let ν := (FiniteProbabilityMass.marginalRight p).avg g
  let B : ℝ := (((N + 1 : ℕ) : ℝ)) * τ
  have hleftSmall :
      ∀ i : Fin (N + 1),
        (pairLeftSourceModel EX N f).lowDegreeInfluence
            (mistPaperLowDegreeCutoff α τ) i ≤ τ := by
    intro i
    exact (le_max_left _ _).trans (hInf i)
  have hrightSmall :
      ∀ i : Fin (N + 1),
        (pairRightSourceModel EY N g).lowDegreeInfluence
            (mistPaperLowDegreeCutoff α τ) i ≤ τ := by
    intro i
    exact (le_max_right _ _).trans (hInf i)
  have hleftModelVar :
      (pairLeftSourceModel EX N f).variance ≤ B := by
    simpa [B] using
      (pairLeftSourceModel EX N f).variance_le_card_mul_of_lowDegreeInfluence_le_fullCutoff
        hcut hleftSmall
  have hrightModelVar :
      (pairRightSourceModel EY N g).variance ≤ B := by
    simpa [B] using
      (pairRightSourceModel EY N g).variance_le_card_mul_of_lowDegreeInfluence_le_fullCutoff
        hcut hrightSmall
  have hleftVar :
      FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f
        ≤ B := by
    calc
      FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f
          =
        FiniteProbabilityMass.variance
          (FiniteProbabilityMass.tensorPrefixMass
            (paperLeftMarginalSeq PXY) N) f := by
          change
            FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f =
              FiniteProbabilityMass.variance
                (FiniteProbabilityMass.tensorPrefixMass
                  (fun i : ℕ => FiniteProbabilityMass.marginalLeft (PXY i)) N) f
          simpa [p, mistPaperPairSource] using
            FiniteProbabilityMass.pairTensorPrefixMass_marginalLeft_variance_eq_tensorPrefixMass
              PXY N f
      _ = (pairLeftSourceModel EX N f).variance := by
          simpa [pairLeftSourceModel, paperLeftMarginalSeq] using
            (prefixCoefficientModel_variance_eq_finiteVariance EX N f).symm
      _ ≤ B := hleftModelVar
  have hrightVar :
      FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g
        ≤ B := by
    calc
      FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g
          =
        FiniteProbabilityMass.variance
          (FiniteProbabilityMass.tensorPrefixMass
            (paperRightMarginalSeq PXY) N) g := by
          change
            FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g =
              FiniteProbabilityMass.variance
                (FiniteProbabilityMass.tensorPrefixMass
                  (fun i : ℕ => FiniteProbabilityMass.marginalRight (PXY i)) N) g
          simpa [p, mistPaperPairSource] using
            FiniteProbabilityMass.pairTensorPrefixMass_marginalRight_variance_eq_tensorPrefixMass
              PXY N g
      _ = (pairRightSourceModel EY N g).variance := by
          simpa [pairRightSourceModel, paperRightMarginalSeq] using
            (prefixCoefficientModel_variance_eq_finiteVariance EY N g).symm
      _ ≤ B := hrightModelVar
  have hBnonneg : 0 ≤ B := by
    exact mul_nonneg (by positivity) hτpos.le
  have hcovBase :
      |FiniteProbabilityMass.pairAvg p f g - μ * ν|
        ≤
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
        Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g) := by
    simpa [μ, ν] using
      FiniteProbabilityMass.abs_pairAvg_sub_marginal_avg_mul_le_sqrt_variance_mul_sqrt_variance
        p f g
  have hcovB :
      |FiniteProbabilityMass.pairAvg p f g - μ * ν| ≤ B := by
    have hleftSqrt :
        Real.sqrt
            (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f)
          ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt hleftVar
    have hrightSqrt :
        Real.sqrt
            (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g)
          ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt hrightVar
    have hprod :
        Real.sqrt
            (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
          Real.sqrt
            (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g)
          ≤ Real.sqrt B * Real.sqrt B := by
      exact mul_le_mul hleftSqrt hrightSqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      |FiniteProbabilityMass.pairAvg p f g - μ * ν|
          ≤
        Real.sqrt
            (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
          Real.sqrt
            (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g) :=
          hcovBase
      _ ≤ Real.sqrt B * Real.sqrt B := hprod
      _ = B := by
          rw [← sq]
          exact Real.sq_sqrt hBnonneg
  have hcovε :
      |FiniteProbabilityMass.pairAvg p f g - μ * ν| ≤ ε :=
    hcovB.trans hbudget
  have hμIcc : 0 ≤ μ ∧ μ ≤ 1 := by
    simpa [μ] using
      FiniteProbabilityMass.avg_mem_Icc
        (FiniteProbabilityMass.marginalLeft p) f hfg.1
  have hνIcc : 0 ≤ ν ∧ ν ≤ 1 := by
    simpa [ν] using
      FiniteProbabilityMass.avg_mem_Icc
        (FiniteProbabilityMass.marginalRight p) g hfg.2
  have hlowerBand : stabThrMin₂ ρ μ ν ≤ μ * ν :=
    stabThrMin₂_le_mul_of_Icc_closed hρ0 hρ1 hμIcc hνIcc
  have hupperBand : μ * ν ≤ stabThrMax₂ ρ μ ν :=
    mul_le_stabThrMax₂_of_Icc_closed hρ0 hρ1 hμIcc hνIcc
  have hcovLower : μ * ν - ε ≤ FiniteProbabilityMass.pairAvg p f g := by
    have h := (abs_le.mp hcovε).1
    linarith
  have hcovUpper : FiniteProbabilityMass.pairAvg p f g ≤ μ * ν + ε := by
    have h := (abs_le.mp hcovε).2
    linarith
  constructor
  · linarith
  · linarith

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
