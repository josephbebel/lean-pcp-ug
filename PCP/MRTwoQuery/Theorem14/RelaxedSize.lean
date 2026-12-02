import PCP.MRTwoQuery.Theorem14.SizeBounds
import PCP.MRTwoQuery.Section9.GridAsymptoticsScaled
import PCP.MRTwoQuery.Theorem14.LowRegimeRange

/-!
# Theorem 14 size bounds at the relaxed error scale

The three size lemmas of `Theorem14.SizeBounds` (`theorem14_almostLinearSize_grid_residual`,
`theorem14_almostLinearSize_factorExponents_grid`, `theorem14_almostLinearSize_core`) take the same
block of §9.6-selector facts, three of which are `ε`-dependent and stated at `loglog n`:

* `log |F| ≤ KF · loglog n + (log n) ^ α`,
* `log |𝕂| ≤ KK · loglog n`,
* `log Δ  ≤ Kd · loglog n`,

while the rest (`w ≤ Kw · loglog n`, `m ≤ Km · (log n) ^ (1-α)`, and the `b0`/`b5` dominations)
are `ε`-independent.

This module restates the three lemmas at the relaxed error scale of the low-error regime of
Theorem 5, where the `ε`-dependent facts read `... ≤ K · (log n) ^ Bs`.  The proofs follow the
originals, with `section96_sixBudget_grid_assembled_polyB1_scaled` in place of
`section96_sixBudget_grid_assembled_polyB1`; the one new hypothesis is `Bs < α`, which reduces the `b1`/`b4` gates to `α < 1` /
`B1 + α < 1` (since `Bs < α` makes `max α Bs = α`).
-/

namespace PCP.MRTwoQuery
section

open DHK

noncomputable section

/-- Grid size residual at the relaxed error scale: the counterpart of
`theorem14_almostLinearSize_grid_residual` with the three `ε`-dependent selector facts at
`(log n) ^ Bs`.  See the module docstring. -/
theorem theorem14_almostLinearSize_grid_residual_scaled
    (family : BipartiteExpanderFamily)
    {α Bs : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hBs_lt : Bs < α)
    (Kw KF KK Kd Km : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (Kc B1 : ℝ) (hKc : 0 ≤ Kc) (hB1sum : B1 + α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ sizeN₀ : ℕ,
      ∀ {ε : ℝ} {n k N : ℕ}
        (selGrid : Section96SelectedGridParametersFor
          family.toRightDegreeReductionProfile α n k N ε),
        section96ScaledParameterRange α Bs n k ε →
        sizeN₀ ≤ n →
        ∀ (input : Lemma95FinalRMHadLRConstructionInputRealized
            family.toRightDegreeReductionProfile lemma93PolyQ)
          (externals : Lemma95R2Externals_balanced family input)
          {cOuter cInner : ℝ},
          0 ≤ cOuter → 0 ≤ cInner →
          input.input.source.rm.fieldCard = selGrid.toSel.selected.source.fieldCard →
          input.input.source.rm.dimension = selGrid.toSel.selected.source.dimension →
          input.input.subfieldKCard =
            selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree →
          input.input.Delta = selGrid.toSel.selected.Delta →
          input.input.tupleCount = N →
          let data := lemma95_r2ProducerData_balanced_def family input externals
          -- The §9.6 grid selector facts, as hypotheses (they hold for the grid selector).  The
          -- cap on `cOuter` (the §18 inner arity) has the polynomial form `cOuter ≤ Kc·(log n)^{B1}`
          -- (`B1 = Q·α`, with the condition `B1+α<1`), not a `loglog n` form:
          cOuter ≤ Kc * (Real.log n) ^ B1 →
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              ≤ KF * (Real.log n) ^ Bs + (Real.log n) ^ α →
          Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤ KK * (Real.log n) ^ Bs →
          Real.log (selGrid.toSel.selected.Delta : ℝ) ≤ Kd * (Real.log n) ^ Bs →
          (selGrid.toSel.selected.source.dimension : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
          (data.toR2Data.composition.outer.target.dimension : ℝ)
              ≤ Kw * Real.log (Real.log n) →
          (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
                6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2
              + (selGrid.toSel.selected.source.dimension : ℝ) *
                  (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
                    - Real.log (selGrid.gridAlpha : ℝ))
              ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
          (cInner *
                ((Nat.choose
                  (data.toR2Data.composition.outer.target.dimension +
                    data.toR2Data.composition.outer.target.encodingDegree)
                  data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              + Real.log (selGrid.toSel.selected.Delta : ℝ)
              ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
          ∃ b0 b1 b2 b3 b4 b5 : ℝ,
            b0 + b1 + b2 + b3 + b4 + b5 ≤ theorem14Overhead n ∧
            ((selGrid.toSel.selected.source.fieldCard ^
                selGrid.toSel.selected.source.dimension : ℕ) : ℝ) ≤
              (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0 ∧
            Real.rpow (selGrid.toSel.selected.source.fieldCard : ℝ) cOuter ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1 ∧
            Real.rpow
                ((selGrid.toSel.selected.fieldPrime ^
                  selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ)
                (2 * (selGrid.toSel.selected.source.dimension : ℝ)) ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2 ∧
            (selGrid.toSel.selected.Delta : ℝ) ^ (4 : ℕ) ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3 ∧
            (selGrid.toSel.selected.source.fieldCard : ℝ) ^
                (data.toR2Data.composition.outer.target.dimension + 1) ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4 ∧
            Real.rpow (selGrid.toSel.selected.source.fieldCard : ℝ)
                (cInner *
                  ((Nat.choose
                    (data.toR2Data.composition.outer.target.dimension +
                      data.toR2Data.composition.outer.target.encodingDegree)
                    data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                (selGrid.toSel.selected.Delta : ℝ) ≤
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5 := by
  -- The same argument as `theorem14_almostLinearSize_grid_residual`, with the three ε-dependent
  -- selector facts at `(log n)^Bs`.  The eight §9.6 selector facts are hypotheses; together with
  -- the grid near-tightness (`section96_grid_near_tight_log`) and the identity
  -- `theorem14Overhead n = 1/loglog n`, `section96_sixBudget_grid_assembled_polyB1_scaled` gives
  -- exactly this `∃ b0..b5` conjunction.
  obtain ⟨n₀, hass⟩ := section96_sixBudget_grid_assembled_polyB1_scaled Kw KF KK Kd Km α Bs
    hKw hKF hKK hKd hKm hα1 hBs_lt Kc B1 hKc hB1sum P0 K0 B0 hK0 hB0 P5 K5 B5 hK5 hB5
  refine ⟨max n₀ 3, ?_⟩
  intro ε n k N selGrid hrange hn input externals cOuter cInner hcOuter hcInner
    hfF hdim hkK hΔ hN data hcOuterCap hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5dom
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  -- floor positivity (`1 ≤ |F|, |𝕂|, Δ`)
  have hfF1 : 1 ≤ selGrid.toSel.selected.source.fieldCard := by
    have h2 := selGrid.two_le_gridAlpha
    have hle := selGrid.gridAlpha_le_fieldCard
    omega
  have hkK1 : 1 ≤ selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree :=
    Nat.one_le_pow _ _ selGrid.toSel.selected.fieldPrime_prime.pos
  have hΔ1 : 1 ≤ selGrid.toSel.selected.Delta := selGrid.toSel.selected.Delta_pos
  -- `1 < R = max n 2`
  have hRgt : (1 : ℝ) < ((Nat.max n 2 : ℕ) : ℝ) := by
    have h2 : (2 : ℕ) ≤ Nat.max n 2 := le_max_right _ _
    have : (2 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  -- `0 ≤ ov`
  have hov : (0 : ℝ) ≤ theorem14Overhead n := theorem14Overhead_nonneg n
  -- room: `log n / loglog n ≤ ov · log(max n 2)` (equality at `ov = 1/loglog n`, `max n 2 = n`)
  have hroom : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
      theorem14Overhead n * Real.log ((Nat.max n 2 : ℕ) : ℝ) := by
    have hmaxn : ((Nat.max n 2 : ℕ) : ℝ) = (n : ℝ) := by
      have hm : Nat.max n 2 = n := Nat.max_eq_left (by omega)
      rw [hm]
    have hov_eq : theorem14Overhead n = 1 / Real.log (Real.log (n : ℝ)) := by
      unfold theorem14Overhead; rw [ite_eq_left hn3]
    rw [hmaxn, hov_eq, div_mul_eq_mul_div, one_mul]
  -- grid near-tightness in natural log, with `m = source.dimension`
  have hnear : (selGrid.toSel.selected.source.dimension : ℝ) * Real.log (selGrid.gridAlpha : ℝ)
      ≤ Real.log (n : ℝ) +
        (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
          6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2 := by
    have h := section96_grid_near_tight_log selGrid
    rw [← selGrid.dimension_eq] at h
    exact h
  exact hass n hn0 hRgt hov hfF1 hkK1 hΔ1 hcOuter hcInner
    (by positivity : (0 : ℝ) ≤ ((Nat.choose
      (data.toR2Data.composition.outer.target.dimension +
        data.toR2Data.composition.outer.target.encodingDegree)
      data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ))
    hroom hnear hb0dom hcOuterCap hlogF hwBd hmBd hlogK hlogΔ le_rfl le_rfl le_rfl hb5dom

/-- Per-factor exponents and raw constants at the relaxed error scale: the counterpart of
`theorem14_almostLinearSize_factorExponents_grid`, with the three `ε`-dependent selector facts
at `(log n) ^ Bs` and the scaled residual underneath. -/
theorem theorem14_almostLinearSize_factorExponents_grid_scaled
    (family : BipartiteExpanderFamily)
    {α Bs : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hBs_lt : Bs < α)
    (Kw KF KK Kd Km : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (Kc B1 : ℝ) (hKc : 0 ≤ Kc) (hB1sum : B1 + α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ sizeC : ℝ, ∃ sizeN₀ : ℕ, 0 < sizeC ∧
      ∀ {ε : ℝ} {n k N : ℕ}
        (selGrid : Section96SelectedGridParametersFor
          family.toRightDegreeReductionProfile α n k N ε),
        section96ScaledParameterRange α Bs n k ε →
        sizeN₀ ≤ n →
        ∀ (input : Lemma95FinalRMHadLRConstructionInputRealized
            family.toRightDegreeReductionProfile lemma93PolyQ)
          (externals : Lemma95R2Externals_balanced family input),
          -- Specialized to the balanced construction, so that the §9.3/§9.4 size-exponent caps
          -- apply:
          -- `data := lemma95_r2ProducerData_balanced_def family input externals`.
          let data := lemma95_r2ProducerData_balanced_def family input externals
          -- The §9.5 input's RM/subfield/Δ data is that of the `selGrid` instance (`rfl` at the
          -- call site).
          input.input.source.rm.fieldCard = selGrid.toSel.selected.source.fieldCard →
          input.input.source.rm.dimension = selGrid.toSel.selected.source.dimension →
          input.input.subfieldKCard =
            selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree →
          input.input.Delta = selGrid.toSel.selected.Delta →
          input.input.tupleCount = N →
          -- The eight §9.6 grid selector facts, with the three `ε`-dependent ones at
          -- `(log n)^Bs`, as hypotheses:
          (6 + 6 * ((4 * Nat.clog 2
                ((externals.section96.outer.selected.tupleArity + 1) *
                  externals.section96.outer.selected.source.encodingDegree + 1) : ℕ) : ℝ) +
              ((data.innerInput.tupleArity : ℝ) + 6))
            ≤ Kc * (Real.log n) ^ B1 →
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              ≤ KF * (Real.log n) ^ Bs + (Real.log n) ^ α →
          Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤ KK * (Real.log n) ^ Bs →
          Real.log (selGrid.toSel.selected.Delta : ℝ) ≤ Kd * (Real.log n) ^ Bs →
          (selGrid.toSel.selected.source.dimension : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
          (data.toR2Data.composition.outer.target.dimension : ℝ)
              ≤ Kw * Real.log (Real.log n) →
          (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
                6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2
              + (selGrid.toSel.selected.source.dimension : ℝ) *
                  (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
                    - Real.log (selGrid.gridAlpha : ℝ))
              ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
          (2 *
                ((Nat.choose
                  (data.toR2Data.composition.outer.target.dimension +
                    data.toR2Data.composition.outer.target.encodingDegree)
                  data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              + Real.log (selGrid.toSel.selected.Delta : ℝ)
              ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
          ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
            C ≤ sizeC ∧
            (((lemma95_output_of_producerData family input data).algorithm.params.size : ℕ) : ℝ) ≤
              C *
                (((input.input.tupleCount +
                  input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ)) *
                Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter *
                Real.rpow (input.input.subfieldKCard : ℝ)
                  (2 * (input.input.source.rm.dimension : ℝ)) *
                (input.input.Delta : ℝ) ^ (4 : ℕ) *
                (input.input.source.rm.fieldCard : ℝ) ^
                  (data.toR2Data.composition.outer.target.dimension + 1) *
                Real.rpow (input.input.source.rm.fieldCard : ℝ)
                  (cInner *
                    (Nat.choose
                      (data.toR2Data.composition.outer.target.dimension +
                        data.toR2Data.composition.outer.target.encodingDegree)
                      data.toR2Data.composition.outer.target.dimension : ℝ)) *
                (input.input.Delta : ℝ) ∧
            ∃ b0 b1 b2 b3 b4 b5 : ℝ,
              b0 + b1 + b2 + b3 + b4 + b5 ≤ theorem14Overhead n ∧
              ((selGrid.toSel.selected.source.fieldCard ^
                  selGrid.toSel.selected.source.dimension : ℕ) : ℝ) ≤
                (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0 ∧
              Real.rpow (selGrid.toSel.selected.source.fieldCard : ℝ) cOuter ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1 ∧
              Real.rpow
                  ((selGrid.toSel.selected.fieldPrime ^
                    selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ)
                  (2 * (selGrid.toSel.selected.source.dimension : ℝ)) ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2 ∧
              (selGrid.toSel.selected.Delta : ℝ) ^ (4 : ℕ) ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3 ∧
              (selGrid.toSel.selected.source.fieldCard : ℝ) ^
                  (data.toR2Data.composition.outer.target.dimension + 1) ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4 ∧
              Real.rpow (selGrid.toSel.selected.source.fieldCard : ℝ)
                  (cInner *
                    ((Nat.choose
                      (data.toR2Data.composition.outer.target.dimension +
                        data.toR2Data.composition.outer.target.encodingDegree)
                      data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                  (selGrid.toSel.selected.Delta : ℝ) ≤
                Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5 := by
  classical
  -- The construction is the balanced one,
  -- `data := lemma95_r2ProducerData_balanced_def family input externals`, so the §9.3/§9.4
  -- size-exponent caps apply (`cOuter ≤ 6 + 6·w`, `cInner ≤ 2`, from
  -- `lemma95_r2ProducerData_balanced_def_output_size_paperRawBound_capped`).  The family-level
  -- `sizeC` is the uniform raw-size constant `Cfam` of `theorem14_balancedRawSize_capped_uniform`,
  -- which bounds the construction's own `C` (`C = Couter·size_C_inner`, a product of fixed
  -- §10/§8.3/§16 step constants).  It remains to bound the six grid log-budgets `b0..b5`, with the
  -- capped raw exponents `cOuter, cInner` as hypotheses.
  obtain ⟨Cfam, hCfam_pos, hUniform⟩ := theorem14_balancedRawSize_capped_uniform family
  obtain ⟨sizeN₀, hresidual⟩ := theorem14_almostLinearSize_grid_residual_scaled family hα0 hα1
    hBs_lt Kw KF KK Kd Km hKw hKF hKK hKd hKm Kc B1 hKc hB1sum P0 K0 B0 hK0 hB0 P5 K5 B5 hK5 hB5
  refine ⟨Cfam, sizeN₀, hCfam_pos, ?_⟩
  intro ε n k N selGrid hrange hn₀ input externals data hfF hdim hkK hΔ hN
    hcOuterWiden hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5widen
  -- The uniform witness supplies the construction's own `C, cOuter, cInner` with
  -- `C ≤ Cfam`, the caps `cOuter ≤ 6 + 6·w + (A+6)`, `cInner ≤ 2`, and the §9.5
  -- raw size product bound.
  obtain ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hCle, hcOuterCap, hcInnerCap, hraw⟩ :=
    hUniform input externals
  -- Residual's `cOuter` cap (poly-`b1` `Kc·(log n)^{B1}` shape) from the construction's own cap,
  -- widened by the supplied `hcOuterWiden` selector fact.
  have hcOuterCap' : cOuter ≤ Kc * (Real.log n) ^ B1 :=
    le_trans hcOuterCap hcOuterWiden
  -- `1 ≤ |F|` ⇒ `log |F| ≥ 0`.
  have hlogF0 : (0 : ℝ) ≤ Real.log (selGrid.toSel.selected.source.fieldCard : ℝ) := by
    apply Real.log_nonneg
    have h2 := selGrid.two_le_gridAlpha
    have hle := selGrid.gridAlpha_le_fieldCard
    have h1 : (1 : ℕ) ≤ selGrid.toSel.selected.source.fieldCard := by omega
    exact_mod_cast h1
  -- Residual's `b5` domination from the `2·binom` widened form, using `cInner ≤ 2`.
  have hb5dom' :
      (cInner * ((Nat.choose
          (data.toR2Data.composition.outer.target.dimension +
            data.toR2Data.composition.outer.target.encodingDegree)
          data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
        + Real.log (selGrid.toSel.selected.Delta : ℝ)
        ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 := by
    refine le_trans ?_ hb5widen
    have hbinom : (0 : ℝ) ≤ ((Nat.choose
        (data.toR2Data.composition.outer.target.dimension +
          data.toR2Data.composition.outer.target.encodingDegree)
        data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ) := by positivity
    have hstep : cInner * ((Nat.choose
        (data.toR2Data.composition.outer.target.dimension +
          data.toR2Data.composition.outer.target.encodingDegree)
        data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ) ≤
        2 * ((Nat.choose
          (data.toR2Data.composition.outer.target.dimension +
            data.toR2Data.composition.outer.target.encodingDegree)
          data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hcInnerCap hbinom
    have := mul_le_mul_of_nonneg_right hstep hlogF0
    linarith
  -- The grid residual supplies the six `b0..b5` budgets from the caps and grid facts.
  obtain ⟨b0, b1, b2, b3, b4, b5, hbudget, hb0, hb1, hb2, hb3, hb4, hb5⟩ :=
    hresidual selGrid hrange hn₀ input externals hcOuter hcInner
      hfF hdim hkK hΔ hN hcOuterCap' hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5dom'
  exact ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hCle, hraw,
    b0, b1, b2, b3, b4, b5, hbudget, hb0, hb1, hb2, hb3, hb4, hb5⟩


/-- Almost-linear size core at the relaxed error scale: the counterpart of
`theorem14_almostLinearSize_core`, with the three `ε`-dependent selector facts at
`(log n) ^ Bs` and the scaled factor-exponent residual underneath. -/
theorem theorem14_almostLinearSize_core_scaled (family : BipartiteExpanderFamily)
    {α Bs : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hBs_lt : Bs < α)
    (Kw KF KK Kd Km : ℝ)
    (hKw : 0 ≤ Kw) (hKF : 0 ≤ KF) (hKK : 0 ≤ KK) (hKd : 0 ≤ Kd) (hKm : 0 ≤ Km)
    (Kc B1 : ℝ) (hKc : 0 ≤ Kc) (hB1sum : B1 + α < 1)
    (P0 : ℕ) (K0 B0 : ℝ) (hK0 : 0 ≤ K0) (hB0 : B0 < 1)
    (P5 : ℕ) (K5 B5 : ℝ) (hK5 : 0 ≤ K5) (hB5 : B5 < 1) :
    ∃ sizeC : ℝ, ∃ sizeN₀ : ℕ, 0 < sizeC ∧
      ∀ {ε : ℝ} {n k N : ℕ}
        (selGrid : Section96SelectedGridParametersFor
          family.toRightDegreeReductionProfile α n k N ε),
        section96ScaledParameterRange α Bs n k ε →
        sizeN₀ ≤ n →
        ∀ (input : Lemma95FinalRMHadLRConstructionInputRealized
            family.toRightDegreeReductionProfile lemma93PolyQ)
          (externals : Lemma95R2Externals_balanced family input),
          let data := lemma95_r2ProducerData_balanced_def family input externals
          input.input.source.rm.fieldCard = selGrid.toSel.selected.source.fieldCard →
          input.input.source.rm.dimension = selGrid.toSel.selected.source.dimension →
          input.input.subfieldKCard =
            selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree →
          input.input.Delta = selGrid.toSel.selected.Delta →
          input.input.tupleCount = N →
          (6 + 6 * ((4 * Nat.clog 2
                ((externals.section96.outer.selected.tupleArity + 1) *
                  externals.section96.outer.selected.source.encodingDegree + 1) : ℕ) : ℝ) +
              ((data.innerInput.tupleArity : ℝ) + 6))
            ≤ Kc * (Real.log n) ^ B1 →
          Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              ≤ KF * (Real.log n) ^ Bs + (Real.log n) ^ α →
          Real.log ((selGrid.toSel.selected.fieldPrime ^
              selGrid.toSel.selected.subfieldDegree : ℕ) : ℝ) ≤ KK * (Real.log n) ^ Bs →
          Real.log (selGrid.toSel.selected.Delta : ℝ) ≤ Kd * (Real.log n) ^ Bs →
          (selGrid.toSel.selected.source.dimension : ℝ) ≤ Km * (Real.log n) ^ (1 - α) →
          (data.toR2Data.composition.outer.target.dimension : ℝ)
              ≤ Kw * Real.log (Real.log n) →
          (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
                6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) * Real.log 2
              + (selGrid.toSel.selected.source.dimension : ℝ) *
                  (Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
                    - Real.log (selGrid.gridAlpha : ℝ))
              ≤ K0 * (Real.log (Real.log n)) ^ P0 * (Real.log n) ^ B0 →
          (2 *
                ((Nat.choose
                  (data.toR2Data.composition.outer.target.dimension +
                    data.toR2Data.composition.outer.target.encodingDegree)
                  data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
                Real.log (selGrid.toSel.selected.source.fieldCard : ℝ)
              + Real.log (selGrid.toSel.selected.Delta : ℝ)
              ≤ K5 * (Real.log (Real.log n)) ^ P5 * (Real.log n) ^ B5 →
          (((lemma95_output_of_producerData family input data).algorithm.params.size : ℕ) : ℝ) ≤
            sizeC * (((N + n : ℕ) : ℝ)) *
              Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) (theorem14Overhead n) := by
  obtain ⟨sizeC, sizeN₀, hsizeC_pos, hfac⟩ :=
    theorem14_almostLinearSize_factorExponents_grid_scaled family hα0 hα1 hBs_lt
      Kw KF KK Kd Km hKw hKF hKK hKd hKm Kc B1 hKc hB1sum P0 K0 B0 hK0 hB0 P5 K5 B5 hK5 hB5
  refine ⟨sizeC, sizeN₀, hsizeC_pos, ?_⟩
  intro ε n k N selGrid hrange hn₀ input externals data hfF hdim hkK hΔ hN
    hcOuterWiden hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5widen
  -- The grid residual supplies the raw size witnesses and the per-factor exponents.
  obtain ⟨C, cOuter, cInner, hC, hcOuter, hcInner, hCle, hraw, b0, b1, b2, b3, b4, b5,
      hbudget, hf0, hf1, hf2, hf3, hf4, hf5⟩ :=
    hfac selGrid hrange hn₀ input externals hfF hdim hkK hΔ hN
      hcOuterWiden hlogF hlogK hlogΔ hmBd hwBd hb0dom hb5widen
  -- Rewrite the per-factor bounds and the raw bound off `selGrid` onto the §9.5 `input`/`data`
  -- quantities by the linking equalities (`rfl` at the call site).
  have h2n : 2 ≤ n := hrange.1
  have hfF_pos : (0 : ℝ) < (input.input.source.rm.fieldCard : ℝ) := by
    rw [hfF]
    have h1 : (1 : ℕ) < selGrid.toSel.selected.source.fieldCard := by
      have := selGrid.two_le_gridAlpha
      have hle := selGrid.gridAlpha_le_fieldCard
      omega
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_of_lt h1)
  -- `n ≤ fF^m` from grid capacity `n ≤ h^m` and `h ≤ |F|`.
  have hn_le_fFm : (n : ℝ) ≤ ((input.input.source.rm.fieldCard ^
      input.input.source.rm.dimension : ℕ) : ℝ) := by
    rw [hfF, hdim]
    have h1 : n ≤ selGrid.toSel.selected.source.fieldCard ^
        selGrid.toSel.selected.source.dimension := by
      rw [selGrid.dimension_eq]
      exact le_trans selGrid.gridCapacity
        (Nat.pow_le_pow_left selGrid.gridAlpha_le_fieldCard _)
    exact_mod_cast h1
  -- Transport the per-factor exponent bounds onto the `input`/`data` factors.
  have hf0' : ((input.input.source.rm.fieldCard ^ input.input.source.rm.dimension : ℕ) : ℝ) ≤
      (n : ℝ) * Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b0 := by rw [hfF, hdim]; exact hf0
  have hf1' : Real.rpow (input.input.source.rm.fieldCard : ℝ) cOuter ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b1 := by rw [hfF]; exact hf1
  have hf2' : Real.rpow (input.input.subfieldKCard : ℝ)
      (2 * (input.input.source.rm.dimension : ℝ)) ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b2 := by rw [hkK, hdim]; exact hf2
  have hf3' : (input.input.Delta : ℝ) ^ (4 : ℕ) ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b3 := by rw [hΔ]; exact hf3
  have hf4' : (input.input.source.rm.fieldCard : ℝ) ^
      (data.toR2Data.composition.outer.target.dimension + 1) ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b4 := by rw [hfF]; exact hf4
  have hf5' :
      Real.rpow (input.input.source.rm.fieldCard : ℝ)
        (cInner *
          ((Nat.choose
            (data.toR2Data.composition.outer.target.dimension +
              data.toR2Data.composition.outer.target.encodingDegree)
            data.toR2Data.composition.outer.target.dimension : ℕ) : ℝ)) *
        (input.input.Delta : ℝ) ≤
      Real.rpow (((Nat.max n 2 : ℕ) : ℝ)) b5 := by rw [hfF, hΔ]; exact hf5
  -- Apply `theorem14_almostLinearSize_core_pure` (`w := target.dimension`, `e := encodingDegree`).
  have hcore := theorem14_almostLinearSize_core_pure
    (lemma95_output_of_producerData family input data).algorithm.params.size N n
    input.input.source.rm.dimension input.input.source.rm.fieldCard
    input.input.subfieldKCard input.input.Delta
    data.toR2Data.composition.outer.target.dimension
    data.toR2Data.composition.outer.target.encodingDegree
    C cOuter cInner sizeC hC h2n hCle hsizeC_pos hfF_pos hn_le_fFm
    hbudget hf0' hf1' hf2' hf3' hf4' hf5' (by rw [hN] at hraw; exact hraw)
  exact hcore


end

end
end PCP.MRTwoQuery
