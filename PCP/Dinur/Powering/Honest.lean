import PCP.Dinur.SelfLoop.FinitePower
import PCP.Dinur.Amplification.BaseGraphBridge
import PCP.Dinur.SelfLoop.MomentBounds
import PCP.Dinur.Amplification.Numerics

/-!
# The honest, non-wrapper self-looped powering headline (Step 2 of the critical path)

`PCP/Dinur/MainStep/Assembly.lean`'s `powerContractOfData` is a fixed-instance wrapper:
`power := fun _ => P.power t`, with a soundness hypothesis `hunsat` quantified over
*every* base graph `G`, even though the only genuinely-proven amplification bound is
about `P`'s own canonical `baseGraph`.  That shape cannot be honestly discharged for an
arbitrary input graph.

This file records the actual **non-wrapper** specialization the assembly needs:
for `P`'s own canonical base graph `P.baseGraph` (`PoweringData.baseGraph`,
`Spectral/BaseGraphBridge.lean`),

  `(p²c₁²/(2c₂))·√t·min (P.baseGraph.UNSAT) (1/t) ≤ (P.selfLoopPower t).UNSAT`.

The legacy theorem below is obtained by specializing the already-proven, `base`-generic
`UNSAT_selfLoopPower_ge_amplified` (`Spectral/SelfLoopFinitePower.lean:282`, itself the
finite-graph transfer of `lazy_UNSAT_selfLoopPower_ge_amplified`,
`Spectral/SelfLoopAmplification.lean:157`, via `UNSAT_selfLoopPower_eq_selfLoopUNSAT`,
`SelfLoopFinitePower.lean:264`) at `base := P.baseGraph`, with the free comparison
parameter `rho` **set concretely** to the rejecting-edge fraction
`P.rejectingEdgeFrac t sigmaTilde P.baseGraph` and its comparison hypothesis discharged
by the PROVED `UNSAT_le_rejectingEdgeFrac` (`WalkMeasure.lean:308`, Dinur's Eq (6)
`|F|/|E| ≥ UNSAT(G)`), rather than left as an arbitrary hypothesis `hmin_le_rho`.

The main theorem is the `σ`-generic statement
`UNSAT_selfLoopPower_ge_amplified_baseGraphOn`: it removes the legacy
`hpopAnchor`/`hpopP`/`hpopS` assumptions by using one fixed decoder
`σ`, usually `P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb`, on both the
walk-side indicators and the base-graph rejected-edge fraction.

The first/second moment producers are now proved elsewhere:
`LazyFirstMoment.lazy_lemma_6_2On` and
`LazyMomentBounds.lazy_lemma_6_3_closedOn`.  Accordingly, `hEN`/`hEN2`
remain explicit hypotheses of the intermediate headlines. The theorem
`UNSAT_selfLoopPower_ge_amplified_baseGraph_closedOn` below assembles the
window/numeric side conditions, a minimizing powered assignment, and mass
normalization. Its inputs still include `2 ≤ P.d`, `0 ≤ lam < 2 * P.d`, a
distinguished all-ones eigenvector, and the absolute eigenvalue bound `hgap`
on the other eigenvectors of `P.baseGraph`.

A companion linear size bound for `P.baseGraph` itself is also recorded
(`selfLoopPower_size_linear_baseGraph`), directly instantiating the proved
`size_selfLoopPower_le_const_mul_size` (`SelfLoopFinitePower.lean:216`) at
`G := P.baseGraph` — the exact shape `PowerContract.size_linear` will eventually need,
without assembling a full `PowerContract` instance.
-/

namespace PCP
namespace Dinur

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- **The honest, non-wrapper self-looped amplification headline for `P.baseGraph`.**

Specializes `UNSAT_selfLoopPower_ge_amplified` at `base := P.baseGraph` (the canonical
constraint graph carrying `P`'s own `rel`, `Spectral/BaseGraphBridge.lean`) and sets the
free comparison parameter `rho` to the concrete rejecting-edge fraction
`P.rejectingEdgeFrac t sigmaTilde P.baseGraph`, discharging the resulting
`min P.baseGraph.UNSAT (1/t) ≤ rho` side-condition by the PROVED
`UNSAT_le_rejectingEdgeFrac` (Dinur's Eq (6), `base.UNSAT ≤ |F|/|E|`) composed with
`min_le_left`.

This is retained as the legacy, hpop-carrying specialization.  The moment
bounds are explicit hypotheses here because this theorem is only the base-graph
specialization layer; the hpop-free `On` theorem below is the current serious
assembly target. -/
theorem UNSAT_selfLoopPower_ge_amplified_baseGraph [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hENpos : 0 < P.lazy_expectN t sigmaTilde)
    (hEN : c1 * Real.sqrt t * P.rejectingEdgeFrac t sigmaTilde P.baseGraph ≤
      P.lazy_expectN t sigmaTilde / P.selfLoopMassTotal t)
    (hEN2 : P.lazy_expectNcountSq t sigmaTilde / P.selfLoopMassTotal t
      ≤ c2 * Real.sqrt t * P.rejectingEdgeFrac t sigmaTilde P.baseGraph)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t)
    (hpopAnchor : ∀ m : V, P.popularOpinion t sigmaTilde m
      = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m)
    (hpopP : ∀ i ∈ middleWindow t, ∀ m : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (i - 1) m)
    (hpopS : ∀ i ∈ middleWindow t, ∀ m' : V,
      P.selfLoopPopular t sigmaTilde P.lazyMoveProb (ballRadius t) m'
        = P.selfLoopPopular t sigmaTilde P.lazyMoveProb (t - i) m') :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) *
        Real.sqrt t * min P.baseGraph.UNSAT (1 / t) ≤
      (P.selfLoopPower t).UNSAT := by
  have hmin_le_rho : min P.baseGraph.UNSAT (1 / t) ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph :=
    le_trans (min_le_left _ _) (P.UNSAT_le_rejectingEdgeFrac t sigmaTilde P.baseGraph)
  exact P.UNSAT_selfLoopPower_ge_amplified hd hd2 t P.baseGraph sigmaTilde c1 c2
    (P.rejectingEdgeFrac t sigmaTilde P.baseGraph) hc1 hc2 hmin_le_rho hENpos hEN hEN2
    hmin hZtot hpopAnchor hpopP hpopS

/-- **The honest, non-wrapper self-looped amplification headline for `P.baseGraph`,
`σ`-generic (popularity refactor, Layer 2b — the serious-path headline, hpop-free).**

The hpop-free port of `UNSAT_selfLoopPower_ge_amplified_baseGraph`.  Specializes the
`σ`-generic finite headline `UNSAT_selfLoopPower_ge_amplifiedOn` at `base := P.baseGraph`,
with the free density `rho` set to the concrete `σ`-generic rejecting fraction
`P.baseGraph.unsatFracOn σ`.

CRITICAL (Eq (6), the min-step): the resulting `min P.baseGraph.UNSAT (1/t) ≤ rho`
side-condition is discharged by the fully general `ConstraintGraph.UNSAT_le`
(`P.baseGraph.UNSAT ≤ P.baseGraph.unsatFracOn σ` for ANY `σ`, Dinur's Eq (6)) composed with
`min_le_left` — NO plurality/`popularOpinion` property is needed (the legacy version routed
through `UNSAT_le_rejectingEdgeFrac`, which is pinned to `popularOpinion`).

The moment bounds `hEN`/`hEN2` are stated on the proved `On` moment objects and
on `P.baseGraph.unsatFracOn σ`.  They are intended to be discharged by
`lazy_lemma_6_2On` and `lazy_lemma_6_3_closedOn` in the next closed assembly
theorem; this specialization keeps them explicit only to separate the algebraic
base-graph/min-step from the remaining finite numeric and spectral-witness
plumbing.  ALL of `hpopAnchor`/`hpopP`/`hpopS` are GONE. -/
theorem UNSAT_selfLoopPower_ge_amplified_baseGraphOn [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hENpos : 0 < P.lazy_expectNOn t sigmaTilde σ)
    (hEN : c1 * Real.sqrt t * P.baseGraph.unsatFracOn σ ≤
      P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t)
    (hEN2 : P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t
      ≤ c2 * Real.sqrt t * P.baseGraph.unsatFracOn σ)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hZtot : 0 < P.selfLoopMassTotal t) :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) *
        Real.sqrt t * min P.baseGraph.UNSAT (1 / t) ≤
      (P.selfLoopPower t).UNSAT := by
  have hmin_le_rho : min P.baseGraph.UNSAT (1 / t) ≤ P.baseGraph.unsatFracOn σ :=
    le_trans (min_le_left _ _) (P.baseGraph.UNSAT_le σ)
  exact P.UNSAT_selfLoopPower_ge_amplifiedOn hd hd2 t P.baseGraph sigmaTilde σ c1 c2
    (P.baseGraph.unsatFracOn σ) hc1 hc2 hmin_le_rho hENpos hEN hEN2 hmin hZtot

/-- **The dense-anchor branch of the closed headline (`F`-truncation, now proven).**  In the
DENSE regime `1/t < ρ := unsatFracOn σ`, Dinur's construction truncates the rejecting
dart set `F` to a subset of relative size `min(ρ, 1/t) = 1/t` and re-runs the first/second
moment analysis on that subset, yielding the SAME amplification bound (same constants
`c1 = ε²/2`, `c2`, hence the same `β = p²c₁²/(2c₂)`) as the sparse branch.

This is realised WITHOUT any new bijection via the **weighted-kernel** analogue of the
truncation: for the truncation weight `w := 1/(t·ρ)` (so the effective density is
`ρ_w = w·ρ = 1/t`), the Paley–Zygmund statistic is the scaled hit count `w·N`.  The first
moment scales as `w·E[N]` (linearity), and the second moment closes at the truncated density
`ρ_w` via `lazy_lemma_6_3_closed_scaledOn` (the `w²`-scaled envelope, `henv` re-derived at
`ρ_w = 1/t` by `henv_arith` — legal since `ρ_w·t = 1`, whereas the envelope FAILS at `ρ` in
the dense regime).  The scaled headline `UNSAT_selfLoopPower_ge_amplified_scaledOn` (whose
rejection link is unchanged since `{w·N>0} = {N>0}`) then delivers the bound at
`rho = 1/t`, with `min UNSAT (1/t) ≤ 1/t` discharged by `min_le_right`. -/
theorem selfLoopPower_UNSAT_ge_dense_anchor [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd : 0 < P.d) (hd2 : 2 ≤ P.d) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (σ : Assignment V S)
    (ε : ℝ) (hε : 0 < ε)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (hr0 : 0 ≤ P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))
    (hr1 : P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) < 1)
    (hrpos : 0 < 1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))))
    (c2 : ℝ)
    (hc2def : c2 = 6 + 4 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))))
    (c1 : ℝ) (hc1def : c1 = ε ^ 2 / 2)
    (hper : ∀ i ∈ middleWindow t,
      (ε ^ 2) * P.baseGraph.unsatFracOn σ ≤ P.lazy_expectNiOn t sigmaTilde σ i)
    (hT4 : 4 ≤ t)
    (hmass1 : P.selfLoopMassTotal t = 1)
    (hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t)
    (hdense : (1 : ℝ) / t < P.baseGraph.unsatFracOn σ) :
    (P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2)) *
        Real.sqrt t * min P.baseGraph.UNSAT (1 / t) ≤
      (P.selfLoopPower t).UNSAT := by
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have : 0 < t := by omega
    exact_mod_cast this
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hρ0 : 0 ≤ P.baseGraph.unsatFracOn σ := P.baseGraph.unsatFracOn_nonneg σ
  have hρpos : 0 < P.baseGraph.unsatFracOn σ := lt_trans (by positivity) hdense
  have hc1pos : 0 < c1 := by rw [hc1def]; positivity
  have hc2pos : 0 < c2 := by
    rw [hc2def]
    have h4 : 0 < 4 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))) :=
      div_pos (by norm_num) hrpos
    linarith
  -- the truncation weight `w := 1/(t·ρ)`, effective density `w·ρ = 1/t`, `w ≤ 1`
  set w : ℝ := 1 / ((t : ℝ) * P.baseGraph.unsatFracOn σ) with hwdef
  have htρpos : 0 < (t : ℝ) * P.baseGraph.unsatFracOn σ := mul_pos htpos hρpos
  have hw0 : 0 < w := by rw [hwdef]; positivity
  have hwρ : w * P.baseGraph.unsatFracOn σ = 1 / (t : ℝ) := by
    rw [hwdef]; field_simp
  have htρ1 : 1 < P.baseGraph.unsatFracOn σ * (t : ℝ) := (div_lt_iff₀ htpos).mp hdense
  have hw1 : w ≤ 1 := by
    rw [hwdef, div_le_one htρpos]; nlinarith [htρ1]
  -- first moment `c1·√t·ρ ≤ E[N]`
  have hwin : c1 * Real.sqrt t ≤ ε ^ 2 * ((middleWindow t).card : ℝ) := by
    rw [hc1def]; exact hwin_of_card ε t hT4 hε
  have h62 := P.lazy_lemma_6_2On t sigmaTilde σ ε c1 hρ0 hper hwin
  have hENpos : 0 < P.lazy_expectNOn t sigmaTilde σ :=
    lt_of_lt_of_le (mul_pos (mul_pos hc1pos hsqrt_pos) hρpos) h62
  -- second moment: diagonal, regime, and the `w²`-scaled envelope at `ρ_w = w·ρ = 1/t`
  have hdiag : ∑ i ∈ middleWindow t, P.lazy_expectZiOn t σ i =
      ((middleWindow t).card : ℝ) * P.baseGraph.unsatFracOn σ :=
    P.lazy_sum_expectZiOn_eq t σ hd (fun i hi =>
      ⟨(middleWindow_hi_bounds t hT4 hi).1, (middleWindow_hi_bounds t hT4 hi).2.1⟩)
  have hreg := middleWindow_hreg t hT4
  have hwρnn : 0 ≤ w * P.baseGraph.unsatFracOn σ := by rw [hwρ]; positivity
  have hρt_w : (w * P.baseGraph.unsatFracOn σ) * (t : ℝ) ≤ 1 := by
    rw [hwρ, one_div_mul_cancel (ne_of_gt htpos)]
  have henv_raw := henv_arith ((middleWindow t).card : ℝ)
    (w * P.baseGraph.unsatFracOn σ)
    (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) t (by omega)
    (by positivity) (middleWindow_card_le t) hwρnn hρt_w hrpos
  have henv :
      ((middleWindow t).card : ℝ) * (w * P.baseGraph.unsatFracOn σ) +
        (((middleWindow t).card : ℝ) ^ 2 * (w * P.baseGraph.unsatFracOn σ) ^ 2 +
          ((middleWindow t).card : ℝ) * (w * P.baseGraph.unsatFracOn σ) *
            (2 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))))))
        ≤ c2 * Real.sqrt t * (w * P.baseGraph.unsatFracOn σ) := by
    rw [hc2def]; exact henv_raw
  have h63 := P.lazy_lemma_6_3_closed_scaledOn hd t σ lam hlam0 hlamd c2 i₀ cc hb hgap
    hρ0 hr0 hr1 hreg hdiag w hw0 hw1 henv
  -- assemble the scaled moment hypotheses at `rho = 1/t`
  have hEN : c1 * Real.sqrt t * (1 / (t : ℝ)) ≤
      w * (P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t) := by
    rw [hmass1, div_one]
    calc c1 * Real.sqrt t * (1 / (t : ℝ))
        = w * (c1 * Real.sqrt t * P.baseGraph.unsatFracOn σ) := by rw [← hwρ]; ring
      _ ≤ w * P.lazy_expectNOn t sigmaTilde σ := mul_le_mul_of_nonneg_left h62 hw0.le
  have hEN2 : w ^ 2 * (P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t) ≤
      c2 * Real.sqrt t * (1 / (t : ℝ)) := by
    rw [hmass1, div_one]
    calc w ^ 2 * P.lazy_expectNcountSqOn t σ
        ≤ c2 * Real.sqrt t * (w * P.baseGraph.unsatFracOn σ) := h63
      _ = c2 * Real.sqrt t * (1 / (t : ℝ)) := by rw [hwρ]
  exact P.UNSAT_selfLoopPower_ge_amplified_scaledOn hd hd2 t P.baseGraph sigmaTilde σ
    c1 c2 (1 / (t : ℝ)) w hc1pos hc2pos hw0 (min_le_right _ _) hENpos hEN hEN2 hmin
    (by rw [hmass1]; norm_num)

/-- **The closed `σ`-anchored self-looped powering soundness headline (Step 2, closed).**
All moment side-conditions of `UNSAT_selfLoopPower_ge_amplified_baseGraphOn` are discharged
internally, leaving as inputs ONLY the degree bound `hd2` and the spectral-witness data
(`hb`/`hgap`, produced downstream by the signed spectral-gap witness).  For a fixed
`β = p²·c₁²/(2c₂)` (with `p = lazyMoveProb`, `c₁ = (τ/(4|S|))²/2` from the uniform Lemma-6.4
constant `τ`, and `c₂ = 6 + 4/(1−r)` for the lazy decay base `r`), and a threshold `T`
(from the window/move-tail eventuallies), the amplification bound holds for all `t ≥ T`.

All three density regimes are now fully proven (no `sorry`).  The SPARSE case `0 < ρ ≤ 1/t`
and the trivial `ρ = 0` case are assembled here from `lazy_lemma_6_2On` (first moment, via
the uniform v3 per-index bound and `hwin_of_card`), `lazy_lemma_6_3_closedOn` (second
moment, via `henv_arith` and the decay-base lemmas), the mass normalization
`selfLoopMassTotal_eq_one`, and the `inf'`-minimizing powered assignment.  The DENSE case
`1/t < ρ` is discharged by `selfLoopPower_UNSAT_ge_dense_anchor` — Dinur's `F`-truncation
realised via the weighted-kernel analogue (truncation weight `w = 1/(t·ρ)`, effective
density `ρ_w = w·ρ = 1/t`, the `w²`-scaled second-moment envelope
`lazy_lemma_6_3_closed_scaledOn`, and the scaled headline
`UNSAT_selfLoopPower_ge_amplified_scaledOn`). -/
theorem UNSAT_selfLoopPower_ge_amplified_baseGraph_closedOn [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (hd2 : 2 ≤ P.d)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      β * Real.sqrt t * min P.baseGraph.UNSAT (1 / t) ≤ (P.selfLoopPower t).UNSAT := by
  have hd : 0 < P.d := by omega
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hp0 : 0 < P.lazyMoveProb := P.lazyMoveProb_pos hd2
  have hp1 : P.lazyMoveProb < 1 := by
    unfold PoweringData.lazyMoveProb
    have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
    have hpos : 0 < 1 / (P.d : ℝ) := by positivity
    linarith
  -- bridge constant `c` for the uniform v3 constant-choice condition `hS`
  obtain ⟨c, hcpc, hS⟩ :=
    exists_bridge_const hp0 hp1 (Fintype.card S) Fintype.card_pos
  -- the uniform Lemma-6.4 constant `τ, n₀` (independent of `t`, `sigmaTilde`, `i`)
  obtain ⟨τ, hτ0, hτ1, n₀, hmain⟩ := P.lazy_expectNiOn_ge_v3_uniform hcpc hd hp0 hp1 hS
  set ε : ℝ := τ / (4 * (Fintype.card S : ℝ)) with hεdef
  have hε : 0 < ε := by rw [hεdef]; exact div_pos hτ0 (by linarith [hcardS])
  -- decay base `r` and the envelope constant `c₂`
  have hr0 : 0 ≤ P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) :=
    P.lazy_decay_base_nonneg hd lam hlam0
  have hr1 : P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)) < 1 :=
    P.lazy_decay_base_lt_one hd2 lam hlam0 hlam
  have hrpos : 0 < 1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) := by linarith
  set c2 : ℝ := 6 + 4 / (1 - (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d)))) with hc2def
  have hc2pos : 0 < c2 := by
    rw [hc2def]; have h4 : 0 < 4 / (1 - (P.lazyStayProb +
      P.lazyMoveProb * (lam / (2 * P.d)))) := div_pos (by norm_num) hrpos
    linarith
  set c1 : ℝ := ε ^ 2 / 2 with hc1def
  have hc1pos : 0 < c1 := by rw [hc1def]; exact div_pos (pow_pos hε 2) (by norm_num)
  -- move-tail threshold `Tmove`
  have hpd : P.lazyMoveProb ≤ 1 - 1 / (P.d : ℝ) := le_of_eq rfl
  obtain ⟨Tmove, hmove_all⟩ :=
    moveTail_eventually hd2 (P.lazyMoveProb_nonneg hd) (P.lazyMoveProb_le_one hd) hpd hε
  refine ⟨P.lazyMoveProb ^ 2 * c1 ^ 2 / (2 * c2), ?_,
    max (max 4 (sizeThreshold n₀)) Tmove, ?_⟩
  · exact div_pos (mul_pos (pow_pos hp0 2) (pow_pos hc1pos 2)) (by linarith)
  · intro t hT
    have hT4 : 4 ≤ t :=
      le_trans (le_trans (le_max_left 4 (sizeThreshold n₀)) (le_max_left _ Tmove)) hT
    have hTsz : sizeThreshold n₀ ≤ t :=
      le_trans (le_trans (le_max_right 4 (sizeThreshold n₀)) (le_max_left _ Tmove)) hT
    have hTm : Tmove ≤ t := le_trans (le_max_right (max 4 (sizeThreshold n₀)) Tmove) hT
    have htpos : (0 : ℝ) < (t : ℝ) := by
      have : 0 < t := by omega
      exact_mod_cast this
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
    have hmass1 : P.selfLoopMassTotal t = 1 := P.selfLoopMassTotal_eq_one t hd
    -- the `inf'`-minimizing powered assignment
    obtain ⟨sigmaTilde, -, hmineq⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (P.selfLoopWeightedUnsatFracOn t)
    have hmin : P.selfLoopWeightedUnsatFracOn t sigmaTilde = P.selfLoopUNSAT t := hmineq.symm
    set σ : Assignment V S := P.selfLoopPopularOpinion t sigmaTilde P.lazyMoveProb with hσdef
    have hρ0 : 0 ≤ P.baseGraph.unsatFracOn σ := P.baseGraph.unsatFracOn_nonneg σ
    by_cases hρle : P.baseGraph.unsatFracOn σ ≤ 1 / (t : ℝ)
    · -- SPARSE (or zero) regime
      rcases eq_or_lt_of_le hρ0 with hρ0eq | hρpos
      · -- `ρ = 0`: `min UNSAT (1/t) = 0`, so LHS `= 0 ≤ UNSAT(power)`.
        have hUle : P.baseGraph.UNSAT ≤ P.baseGraph.unsatFracOn σ := P.baseGraph.UNSAT_le σ
        have hUnn : 0 ≤ P.baseGraph.UNSAT := ConstraintGraph.UNSAT_nonneg _
        have hU0 : P.baseGraph.UNSAT = 0 := by rw [← hρ0eq] at hUle; linarith
        have hmin0 : min P.baseGraph.UNSAT (1 / (t : ℝ)) = 0 := by
          rw [hU0, min_eq_left (by positivity)]
        rw [hmin0, mul_zero]
        exact ConstraintGraph.UNSAT_nonneg _
      · -- `0 < ρ ≤ 1/t`: the fully-proven amplification path
        -- per-index first moment lower bound
        have hper : ∀ i ∈ middleWindow t,
            (ε ^ 2) * P.baseGraph.unsatFracOn σ ≤ P.lazy_expectNiOn t sigmaTilde σ i := by
          intro i hi
          obtain ⟨hi1, hile, hiP1, hiS1⟩ := middleWindow_hi_bounds t hT4 hi
          obtain ⟨hn0P, hwP1, hwP2⟩ := middleWindow_sqrt_size_prefix n₀ t hTsz i hi
          obtain ⟨hn0S, hwS1, hwS2⟩ := middleWindow_sqrt_size_suffix n₀ t hTsz i hi
          obtain ⟨hmoveP, hradP, hmoveS, hradS⟩ := hmove_all t hTm i hi
          rw [hσdef]
          exact hmain t sigmaTilde i hi1 hile hiP1 hn0P hwP1 hwP2 hmoveP hradP hiS1
            hn0S hwS1 hwS2 hmoveS hradS
        -- first moment `hEN`
        have hwin : c1 * Real.sqrt t ≤ ε ^ 2 * ((middleWindow t).card : ℝ) := by
          rw [hc1def]; exact hwin_of_card ε t hT4 hε
        have h62 := P.lazy_lemma_6_2On t sigmaTilde σ ε c1 hρ0 hper hwin
        have hEN : c1 * Real.sqrt t * P.baseGraph.unsatFracOn σ ≤
            P.lazy_expectNOn t sigmaTilde σ / P.selfLoopMassTotal t := by
          rw [hmass1, div_one]; exact h62
        have hENpos : 0 < P.lazy_expectNOn t sigmaTilde σ := by
          have hlb : 0 < c1 * Real.sqrt t * P.baseGraph.unsatFracOn σ :=
            mul_pos (mul_pos hc1pos hsqrt_pos) hρpos
          exact lt_of_lt_of_le hlb h62
        -- second moment `hEN2`
        have hreg2 : ∀ i ∈ middleWindow t, 1 ≤ i ∧ i ≤ t := fun i hi =>
          ⟨(middleWindow_hi_bounds t hT4 hi).1, (middleWindow_hi_bounds t hT4 hi).2.1⟩
        have hdiag := P.lazy_sum_expectZiOn_eq t σ hd hreg2
        have hcard0 : (0 : ℝ) ≤ ((middleWindow t).card : ℝ) := by positivity
        have hρt : P.baseGraph.unsatFracOn σ * (t : ℝ) ≤ 1 := (le_div_iff₀ htpos).mp hρle
        have henv := henv_arith ((middleWindow t).card : ℝ) (P.baseGraph.unsatFracOn σ)
          (P.lazyStayProb + P.lazyMoveProb * (lam / (2 * P.d))) t (by omega) hcard0
          (middleWindow_card_le t) hρ0 hρt hrpos
        have h63 := P.lazy_lemma_6_3_closedOn hd t σ lam hlam0 (le_of_lt hlam) c2 i₀ cc hb hgap
          hρ0 hr0 hr1 (middleWindow_hreg t hT4) hdiag henv
        have hEN2 : P.lazy_expectNcountSqOn t σ / P.selfLoopMassTotal t ≤
            c2 * Real.sqrt t * P.baseGraph.unsatFracOn σ := by
          rw [hmass1, div_one]; exact h63
        have hZtot : 0 < P.selfLoopMassTotal t := by rw [hmass1]; norm_num
        exact P.UNSAT_selfLoopPower_ge_amplified_baseGraphOn hd hd2 t sigmaTilde σ
          c1 c2 hc1pos hc2pos hENpos hEN hEN2 hmin hZtot
    · -- DENSE regime `1/t < ρ`: the honest `F`-truncation, via the weighted-kernel analogue
      push Not at hρle
      have hper : ∀ i ∈ middleWindow t,
          (ε ^ 2) * P.baseGraph.unsatFracOn σ ≤ P.lazy_expectNiOn t sigmaTilde σ i := by
        intro i hi
        obtain ⟨hi1, hile, hiP1, hiS1⟩ := middleWindow_hi_bounds t hT4 hi
        obtain ⟨hn0P, hwP1, hwP2⟩ := middleWindow_sqrt_size_prefix n₀ t hTsz i hi
        obtain ⟨hn0S, hwS1, hwS2⟩ := middleWindow_sqrt_size_suffix n₀ t hTsz i hi
        obtain ⟨hmoveP, hradP, hmoveS, hradS⟩ := hmove_all t hTm i hi
        rw [hσdef]
        exact hmain t sigmaTilde i hi1 hile hiP1 hn0P hwP1 hwP2 hmoveP hradP hiS1
          hn0S hwS1 hwS2 hmoveS hradS
      exact P.selfLoopPower_UNSAT_ge_dense_anchor hd hd2 t sigmaTilde σ ε hε
        lam hlam0 (le_of_lt hlam) i₀ cc hb hgap hr0 hr1 hrpos c2 hc2def c1 hc1def
        hper hT4 hmass1 hmin hρle

/-- **Companion linear size bound**, at `G := P.baseGraph`: the exact
`PowerContract.size_linear` shape a future assembly needs alongside
`UNSAT_selfLoopPower_ge_amplified_baseGraph`, directly instantiating the proved
`size_selfLoopPower_le_const_mul_size`. -/
theorem selfLoopPower_size_linear_baseGraph (P : PoweringData V S) (t : ℕ)
    (hd : 0 < P.d) [Nonempty V] :
    ((P.selfLoopPower t).size : ℝ) ≤
      ((1 + P.d ^ (2 * t) : ℕ) : ℝ) * (P.baseGraph.size : ℝ) :=
  P.size_selfLoopPower_le_const_mul_size t hd P.baseGraph

end PoweringData

end Dinur
end PCP
