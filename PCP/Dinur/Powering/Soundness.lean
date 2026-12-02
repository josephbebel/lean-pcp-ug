import PCP.Dinur.Powering.WalkMeasure
import PCP.Dinur.Amplification.MomentAssembly
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Powering soundness: moment bounds give `√t` amplification of `UNSAT` (Dinur §6.1)

This module derives the `UNSAT` lower bound for graph powering (Lemma 1.6 / Lemma 6.1, §6 of
I. Dinur, *The PCP theorem by gap amplification*) from the two moment estimates. For the
uniform measure on length-`t` walks (`PoweringData.walkSpace`) it assumes

* **Lemma 6.2 (first moment)**: `E[N] ≥ c₁·√t·ρ`, and
* **Lemma 6.3 (second moment)**: `0 < E[N²] ≤ c₂·√t·ρ`,

for some `ρ ≥ min(UNSAT(base), 1/t)`; in the paper `ρ` is the density `|F|/|E|` of Eq. (6).

The derivation has two steps:

1. `ConstraintGraph.amplification_envelope` turns the two moment bounds into
   `(c₁²/c₂)·√t·min(u, 1/t) ≤ Pr[N>0] = ∑_{N>0} w` (Equation (7) of the paper, via the
   Paley–Zygmund inequality, Fact 2.6).
2. The rejection bound `Pr[N>0] ≤ UNSAT(Gᵗ)` (`PoweringData.prob_Ncount_pos_le_UNSAT_power`,
   which rests on `walkRejects_of_Ncount_pos`) is applied on the right.

Together they give `(c₁²/c₂)·√t·min(UNSAT(base), 1/t) ≤ UNSAT(Gᵗ)`, the amplification bound
with `β = c₁²/c₂`. The moment estimates themselves are proved for the walk measure of the
self-looped graph, giving `PoweringData.lazy_UNSAT_selfLoopPower_ge_amplified` in
`PCP.Dinur.SelfLoop.Amplification`; the abstract statement `amplification_to_unsat` here is
independent of that development.

## Main results

* `amplification_to_unsat`: on an arbitrary finite weighted sample space `(s, w, N)`, the moment
  hypotheses and a bound `∑_{N>0} w ≤ U` give `(c₁²/c₂)·√t·min(u, 1/t) ≤ U`.
* `uniform_filter_sum`: for the uniform weights,
  `∑_{i∈s.filter p} (1/|s|) = |s.filter p| / |s|`, which identifies `∑_{N>0} w` with the
  probability `Pr[N>0]`.
* `walk_amplification_to_unsat`: the case of `walkSpace` with uniform weights
  `w ≡ 1/|walkSpace t|` and `N = Ncount`; the rejection bound is proved from
  `prob_Ncount_pos_le_UNSAT_power`, and the two moment bounds are hypotheses.
* `UNSAT_power_ge_amplified_of_moments`: the resulting amplification bound (`β = c₁²/c₂`) for the
  uniform walk space, with the moment bounds as hypotheses.
-/

namespace PCP.Dinur
section

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## From the moment bounds to an `UNSAT` bound, on an abstract sample space -/

/-- **Moment bounds give an `UNSAT` bound.** On a finite weighted sample space `(s, w, N)` with
`w, N ≥ 0`, let `c₁, c₂ > 0`, `t, u ≥ 0` and `rho ≥ min(u, 1/t)`. If
`E[N] ≥ c₁·√t·rho`, `0 < E[N²] ≤ c₂·√t·rho` and the mass `∑_{N>0} w` is at most `U`, then
`(c₁²/c₂)·√t·min(u, 1/t) ≤ U`.

The proof is Equation (7) (`amplification_envelope`) followed by `Pr[N>0] ≤ U`. -/
theorem amplification_to_unsat {ι : Type*}
    (s : Finset ι) (w N : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hN : ∀ i ∈ s, 0 ≤ N i)
    (c1 c2 t u rho U : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hmin_le_rho : min u (1 / t) ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤ ∑ i ∈ s, w i * N i)
    (hEN2pos : 0 < ∑ i ∈ s, w i * N i ^ 2)
    (hEN2 : (∑ i ∈ s, w i * N i ^ 2) ≤ c2 * Real.sqrt t * rho)
    (hrej : (∑ i ∈ s.filter (fun i => 0 < N i), w i) ≤ U) :
    (c1 ^ 2 / c2) * Real.sqrt t * min u (1 / t) ≤ U := by
  -- Equation (7): the moment bounds give the lower bound on `Pr[N>0]`
  have henv :
      (c1 ^ 2 / c2) * Real.sqrt t * min u (1 / t) ≤
        (∑ i ∈ s.filter (fun i => 0 < N i), w i) :=
    ConstraintGraph.amplification_envelope s w N hw hN c1 c2 t u rho
      hc1 hc2 ht hu hmin_le_rho hEN hEN2pos hEN2
  exact le_trans henv hrej

/-! ## The uniform measure identity -/

variable [Fintype S] [DecidableEq S]

/-- **Uniform-measure sum over a subset.** With the uniform weights `w ≡ 1/|s|`,
`∑_{i∈s.filter p} w i = |s.filter p| / |s|`. This identifies `∑_{N>0} w` in
`amplification_to_unsat` with the probability `Pr[N>0]` on the walk space. -/
theorem uniform_filter_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ _i ∈ s.filter p, (1 / (s.card : ℝ))) =
      ((s.filter p).card : ℝ) / (s.card : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## The walk sample space -/

/-- **Amplification on the walk space.** The case of `amplification_to_unsat` for the uniform
distribution on length-`t` walks (`w ≡ 1/|walkSpace t|`, `N = Ncount`) and a minimizing powered
assignment `sigmaTilde`; the rejection bound `Pr[N>0] ≤ UNSAT(Gᵗ)` of §6 is proved from
`prob_Ncount_pos_le_UNSAT_power`.

The remaining hypotheses are the moment bounds (Lemmas 6.2/6.3) on the walk space, for some
`rho ≥ min(u, 1/t)`:
* `hEN`: `c₁·√t·rho ≤ E[N]` (first moment), and
* `hEN2pos`, `hEN2`: `0 < E[N²] ≤ c₂·√t·rho` (second moment),

with `E[N] = ∑ x∈walkSpace, (1/|walkSpace|)·N(x)`. The conclusion is
`(c₁²/c₂)·√t·min(u, 1/t) ≤ UNSAT(Gᵗ)`. -/
theorem walk_amplification_to_unsat [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hmin : (P.power t).unsatFracOn sigmaTilde = (P.power t).UNSAT)
    (hcard : 0 < (P.walkSpace t).card)
    (c1 c2 u rho : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hu : 0 ≤ u)
    (hmin_le_rho : min u (1 / t) ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤
      ∑ x ∈ P.walkSpace t,
        (1 / ((P.walkSpace t).card : ℝ)) *
          ((P.Ncount t sigmaTilde x : ℝ)))
    (hEN2pos : 0 < ∑ x ∈ P.walkSpace t,
        (1 / ((P.walkSpace t).card : ℝ)) *
          ((P.Ncount t sigmaTilde x : ℝ)) ^ 2)
    (hEN2 : (∑ x ∈ P.walkSpace t,
        (1 / ((P.walkSpace t).card : ℝ)) *
          ((P.Ncount t sigmaTilde x : ℝ)) ^ 2) ≤
      c2 * Real.sqrt t * rho) :
    (c1 ^ 2 / c2) * Real.sqrt t * min u (1 / t) ≤ (P.power t).UNSAT := by
  classical
  -- uniform weights and the random variable `N`
  set s := P.walkSpace t with hs
  set w : ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ :=
    fun _ => 1 / (s.card : ℝ) with hwdef
  set N : ((u : V) × (v : V) × P.toGraph.Walk u v) → ℝ :=
    fun x => (P.Ncount t sigmaTilde x : ℝ) with hNdef
  have hcardR : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hcard
  have hw : ∀ x ∈ s, 0 ≤ w x := by
    intro x _; rw [hwdef]; positivity
  have hN : ∀ x ∈ s, 0 ≤ N x := by
    intro x _; rw [hNdef]; positivity
  -- the rejection bound `∑_{N>0} w ≤ UNSAT(Gᵗ)`
  have hpred : ∀ x, (0 < N x) ↔ (0 < P.Ncount t sigmaTilde x) := by
    intro x
    simp only [hNdef, Nat.cast_pos]
  have hfiltereq :
      s.filter (fun x => 0 < N x) =
        s.filter (fun x => 0 < P.Ncount t sigmaTilde x) := by
    apply Finset.filter_congr
    intro x _
    simp only [hpred x]
  have hrej : (∑ x ∈ s.filter (fun x => 0 < N x), w x) ≤ (P.power t).UNSAT := by
    have hsum :
        (∑ x ∈ s.filter (fun x => 0 < N x), w x) =
          ((s.filter (fun x => 0 < P.Ncount t sigmaTilde x)).card : ℝ) /
            (s.card : ℝ) := by
      rw [hwdef, hfiltereq]
      exact uniform_filter_sum s (fun x => 0 < P.Ncount t sigmaTilde x)
    rw [hsum, hs]
    exact P.prob_Ncount_pos_le_UNSAT_power t sigmaTilde hmin hcard
  have htR : (0 : ℝ) ≤ (t : ℝ) := by positivity
  exact amplification_to_unsat s w N hw hN c1 c2 (t : ℝ) u rho (P.power t).UNSAT
    hc1 hc2 htR hu hmin_le_rho hEN hEN2pos hEN2 hrej

/-! ## The amplification bound -/

/-- **Amplification bound from the moment bounds** (`β = c₁²/c₂`). For a minimizing powered
assignment, if `min(base.UNSAT, 1/t) ≤ ρ` and the first and second moments of `Ncount` on the
uniform walk space satisfy `E[N] ≥ c₁·√t·ρ` and `0 < E[N²] ≤ c₂·√t·ρ`, then

`β · √t · min(base.UNSAT, 1/t) ≤ UNSAT(Gᵗ)`.

The graph `base` is an arbitrary constraint graph on `V`; nothing here relates it to
`P.baseGraph`, and the moment bounds are hypotheses. -/
theorem UNSAT_power_ge_amplified_of_moments [Nonempty S]
    (P : PoweringData V S) (t : ℕ)
    (base : ConstraintGraph V S)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (hmin : (P.power t).unsatFracOn sigmaTilde = (P.power t).UNSAT)
    (hcard : 0 < (P.walkSpace t).card)
    (c1 c2 rho : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hmin_le_rho : min base.UNSAT (1 / t) ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤
      ∑ x ∈ P.walkSpace t,
        (1 / ((P.walkSpace t).card : ℝ)) *
          ((P.Ncount t sigmaTilde x : ℝ)))
    (hEN2pos : 0 < ∑ x ∈ P.walkSpace t,
        (1 / ((P.walkSpace t).card : ℝ)) *
          ((P.Ncount t sigmaTilde x : ℝ)) ^ 2)
    (hEN2 : (∑ x ∈ P.walkSpace t,
        (1 / ((P.walkSpace t).card : ℝ)) *
          ((P.Ncount t sigmaTilde x : ℝ)) ^ 2) ≤
      c2 * Real.sqrt t * rho) :
    (c1 ^ 2 / c2) * Real.sqrt t * min base.UNSAT (1 / t) ≤ (P.power t).UNSAT :=
  P.walk_amplification_to_unsat t sigmaTilde hmin hcard c1 c2 base.UNSAT rho
    hc1 hc2 (base.UNSAT_nonneg) hmin_le_rho hEN hEN2pos hEN2

end PoweringData

end
end PCP.Dinur
