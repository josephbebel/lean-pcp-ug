import PCP.Dinur.SelfLoop.MomentBounds
import PCP.Dinur.Amplification.MomentAssembly
import PCP.Dinur.Powering.Soundness

/-!
# Stage 2f — the honest boundary: re-founding Equation (7) on a GENUINE lazy walk space

This module is the **honest 2f scaffold**.  Tasks 2e (`LazyFirstMoment.lazy_lemma_6_2`
+ `LazyMomentBounds.lazy_lemma_6_3_closed`) deliver the lazy first and second moments

  `E_lazy[N] ≥ c₁√t·ρ`   and   `E_lazy[N²] ≤ c₂√t·ρ`,

both as GENUINE self-looped binomial mixtures (no `SelfLoopWalkSubstitution`, no
laundered hypothesis).  But Dinur's Equation (7) / Fact 2.6 (Paley–Zygmund,
`MomentAssembly.amplification_from_moments`, `combpcp.md` lines 617 + 267) needs `E[N]`,
`E[N²]`, AND `Pr[N>0]` over ONE genuine probability space, with the rejection link
`Pr[N>0] ≤ UNSAT(Gᵗ)` (`combpcp.md` line 613) on that SAME space.

## The additive 2f boundary

The assembly theorem below requires a `LazyWalkSampleSpace` carrying the
first and second lazy moments together with a same-space rejection bound.
The moment expressions in this module are binomial mixtures normalized by
`|walkSpace t|`; they can be used in the Paley–Zygmund step only after a
caller supplies a sample space whose averages are those expressions and whose
`Pr[N > 0]` is bounded by the powered-instance rejection probability. This
module records that interface and does not identify it with the loopless
`WalkMeasure` probability automatically.

The genuine minimal requirement, named precisely, is a real self-looped sample space:

* **(R1)** a finite `lazyWalkSpace` with uniform weight `lazyWalkWeight`, a hit-count
  random variable `lazy_N : ι → ℝ`, such that the mixtures of 2e ARE genuine averages:
  `∑ w·lazy_N = lazy_expectN` and `∑ w·lazy_N² = lazy_expectNcountSq`.  (This is where the
  `binomPMF` mixture weights become counting facts about self-looped walks — the genuine
  content, a counting bijection between "self-looped walks with k genuine moves" and
  "loopless k-walks × placement of stays", `combpcp.md` lines 671–675.)
* **(R2)** the lazy rejection link `Pr_lazy[lazy_N>0] ≤ UNSAT(Gᵗ)`, mirroring
  `prob_Ncount_pos_le_UNSAT_power` on the self-looped space.  The hard sub-step
  `WalkMeasure.walkRejects_of_Ncount_pos` is walk-model-agnostic (it only uses that the
  walk hits an `F`-edge with matching opinions), so it transports to `lazyWalkSpace`
  essentially verbatim.

We package R1+R2 as the structure `LazyWalkSampleSpace`, and PROVE the final assembly
`lazy_UNSAT_power_ge_amplified` from it via `amplification_from_moments` — a genuine,
sorry-free `~30`-line mirror of `UNSAT_power_ge_amplified_of_moments`.  We do NOT
instantiate `LazyWalkSampleSpace`: constructing it (the counting bijection of R1 + the
R2 transport) is the named remaining architecture for the next pass.  Carrying R1/R2 as
EXPLICIT structure hypotheses (rather than fabricated facts over the definitional
mixtures) is the honest boundary: the assembly is real, conditional on the genuine space.
-/

namespace PCP
namespace Dinur

open ConstraintGraph
open scoped BigOperators

namespace PoweringData

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- **The genuine self-looped walk sample space (the 2f requirement, packaged).**
A real finite probability space over which `N` is a genuine random variable, carrying
the two facts that the loopless `power`/`walkSpace` does NOT provide for the lazy walk:

* **R1** (`avg_N_eq` equality; `avg_Nsq_le` the `N ≤ Z` inequality): the lazy first-moment
  mixture IS the average of a genuine random variable `lazy_N` over this space, and its
  second moment `∑ w·N²` is bounded by the lazy `E[Z²]` (`combpcp.md` Eq 9–10 lines 671–675;
  `N ≤ Z` line 705).  The `N²` fact is `≤` not `=`, since `E[N²] ≠ E[Z²]` in general.
* **R2** (`rejection_link`): `Pr_lazy[lazy_N>0] ≤ UNSAT(Gᵗ)` (`combpcp.md` line 613),
  mirroring `prob_Ncount_pos_le_UNSAT_power` on the self-looped space.

The fields are stated so that `lazy_UNSAT_power_ge_amplified` consumes them directly
through `amplification_from_moments`.  This structure is the precise, named remaining
architecture for 2f — it is NOT instantiated here (that is the next-pass counting
bijection); it is carried as an explicit hypothesis, never axiomatized, never a laundered
fact over the definitional mixtures. -/
structure LazyWalkSampleSpace [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) where
  /-- The index type of the genuine self-looped `t`-step walks. -/
  ι : Type*
  /-- Decidability of the index type (for the `Pr[N>0]` filter). -/
  decEq : DecidableEq ι
  /-- The finite self-looped walk sample space. -/
  space : Finset ι
  /-- The uniform weight `1/|space|` of a single self-looped walk. -/
  weight : ι → ℝ
  /-- The hit-count random variable `N` on the self-looped space. -/
  lazy_N : ι → ℝ
  /-- The weights are nonnegative (uniform `1/|space|`). -/
  weight_nonneg : ∀ i ∈ space, 0 ≤ weight i
  /-- `N` is nonnegative (a count). -/
  N_nonneg : ∀ i ∈ space, 0 ≤ lazy_N i
  /-- **R1 (first moment).**  `lazy_expectN = ∑ w·N` over the genuine space. -/
  avg_N_eq : (∑ i ∈ space, weight i * lazy_N i) = P.lazy_expectN t sigmaTilde
  /-- **R1 (second moment, `N ≤ Z` form).**  `∑ w·N² ≤ lazy_expectNcountSq` over the genuine
  space.  `lazy_expectNcountSq` is the lazy `E[Z²]` (`lazy_expectZcountSq_diag`); the genuine
  second moment `∑ w·N²` is `E[N²]`, and `E[N²] ≤ E[Z²]` by `N ≤ Z` (Dinur Lemma 6.3 controls
  `E[Z²]`, `combpcp.md` line 705).  An EQUALITY here would be FALSE (`E[N²] ≠ E[Z²]` in
  general — a walk can hit an `F`-edge yet fail the opinion match); the `≤` is the genuine,
  satisfiable contract (`∑ w·N² ≤ ∑ w·Z²` on the self-looped space). -/
  avg_Nsq_le : (∑ i ∈ space, weight i * lazy_N i ^ 2) ≤ P.lazy_expectNcountSq t sigmaTilde
  /-- The second moment is positive (the walk hits some `F`-edge with positive prob.). -/
  Nsq_pos : 0 < ∑ i ∈ space, weight i * lazy_N i ^ 2
  /-- **R2 (rejection link).**  `Pr_lazy[N>0] ≤ UNSAT(Gᵗ)` on the self-looped space. -/
  rejection_link :
    (∑ i ∈ space.filter (fun i => 0 < lazy_N i), weight i) ≤ (P.power t).UNSAT

/-- **Equation (7) on the genuine lazy walk space (the honest 2f assembly).**  GIVEN a
genuine self-looped sample space `L : LazyWalkSampleSpace` (R1+R2), the lazy first moment
`E_lazy[N] ≥ c₁√t·ρ` (`LazyFirstMoment.lazy_lemma_6_2`), and the lazy second moment
`E_lazy[N²] ≤ c₂√t·ρ` (`LazyMomentBounds.lazy_lemma_6_3_closed`), Dinur's Equation (7)
(`combpcp.md` line 617) follows by Paley–Zygmund (`amplification_from_moments`) on the
GENUINE space, chained with the lazy rejection link:

  `(c₁²/c₂)·√t·min(base.UNSAT, 1/t) ≤ UNSAT(Gᵗ)`.

This is a sorry-free, axiom-clean mirror of `PoweringSoundness.UNSAT_power_ge_amplified_of_moments`,
but with EVERY quantity (E[N], E[N²], Pr[N>0], rejection link) on the SAME genuine
self-looped space `L` — no laundered loopless = lazy substitution.  The ONLY thing not
discharged this pass is the existence/construction of `L` itself (the R1 counting bijection
+ the R2 transport), which is carried as the explicit hypothesis. -/
theorem lazy_UNSAT_power_ge_amplified [Nonempty S] [Nonempty V]
    (P : PoweringData V S) (t : ℕ)
    (base : ConstraintGraph V S)
    (sigmaTilde : Assignment V (P.BallAlphabet t))
    (L : LazyWalkSampleSpace P t sigmaTilde)
    (c1 c2 rho : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hmin_le_rho : min base.UNSAT (1 / t) ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤ P.lazy_expectN t sigmaTilde)
    (hEN2 : P.lazy_expectNcountSq t sigmaTilde ≤ c2 * Real.sqrt t * rho) :
    (c1 ^ 2 / c2) * Real.sqrt t * min base.UNSAT (1 / t) ≤ (P.power t).UNSAT := by
  classical
  -- transport the lazy moment bounds onto the genuine space's `∑ w·N`, `∑ w·N²`.
  have hEN' : c1 * Real.sqrt t * rho ≤ ∑ i ∈ L.space, L.weight i * L.lazy_N i := by
    rw [L.avg_N_eq]; exact hEN
  have hEN2pos' : 0 < ∑ i ∈ L.space, L.weight i * L.lazy_N i ^ 2 := L.Nsq_pos
  have hEN2' : (∑ i ∈ L.space, L.weight i * L.lazy_N i ^ 2) ≤ c2 * Real.sqrt t * rho :=
    le_trans L.avg_Nsq_le hEN2
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  -- Paley–Zygmund on the GENUINE space: (c₁²/c₂)√t·min ≤ Pr_lazy[N>0].
  have henv :
      (c1 ^ 2 / c2) * Real.sqrt t * min base.UNSAT (1 / t) ≤
        (∑ i ∈ L.space.filter (fun i => 0 < L.lazy_N i), L.weight i) :=
    amplification_envelope L.space L.weight L.lazy_N L.weight_nonneg L.N_nonneg
      c1 c2 (t : ℝ) base.UNSAT rho hc1 hc2 ht base.UNSAT_nonneg hmin_le_rho
      hEN' hEN2pos' hEN2'
  -- chain with the lazy rejection link `Pr_lazy[N>0] ≤ UNSAT(Gᵗ)` (R2, same space).
  exact le_trans henv L.rejection_link

end PoweringData

end Dinur
end PCP
