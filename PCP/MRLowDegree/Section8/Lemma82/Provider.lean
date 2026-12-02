import PCP.MRLowDegree.Section8.Lemma82.Decoder
import PCP.MRLowDegree.Section8.Lemma82.Eq5CoverMass
import PCP.MRLowDegree.Section7.ListDecoding.Geometry
import PCP.MRLowDegree.Section8.Lemma82.CoverRadius

/-!
# From per-oracle list data to the Lemma 8.2 decoder inputs

This file converts per-oracle list data for Lemma 8.2 (the Hyperplane vs. Point Lemma) of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, into the hypotheses
`Lemma82Decoder.Lemma82OracleInput` of the decoder theorem
`Lemma82Decoder.isSubspaceDecoder_of_lemma82Inputs`, by proving the numerical slack inequality
of equation (5).  The list data are hypotheses; they are not constructed here from the going-up
system.

## The per-oracle Lemma 8.2 input

The structure `Lemma82Decoder.Lemma82OracleInput d' ε₀ a γ` records, for a single point oracle
`a` at consistency level `γ`, the inputs of the Lemma 8.2 hyperplane-vs-point list decoder (the
equation (5) random experiment over pairs of hyperplanes meeting on a codimension-2 subspace).
Its fields are of two kinds:

* **Geometric and probabilistic** (the output of §7.4, §8.1 and §6.2): the pair sample space
  `Pair`, the events `X`/`C`/`E`, the Lemma 8.1 counting `Pr[X] ≥ γ²−1/|K|`, the Lemma 7.4
  list `Q₁,…,Q_t` with `Pr[¬C∨E] ≥ 1−δ−1/|K|`, the subspace Schwartz–Zippel bound
  `Pr[¬C∧X] ≤ d/|F|`, the §6.2 conditional-density transfer (`Samp`/`density`/`hcoverPair`),
  and the Corollary 5.6 sampler variance `hvar`.
* **Arithmetic** (inequalities in the numerical regime of §8.2): the equation (5) slack
  `2/|K|+d/|F| ≤ ε₀`, the list-size bound `t ≤ 4/ε₀`, the level gap
  `ε ≤ level − (γ²−3ε₀)`, and the Lemma 6.3 condition `(4/ε₀)·(1/(|K|·ε²)) < γ²−2ε₀−level`.

`Lemma82OracleListDatum` has all these fields except the slack.  `lemma82OracleInput_of_listData`
adds the slack, `lemma82Provider_of_listData` does so at every level for a fixed oracle, and
`lemma82Provider_goingUp` does so for the going-up parameters `d' = 2kd₀`,
`ε₀ = 16·goingUpCoverRadius K F k d0`, where the slack follows from the field-size hypotheses.
These conversions are used in the §8.3 assembly in `PCP.MRLowDegree.Section9.Lemma91Boundaries`.
-/

namespace PCP.MRLowDegree
section
namespace Lemma82Provider

open MvPolynomial DHK PCP.MRLowDegree PCP.MRLowDegree.Lemma82Decoder

open scoped BigOperators
open Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F] {k : ℕ}

/-! ### eq.(5) slack arithmetic -/

/-- Numeric core of the eq.(5) slack: under `9·d ≤ Fc` and `1 ≤ d`, the squared
slack `(2+d)² ≤ d·Fc`.  (`(2+d)² = d²+4d+4 ≤ 9d² ≤ d·Fc` for `d ≥ 1`.) -/
theorem eq5_slack_sq_le (d Fc : ℝ) (hd : 1 ≤ d) (hF : 9 * d ≤ Fc) :
    (2 + d) ^ 2 ≤ d * Fc := by
  nlinarith [hd, hF]

/-- Numeric core of the eq.(5) slack, lifted to the `·Fc` form needed after
clearing the `√` denominator: `(2+d)²·Fc ≤ d·Fc²`. -/
theorem eq5_slack_sq_mul_le (d Fc : ℝ) (hd : 1 ≤ d) (hFc0 : 0 < Fc)
    (hF : 9 * d ≤ Fc) :
    (2 + d) ^ 2 * Fc ≤ d * Fc ^ 2 := by
  nlinarith [eq5_slack_sq_le d Fc hd hF, hFc0]

/--
**eq.(5) slack `2/|F| + d/|F| ≤ √(d/|F|)`.**

The Lemma 8.2 slack `2/|H| + d/|F| ≤ δ` in the instantiation `ε₀ = √(d/|F|)`,
`1/|H| = 1/|F|` (hyperplane count equal to the field size), under the field-size regime
`9·d ≤ |F|` (implied by the standing `1048576·(k+1)·d0 ≤ |F|`).  Proved by squaring through
`Real.le_sqrt` and the numeric core `eq5_slack_sq_mul_le`. -/
theorem eq5_slack_le_sqrt (d Fc : ℕ) (hd : 1 ≤ d) (hF : 9 * d ≤ Fc) :
    2 * (1 / (Fc : ℝ)) + ((d : ℝ) / (Fc : ℝ)) ≤
      Real.sqrt ((d : ℝ) / (Fc : ℝ)) := by
  have hFc0 : (0 : ℝ) < Fc := by
    have h : 0 < Fc := by omega
    exact_mod_cast h
  have hlhs : 2 * (1 / (Fc : ℝ)) + ((d : ℝ) / (Fc : ℝ)) = (2 + (d : ℝ)) / Fc := by
    ring
  rw [hlhs]
  have hlhs_nonneg : (0 : ℝ) ≤ (2 + (d : ℝ)) / Fc := by positivity
  rw [Real.le_sqrt hlhs_nonneg]
  · rw [div_pow, div_le_div_iff₀ (by positivity) hFc0]
    have hFcr : (9 * d : ℝ) ≤ Fc := by exact_mod_cast hF
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact eq5_slack_sq_mul_le (d : ℝ) (Fc : ℝ) hd1 hFc0 hFcr
  · positivity

/--
**Equation (5) slack at the paper's scale `δ = 16·ε₀`: `2/|K| + d/|F| ≤ 16·√(d/|F|)`.**

The Lemma 8.2 slack `2/|H| + d/|F| ≤ δ` with the subfield count `|H| = |K|` (the represented
hyperplanes through a point are counted by the subfield, Propositions 4.3 and 4.4) and the
scale `δ = 16·ε₀`, `ε₀ = √(d/|F|)`, assuming `1 ≤ d ≤ |F|` and the §6.3 cover condition
`2 < |K|·(d/|F|)²` (the Corollary 5.6 sampler condition).  With `r := d/|F| ∈ (0,1]` that
condition gives `2/|K| < r²`, so `2/|K| + r < r² + r ≤ 2√r ≤ 16√r`. -/
theorem eq5_slack_le_sixteen_sqrt (d Fc : ℕ) (cK : ℝ) (hd : 1 ≤ d) (hF : d ≤ Fc)
    (hK : 2 < cK * (((d : ℝ) / (Fc : ℝ)) ^ (2 : ℕ))) :
    2 * (1 / cK) + ((d : ℝ) / (Fc : ℝ)) ≤
      16 * Real.sqrt ((d : ℝ) / (Fc : ℝ)) := by
  have hFc0 : (0 : ℝ) < Fc := by
    have h : 0 < Fc := by omega
    exact_mod_cast h
  set r : ℝ := (d : ℝ) / (Fc : ℝ) with hr
  have hr_pos : 0 < r := by
    rw [hr]
    apply div_pos _ hFc0
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr_le1 : r ≤ 1 := by
    rw [hr, div_le_one hFc0]
    exact_mod_cast hF
  have hr2_pos : (0 : ℝ) < r ^ (2 : ℕ) := by positivity
  have hcK_pos : 0 < cK := by nlinarith
  have h2cK : 2 / cK < r ^ (2 : ℕ) := by
    rw [div_lt_iff₀ hcK_pos]
    nlinarith
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (le_of_lt hr_pos)
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hs_le1 : Real.sqrt r ≤ 1 := by nlinarith
  have hr_le_sqrt : r ≤ Real.sqrt r := by nlinarith
  have hr2_le : r ^ (2 : ℕ) ≤ r := by nlinarith
  have h1 : 2 * (1 / cK) + r < r ^ (2 : ℕ) + r := by
    have h2 : 2 * (1 / cK) = 2 / cK := by ring
    rw [h2]; linarith
  nlinarith [Real.sqrt_nonneg r]

/-- Geometric and probabilistic inputs of Lemma 8.2 for one point oracle: the candidate list,
the pair-counting and covering estimates, and the sampler bounds from §7.4, §8.1 and §6.2.
These are the fields of `Lemma82Decoder.Lemma82OracleInput` except the slack `hclose`;
`lemma82OracleInput_of_listData` adds it. -/
structure Lemma82OracleListDatum
    (d' : ℕ) (ε₀ : ℝ) (a : (Fin (k + 1) → F) → F) (γ : ℝ) where
  /-- The pairwise sample space of equation (5). -/
  Pair : Type*
  [pairFintype : Fintype Pair]
  [pairNonempty : Nonempty Pair]
  /-- The Lemma 7.4 candidate index type. -/
  ιList : Type
  [ιDec : DecidableEq ιList]
  /-- The Lemma 7.4 degree-`≤ d'` candidate polynomials. -/
  Qlist : ιList → MvPolynomial (Fin (k + 1)) F
  /-- The good candidate sub-list `Good`. -/
  Good : Finset ιList
  /-- Every good candidate has degree `≤ d'`. -/
  hQdeg : ∀ i ∈ Good, (Qlist i).totalDegree ≤ d'
  /-- The paper event `X` (point agreement). -/
  pointAgree : Pair → Prop
  /-- The paper event `C` (consistent pair). -/
  consistentPair : Pair → Prop
  /-- The paper event `E` (explained pair). -/
  explainedPair : Pair → Prop
  /-- Lemma 8.1 counting: `Pr[X] ≥ γ² − 1/|K|` (the paper's `1/|H|`, with the subfield
  hyperplane count `|H| = |K|`). -/
  hX : γ ^ 2 - (1 / (Fintype.card K : ℝ)) ≤ eventProb pointAgree
  /-- Lemma 7.4 list cover: `Pr[¬C ∨ E] ≥ 1 − ε₀ − 1/|K|`. -/
  hList : 1 - ε₀ - (1 / (Fintype.card K : ℝ)) ≤
    eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair)
  /-- Subspace Schwartz–Zippel: `Pr[¬C ∧ X] ≤ d'/|F|`. -/
  hSZ : eventProb (fun pair : Pair => ¬ consistentPair pair ∧ pointAgree pair) ≤
    ((d' : ℝ) / (Fintype.card F : ℝ))
  /-- Lemma 7.4 list size: `|Good| ≤ 4/ε₀`. -/
  hcard : (Good.card : ℝ) ≤ 4 / ε₀
  /-- The level threshold of Corollary 5.6/Lemma 6.3. -/
  level : ℝ
  /-- The concentration scale of Corollary 5.6/Lemma 6.3. -/
  ε : ℝ
  /-- The concentration scale is positive. -/
  hε_pos : 0 < ε
  /-- The level lies above the quadratic decoding target `γ²−3ε₀` by at least `ε`. -/
  hε_le : ε ≤ level - (γ ^ 2 - 3 * ε₀)
  /-- The §6.2 Lemma 6.3 sampler (in the paper, the codimension-2 subspace ensemble). -/
  Samp : Type*
  [sampFintype : Fintype Samp]
  /-- Per-candidate per-sample agreement density of `Qlist i` with `a`. -/
  density : ιList → Samp → ℝ
  /-- §6.2 conditional-density transfer: the equation (5) explained pair mass is covered by the
  threshold event plus the level. -/
  hcoverPair :
    eventProb (fun pair : Pair => pointAgree pair ∧ explainedPair pair) ≤
      eventProb (fun smp : Samp => ∃ i ∈ Good, level ≤ density i smp) + level
  /-- Corollary 5.6 per-candidate sampler variance. -/
  hvar : ∀ i ∈ Good,
    Probability.avg (fun smp : Samp =>
      (density i smp -
        lowDegreeAgreementProb (K := F) (n := k + 1) a (Qlist i)) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ)
  /-- The Lemma 6.3 sampler condition at the transferred mass `γ²−2ε₀−level`. -/
  hBudget : (4 / ε₀) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
    γ ^ 2 - 2 * ε₀ - level

attribute [instance] Lemma82OracleListDatum.pairFintype
  Lemma82OracleListDatum.pairNonempty Lemma82OracleListDatum.ιDec
  Lemma82OracleListDatum.sampFintype

/--
**The Lemma 8.2 input from the list datum.**

Given the per-oracle §7.4/§8.1/§6.2 datum and the equation (5) slack `2/|K| + d'/|F| ≤ ε₀`, this
is the `Lemma82Decoder.Lemma82OracleInput` used by `exists_pointAgreement_of_lemma82Input`.  All
fields are copied from the datum except the slack `hclose`. -/
def lemma82OracleInput_of_listData
    {d' : ℕ} {ε₀ : ℝ} {a : (Fin (k + 1) → F) → F} {γ : ℝ}
    (dat : Lemma82OracleListDatum (K := K) (F := F) (k := k) d' ε₀ a γ)
    (hclose : 2 * (1 / (Fintype.card K : ℝ)) + ((d' : ℝ) / (Fintype.card F : ℝ)) ≤ ε₀) :
    Lemma82Decoder.Lemma82OracleInput (K := K) (F := F) (k := k) d' ε₀ a γ where
  Pair := dat.Pair
  pairFintype := dat.pairFintype
  pairNonempty := dat.pairNonempty
  ιList := dat.ιList
  ιDec := dat.ιDec
  Qlist := dat.Qlist
  Good := dat.Good
  hQdeg := dat.hQdeg
  pointAgree := dat.pointAgree
  consistentPair := dat.consistentPair
  explainedPair := dat.explainedPair
  hX := dat.hX
  hList := dat.hList
  hSZ := dat.hSZ
  hclose := hclose
  hCard := dat.hcard
  level := dat.level
  ε := dat.ε
  hε_pos := dat.hε_pos
  hε_le := dat.hε_le
  Samp := dat.Samp
  sampFintype := dat.sampFintype
  density := dat.density
  hcoverPair := dat.hcoverPair
  hvar := dat.hvar
  hBudget := dat.hBudget

/--
**Per-oracle Lemma 8.2 inputs.**

For a fixed point oracle `a`, given list data at every level `η` with `0 < η` and
`0 < η ^ 2 - 3 * ε₀`, and the slack `2/|K| + d'/|F| ≤ ε₀`, this gives
`Lemma82OracleInput d' ε₀ a η` at each such level. -/
def lemma82Provider_of_listData
    {d' : ℕ} {ε₀ : ℝ} {a : (Fin (k + 1) → F) → F}
    (hclose : 2 * (1 / (Fintype.card K : ℝ)) + ((d' : ℝ) / (Fintype.card F : ℝ)) ≤ ε₀)
    (listProv : ∀ {η : ℝ}, 0 < η → 0 < η ^ 2 - 3 * ε₀ →
      Lemma82OracleListDatum (K := K) (F := F) (k := k) d' ε₀ a η) :
    ∀ {η : ℝ}, 0 < η → 0 < η ^ 2 - 3 * ε₀ →
      Lemma82Decoder.Lemma82OracleInput (K := K) (F := F) (k := k) d' ε₀ a η :=
  fun hη hfeas => lemma82OracleInput_of_listData (listProv hη hfeas) hclose

/-- The going-up decoder inputs from per-oracle list data, with `d' = 2 * k * d0` and error
scale `16 * goingUpCoverRadius K F k d0`: for every oracle `a` and level
`0 < η ≤ cons a` with `0 < η² − 3·(16·goingUpCoverRadius K F k d0)`, the list data at that
level give a `Lemma82OracleInput`.  The slack
`2 / |K| + d' / |F| ≤ 16 * goingUpCoverRadius K F k d0` follows from `|K| ≥ 2⁴⁸` and
`1048576·(k+1)·d0 ≤ |F|` (`eq5_slack_le_sixteen_coverRadius`). -/
def lemma82Provider_goingUp
    {d0 : ℕ}
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    (cons : ((Fin (k + 1) → F) → F) → ℝ)
    (listProv : ∀ (a : (Fin (k + 1) → F) → F) {η : ℝ}, 0 < η → η ≤ cons a →
      0 < η ^ 2 - 3 * (16 * PCP.MRLowDegree.goingUpCoverRadius K F k d0) →
      Lemma82OracleListDatum (K := K) (F := F) (k := k) (2 * k * d0)
        (16 * PCP.MRLowDegree.goingUpCoverRadius K F k d0) a η) :
    ∀ (a : (Fin (k + 1) → F) → F) {η : ℝ}, 0 < η → η ≤ cons a →
      0 < η ^ 2 - 3 * (16 * PCP.MRLowDegree.goingUpCoverRadius K F k d0) →
      Lemma82Decoder.Lemma82OracleInput (K := K) (F := F) (k := k) (2 * k * d0)
        (16 * PCP.MRLowDegree.goingUpCoverRadius K F k d0) a η := by
  intro a η hη hcons hfeas
  refine lemma82OracleInput_of_listData (listProv a hη hcons hfeas) ?_
  exact PCP.MRLowDegree.eq5_slack_le_sixteen_coverRadius K F (k := k) (d0 := d0) hK hFq

end

end Lemma82Provider
end
end PCP.MRLowDegree
