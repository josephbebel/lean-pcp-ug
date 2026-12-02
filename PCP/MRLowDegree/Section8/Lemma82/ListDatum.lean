import PCP.MRLowDegree.Section8.Lemma82.Provider

/-!
# §8.3: the per-oracle Lemma 8.2 list datum for the going-up system

This file splits the per-oracle Lemma 8.2 list datum `Lemma82Provider.Lemma82OracleListDatum`
(used by `Section9.goingUpLemma82ListProvider` in `PCP.MRLowDegree.Section9.Lemma91Boundaries`)
of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, into

* a geometric structure `GoingUpEq5Geometry` recording the §7.4, §8.1, §6.2 and Corollary 5.6
  facts about the pair-intersection experiment of equation (5): the pair space `Pair`, the
  events `X`/`C`/`E`, the Lemma 8.1 counting `hX`, the Lemma 7.4 list cover `hList` and size
  `hcard`, the subspace Schwartz–Zippel bound `hSZ`, the §6.2 conditional-density transfer
  `Samp`/`density`/`hcoverPair`, and the Corollary 5.6 sampler variance `level`/`hvar`;
* a numerical reduction `lemma82OracleListDatum_of_eq5Geometry` that builds the
  `Lemma82OracleListDatum` from that structure and the §6.3 Chebyshev condition, choosing the
  concentration scale `ε := level − (η²−3ε₀)`.

## The Chebyshev condition fails for small `η`

The field

```
hBudget : (4/ε₀)·(1/(|K|·ε²)) < η² − 2ε₀ − level
```

has a strictly positive left-hand side (`ε₀, |K|, ε > 0`), so it requires `2ε₀ + level < η²`.
For `level ≥ 0` it therefore fails whenever `η² ≤ 2ε₀`.  In the going-up step
`ε₀ = √(2kd₀/|F|)` is fixed by the field size, while `η` ranges over
`0 < η ≤ 𝒮.consistency a` with no matching lower bound: `η = ε₀` already gives
`η² = ε₀² < 2ε₀` (as `ε₀ < 2`).  So the datum cannot exist for arbitrarily small `η` at a
nonnegative level; `2·ε₀ < η²` is necessary there, though not sufficient.

In the paper this case does not arise: Lemma 8.2's conclusion `η²−3ε₀ ≤ Pr[Q=A]` holds
trivially when `η² ≤ 3ε₀`, so the quantitative equation (5)/Corollary 5.6 argument is only
needed for `η² > 3ε₀`.  Since `Lemma82OracleListDatum` contains `hBudget` for every `η`, the
small-`η` case is handled at the decoder level (`isSubspaceDecoder_of_lemma82Inputs`) by
nonnegativity of probability.
-/

namespace PCP.MRLowDegree
section
namespace Lemma82Provider

open MvPolynomial DHK PCP.MRLowDegree

open scoped BigOperators
open Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F] {k : ℕ}

/--
**Geometric data of the going-up equation (5) experiment.**

For one point oracle `a` at consistency level `η`, this records the §7.4, §8.1, §6.2 and
Corollary 5.6 facts of the Lemma 8.2 pair-intersection construction: the pair sample space of
equation (5), the `X`/`C`/`E` events, the Lemma 8.1 counting `hX`, the Lemma 7.4 list
`Qlist`/`Good`/`hQdeg`/`hcard` and its cover `hList`, the subspace Schwartz–Zippel bound `hSZ`,
the §6.2 conditional-density transfer `Samp`/`density`/`hcoverPair`, and the Corollary 5.6
sampler variance and level threshold `level`/`hvar`, together with the numerical conditions
`hgap` and `hbudget`.

Unlike `Lemma82OracleListDatum`, it has no concentration scale `ε`;
`lemma82OracleListDatum_of_eq5Geometry` chooses it. -/
structure GoingUpEq5Geometry
    (d' : ℕ) (ε₀ : ℝ) (a : (Fin (k + 1) → F) → F) (η : ℝ) where
  /-- The pairwise sample space of equation (5). -/
  Pair : Type*
  [pairFintype : Fintype Pair]
  [pairNonempty : Nonempty Pair]
  /-- The Lemma 7.4 candidate index type. -/
  ιList : Type
  [ιDec : DecidableEq ιList]
  /-- The Lemma 7.4 degree-`≤ d'` candidate polynomials. -/
  Qlist : ιList → MvPolynomial (Fin (k + 1)) F
  /-- The good candidate sub-list; its members have degree `≤ d'` (`hQdeg`). -/
  Good : Finset ιList
  hQdeg : ∀ i ∈ Good, (Qlist i).totalDegree ≤ d'
  /-- The paper events `X`, `C`, `E`. -/
  pointAgree : Pair → Prop
  consistentPair : Pair → Prop
  explainedPair : Pair → Prop
  /-- Lemma 8.1 counting `Pr[X] ≥ η² − 1/|K|` (the paper's `1/|H|`, with the subfield
  hyperplane count `|H| = |K|`). -/
  hX : η ^ 2 - (1 / (Fintype.card K : ℝ)) ≤ eventProb pointAgree
  /-- Lemma 7.4 list cover `Pr[¬C ∨ E] ≥ 1 − ε₀ − 1/|K|`. -/
  hList : 1 - ε₀ - (1 / (Fintype.card K : ℝ)) ≤
    eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair)
  /-- Subspace Schwartz–Zippel `Pr[¬C ∧ X] ≤ d'/|F|`. -/
  hSZ : eventProb (fun pair : Pair => ¬ consistentPair pair ∧ pointAgree pair) ≤
    ((d' : ℝ) / (Fintype.card F : ℝ))
  /-- Lemma 7.4 list size `|Good| ≤ 4/ε₀`. -/
  hcard : (Good.card : ℝ) ≤ 4 / ε₀
  /-- The Corollary 5.6 sampler level threshold. -/
  level : ℝ
  /-- The §6.2 Lemma 6.3 sampler (in the paper, the codimension-2 subspace ensemble). -/
  Samp : Type*
  [sampFintype : Fintype Samp]
  /-- Per-candidate per-sample agreement density of `Qlist i` with `a`. -/
  density : ιList → Samp → ℝ
  /-- §6.2 conditional-density transfer: the equation (5) explained pair mass is covered by the
  threshold event plus the level (the paper's `Pr[C∧E] ≤ Pr[B] + Pr[C|E∧¬B]` step). -/
  hcoverPair :
    eventProb (fun pair : Pair => pointAgree pair ∧ explainedPair pair) ≤
      eventProb (fun smp : Samp => ∃ i ∈ Good, level ≤ density i smp) + level
  /-- Corollary 5.6 per-candidate sampler variance. -/
  hvar : ∀ i ∈ Good,
    Probability.avg (fun smp : Samp =>
      (density i smp -
        lowDegreeAgreementProb (K := F) (n := k + 1) a (Qlist i)) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ)
  /-- §6.3 level gap: the concentration scale `ε := level − (η²−3ε₀)` is positive, i.e. the
  sampler level exceeds the decoding target `η²−3ε₀`. -/
  hgap : 0 < level - (η ^ 2 - 3 * ε₀)
  /-- §6.3 Chebyshev condition at the transferred mass `η²−2ε₀−level`.  Since the left-hand side
  is positive, it forces `2ε₀ + level < η²` (see the module docstring). -/
  hbudget :
    (4 / ε₀) *
        (1 / ((Fintype.card K : ℝ) *
          (level - (η ^ 2 - 3 * ε₀)) ^ (2 : ℕ))) <
      η ^ 2 - 2 * ε₀ - level

attribute [instance] GoingUpEq5Geometry.pairFintype
  GoingUpEq5Geometry.pairNonempty GoingUpEq5Geometry.ιDec
  GoingUpEq5Geometry.sampFintype

/--
**Numerical reduction.**  The `Lemma82OracleListDatum` determined by `GoingUpEq5Geometry`.

The concentration scale is the largest allowed, `ε := level − (η²−3ε₀)`:

* `hε_pos` is the level-gap hypothesis `hgap`;
* `hε_le` holds with equality;
* `hBudget` is `hbudget`, at the transferred mass `η² − 2ε₀ − level`.

The geometric fields are copied unchanged. -/
def lemma82OracleListDatum_of_eq5Geometry
    {d' : ℕ} {ε₀ : ℝ} {a : (Fin (k + 1) → F) → F} {η : ℝ}
    (geo : GoingUpEq5Geometry (K := K) (F := F) (k := k) d' ε₀ a η) :
    Lemma82OracleListDatum (K := K) (F := F) (k := k) d' ε₀ a η where
  Pair := geo.Pair
  pairFintype := geo.pairFintype
  pairNonempty := geo.pairNonempty
  ιList := geo.ιList
  ιDec := geo.ιDec
  Qlist := geo.Qlist
  Good := geo.Good
  hQdeg := geo.hQdeg
  pointAgree := geo.pointAgree
  consistentPair := geo.consistentPair
  explainedPair := geo.explainedPair
  hX := geo.hX
  hList := geo.hList
  hSZ := geo.hSZ
  hcard := geo.hcard
  level := geo.level
  ε := geo.level - (η ^ 2 - 3 * ε₀)
  hε_pos := geo.hgap
  hε_le := le_of_eq (by ring)
  Samp := geo.Samp
  sampFintype := geo.sampFintype
  density := geo.density
  hcoverPair := geo.hcoverPair
  hvar := geo.hvar
  hBudget := geo.hbudget

end

end Lemma82Provider
end
end PCP.MRLowDegree
