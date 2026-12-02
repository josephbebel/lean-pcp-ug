import PCP.MRLowDegree.Section8.Lemma82.Engine
import PCP.LDT.SubspaceListDecoding

/-!
# §8.2 hyperplane-vs-point list decoder for arbitrary oracles (Lemma 8.2 of Moshkovitz–Raz)

This file proves the abstract form of Lemma 8.2 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*: the hyperplane-vs-point subspace low-degree-test system
admits an `IsSubspaceDecoder` (`PCP.LDT.SubspaceListDecoding`) at the going-up degree
`d' = 2kd₀` with the *quadratic* decoding function `f g = g² − 3ε₀` (`ε₀ = √(2kd₀/|F|)`),
for every point oracle `a`, provided the per-oracle inputs of the paper's proof are available.

## The structure of the paper's proof

Lemma 8.2 takes an arbitrary point oracle `a` (the modified oracle of the §6.1
oracle-modification step) and produces a *single* polynomial `Q` of degree `≤ 2kd₀` whose
point agreement with `a` is at least `γ² − 3ε₀`, whenever `a`'s subspace consistency is at
least `γ`.  The construction is:

1. Lemma 8.1 counting: the pairwise point agreement event `X` has mass `≥ γ² − 1/|K|` (the
   paper's `|H| = |K|`; Cauchy–Schwarz, `lemma81_counting_eventProb`).
2. Lemma 7.4 list: a degree-`≤ 2kd₀` candidate list `Qlist`/`Good` of size `≤ 4/ε₀`, with the
   list-decoding cover `Pr[¬C ∨ E] ≥ 1 − ε₀ − 1/|K|`, built for the modified oracle `a` from
   the §7.4 large-clique geometry.
3. Equation (5) cover mass: combining (1) and (2) with subspace Schwartz–Zippel gives
   `Pr[X ∧ E] ≥ γ² − 2ε₀` (`eq5_pointAgreementExplained_ge_paperForm`); the
   distributional-oracle cover transfers this explained mass to the line-sampling
   distribution.
4. Corollary 5.6 and Lemma 6.3: the per-candidate variance bound
   (`agreementHittingRate_variance_le_inv_card`) reduces the heavy list to a single `Q` with
   point agreement `≥ γ² − 3ε₀`.

Steps (1), (3) (the equation (5) algebra) and (4) (the Lemma 6.3 consolidation, including the
sharp variance) are `PCP.MRLowDegree.lemma82_engine_concrete_eq5_coverPair`
(`PCP.MRLowDegree.Section8.Lemma82.Engine`).  This file collects the per-oracle hypotheses of
that theorem (the Lemma 7.4 list (2), the equation (5) distributional-oracle transfer (3), the
subspace Schwartz–Zippel bound, and the field-size inequalities) into the structure
`Lemma82OracleInput`, proves the single-`Q` extraction `exists_pointAgreement_of_lemma82Input`,
and derives `IsSubspaceDecoder` for all oracles in `isSubspaceDecoder_of_lemma82Inputs`.

## Hypotheses of the main theorem

`isSubspaceDecoder_of_lemma82Inputs` takes as hypothesis a function `prov` that gives a
`Lemma82OracleInput` for every point oracle and consistency level.  Constructing it for the
going-up system requires the per-oracle Lemma 7.4 list for the modified oracle, which depends
on the §7.4 large-clique geometry and the §6.2 cover mass of equation (5).  It is not
constructed in this file; `PCP.MRLowDegree.Section8.Lemma82.Provider` converts list data into
such inputs, and the Lemma 9.1 argument in `PCP.MRLowDegree.Section9.Lemma91Boundaries` uses
the decoder.
-/

namespace PCP.MRLowDegree
section
namespace Lemma82Decoder

open MvPolynomial DHK PCP.MRLowDegree

open scoped BigOperators
open Codes.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F] {k : ℕ}

/--
The per-oracle hypotheses of Lemma 8.2.

For one point oracle `a` at consistency level `γ`, this records the inputs of the paper's
Lemma 8.2 hyperplane-vs-point list decoder, in the form taken by
`PCP.MRLowDegree.lemma82_engine_concrete_eq5_coverPair`:

* `Pair`: the equation (5) pairwise sample space (the paper's random experiment over pairs of
  points on a hyperplane), with its events `pointAgree`/`X`, `consistentPair`/`C`,
  `explainedPair`/`E`;
* `Qlist`/`Good`: the Lemma 7.4 list for the modified oracle `a`: candidates of degree `≤ d'`,
  at most `4/ε₀` of them (`hQdeg`, `hCard`);
* `hX`: Lemma 8.1 counting `Pr[X] ≥ γ² − 1/|K|` (paper `1/|H|`, `|H| = |K|`);
* `hList`: the Lemma 7.4 list-decoding cover `Pr[¬C ∨ E] ≥ 1 − ε₀ − 1/|K|`;
* `hSZ`, `hclose`: subspace Schwartz–Zippel `Pr[¬C ∧ X] ≤ d'/|F|` and the equation (5) slack
  `2/|K| + d'/|F| ≤ ε₀`;
* `Samp`/`density`/`hcoverPair`: the §6.2 conditional-density transfer: the Lemma 6.3
  sampler (in the paper, the codimension-2 subspace ensemble) and the cover of the equation (5)
  explained pair mass by the per-candidate threshold event, up to the level loss;
* `hvar`: the Corollary 5.6 per-candidate sampler variance;
* `level`/`ε`/`hBudget`: the Lemma 6.3 sampler condition at the transferred mass.

For the going-up system, the fields `Qlist`/`Good` with `hList` and `hcoverPair` carry the
mathematical content of §7.4 and §6.2. -/
structure Lemma82OracleInput
    (d' : ℕ) (ε₀ : ℝ) (a : (Fin (k + 1) → F) → F) (γ : ℝ) where
  /-- The equation (5) pairwise sample space (the random experiment of §8.1). -/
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
  /-- Lemma 8.1 counting: `Pr[X] ≥ γ² − 1/|K|` (the paper's `1/|H|` with the
  subfield hyperplane count `|H| = |K|`). -/
  hX : γ ^ 2 - (1 / (Fintype.card K : ℝ)) ≤ eventProb pointAgree
  /-- Lemma 7.4 list cover: `Pr[¬C ∨ E] ≥ 1 − ε₀ − 1/|K|`. -/
  hList : 1 - ε₀ - (1 / (Fintype.card K : ℝ)) ≤
    eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair)
  /-- Subspace Schwartz–Zippel: `Pr[¬C ∧ X] ≤ d'/|F|`. -/
  hSZ : eventProb (fun pair : Pair => ¬ consistentPair pair ∧ pointAgree pair) ≤
    ((d' : ℝ) / (Fintype.card F : ℝ))
  /-- Equation (5) slack: `2/|K| + d'/|F| ≤ ε₀`. -/
  hclose : 2 * (1 / (Fintype.card K : ℝ)) + ((d' : ℝ) / (Fintype.card F : ℝ)) ≤ ε₀
  /-- Lemma 7.4 list size: `|Good| ≤ 4/ε₀`. -/
  hCard : (Good.card : ℝ) ≤ 4 / ε₀
  /-- The level threshold of Corollary 5.6/Lemma 6.3. -/
  level : ℝ
  /-- The concentration scale of Corollary 5.6/Lemma 6.3. -/
  ε : ℝ
  /-- The concentration scale is positive. -/
  hε_pos : 0 < ε
  /-- The level lies above the linear target `γ²−3ε₀` by at least `ε`. -/
  hε_le : ε ≤ level - (γ ^ 2 - 3 * ε₀)
  /-- The Lemma 6.3 sampler of §6.2 (in the paper, the codimension-2 subspace ensemble). -/
  Samp : Type*
  [sampFintype : Fintype Samp]
  /-- Per-candidate per-sample agreement density of `Qlist i` with `a`. -/
  density : ιList → Samp → ℝ
  /-- §6.2 conditional-density transfer: the equation (5) explained pair mass is covered by
  the threshold event plus the level (the paper's `Pr[C∧E] ≤ Pr[B] + Pr[C|E∧¬B]` step). -/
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

attribute [instance] Lemma82OracleInput.pairFintype Lemma82OracleInput.pairNonempty
  Lemma82OracleInput.ιDec Lemma82OracleInput.sampFintype

omit [DecidableEq F] [Algebra K F] in
/--
Single-`Q` extraction from the per-oracle Lemma 8.2 hypotheses: given `0 < ε₀` and a
`Lemma82OracleInput d' ε₀ a γ`, there is a polynomial `Q` of degree `≤ d'` whose point
agreement with the oracle `a` is at least `γ² − 3ε₀`.

The proof applies `PCP.MRLowDegree.lemma82_engine_concrete_eq5_coverPair` (equation (5),
then the conditional-density transfer, Corollary 5.6 and Lemma 6.3) to the fields of the
structure. -/
theorem exists_pointAgreement_of_lemma82Input
    {d' : ℕ} {ε₀ : ℝ} {a : (Fin (k + 1) → F) → F} {γ : ℝ}
    (hε₀_pos : 0 < ε₀)
    (inp : Lemma82OracleInput (K := K) (F := F) (k := k) d' ε₀ a γ) :
    ∃ Q : MvPolynomial (Fin (k + 1)) F,
      Q.totalDegree ≤ d' ∧ γ ^ 2 - 3 * ε₀ ≤ pointAgreementOracle a Q := by
  obtain ⟨i, hi_mem, hi_heavy⟩ :=
    lemma82_engine_concrete_eq5_coverPair
      (K := K) (F := F) (k := k + 1) (ι := inp.ιList)
      a inp.Qlist inp.Good
      inp.pointAgree inp.consistentPair inp.explainedPair
      inp.density
      (γ := γ) (δ := ε₀) (invH := 1 / (Fintype.card K : ℝ))
      (szd := (d' : ℝ) / (Fintype.card F : ℝ))
      (level := inp.level) (τ := γ ^ 2 - 3 * ε₀) (ε := inp.ε)
      inp.hX inp.hList inp.hSZ inp.hclose hε₀_pos inp.hCard
      inp.hε_pos inp.hε_le inp.hcoverPair inp.hvar rfl inp.hBudget
  refine ⟨inp.Qlist i, inp.hQdeg i hi_mem, ?_⟩
  have hdef : lowDegreeAgreementProb (K := F) (n := k + 1) a (inp.Qlist i) =
      pointAgreementOracle a (inp.Qlist i) := rfl
  rw [hdef] at hi_heavy
  exact hi_heavy

omit [DecidableEq F] [Algebra K F] in
/--
Lemma 8.2 of Moshkovitz–Raz, abstract form.

If `prov` gives a `Lemma82OracleInput d' ε₀ a γ` for every point oracle `a` and every
`0 < γ ≤ 𝒮.consistency a` with `0 < γ² − 3ε₀`, then the subspace low-degree-test system `𝒮`
admits an `IsSubspaceDecoder` at degree `d'` with decoding function `f g = g² − 3ε₀`.

For `γ² − 3ε₀ > 0` the decoder polynomial comes from `exists_pointAgreement_of_lemma82Input`;
otherwise the zero polynomial works, since a probability is nonnegative. -/
theorem isSubspaceDecoder_of_lemma82Inputs
    (𝒮 : SubspaceLDTSystem F (k + 1)) {d' : ℕ} {ε₀ : ℝ}
    (hε₀_pos : 0 < ε₀)
    (prov : ∀ (a : (Fin (k + 1) → F) → F) {γ : ℝ}, 0 < γ → γ ≤ 𝒮.consistency a →
      0 < γ ^ 2 - 3 * ε₀ →
      Lemma82OracleInput (K := K) (F := F) (k := k) d' ε₀ a γ) :
    IsSubspaceDecoder 𝒮 d' (fun g => g ^ 2 - 3 * ε₀) := by
  intro a γ hγ_pos hγ_cons
  -- For `γ² − 3ε₀ ≤ 0` the conclusion holds for any polynomial, so the inputs `prov` are used
  -- only when `γ² − 3ε₀ > 0`; below that, the zero polynomial is the decoder.
  by_cases hfeas : 0 < γ ^ 2 - 3 * ε₀
  · exact exists_pointAgreement_of_lemma82Input (K := K) (F := F) (k := k)
      hε₀_pos (prov a hγ_pos hγ_cons hfeas)
  · refine ⟨0, by simp, ?_⟩
    have h1 : γ ^ 2 - 3 * ε₀ ≤ 0 := not_lt.mp hfeas
    have h2 : (0 : ℝ) ≤ pointAgreementOracle a (0 : MvPolynomial (Fin (k + 1)) F) :=
      eventProb_nonneg _
    exact le_trans h1 h2

end

end Lemma82Decoder
end
end PCP.MRLowDegree
