import PCP.MRLowDegree.Section8.Lemma82.NeighbourExistence
import PCP.MRLowDegree.Section8.Lemma82.Eq5EventDecomposition
import PCP.MRLowDegree.Section6.Consolidation.Sampler
import PCP.MRLowDegree.Sampling.AgreementCorollary56
import PCP.MRLowDegree.Section6.Consolidation.DensityTransport
import PCP.LDT.OracleCover

/-!
# The probabilistic part of Lemma 8.2: list decoding, equation (5), and Lemma 6.3

This file proves the probabilistic part of Lemma 8.2 ("Hyperplane vs. Point") of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, separately from
the affine-geometry incidence content.  Its basic form `lemma82_engine` states:

  from a single-sample consistency event `E` with `γ ≤ eventProb E`, a finite candidate list
  `Qlist : ι → MvPolynomial (Fin k) F` of size `≤ 4/δ` with an unexplained event `Bad` of mass
  `≤ δ`, the Corollary 5.6 per-candidate sampling-variance bound, and the cover data
  `AtildeBridge` of the distributional oracle `Ã`, conclude

      ∃ i, γ² − 3·δ ≤ lowDegreeAgreementProb B (Qlist i).

## Outline

1. `lemma82_listDecode_explained` (`PCP.MRLowDegree.Section8.Lemma82.NeighbourExistence`)
   turns `γ ≤ eventProb E` and `eventProb Bad ≤ δ` into equation (5):
   `γ² − 1/|Ω| − δ ≤ eventProb (explained pairs)`.

2. `AtildeBridge` is the cover hypothesis used by Lemma 6.3: the explained mass of
   equation (5) bounds the probability that some candidate locally explains a sample.  The
   constructors `concreteAtildeBridge_of_*` fill in its sampler fields with the subfield-line
   sampler `(Fin k → K) × (Fin k → F)`, the agreement-hitting rate `agreementHittingRate`, and
   the Corollary 5.6 variance scale `|K|`.

3. The distributional-oracle selector of §8.2 and its mass lower bound from the explained-pair
   event are hypotheses (`sel`/`hsel`/`hmass` in
   `lemma82_engine_concrete_distributionalOracle`); later variants derive them from an
   explained-event predicate, a dominated pair-to-sampler map, or the §6.2 conditional-density
   cover (`lemma82_engine_concrete_eq5_coverPair`).

4. `exists_heavy_candidate_of_mr_sampler_budget`
   (`PCP.MRLowDegree.Section6.Consolidation.Sampler`) is the sharp Lemma 6.3 selection step.

The file also contains the linear analogue for Lemma 8.3, `lemma83_engine_of_consistency_cover`,
and versions with the paper's choice of `δ`.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Probability Codes.ReedMuller Codes

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]
variable {ι : Type*} [DecidableEq ι] {k : ℕ}

/--
The cover data of the distributional oracle `Ã` (abstract form).

This records the distributional-oracle construction of §8.2, which turns the explained mass
on the *pair* space of equation (5) into the cover mass on the *sample* space used by the sharp
Lemma 6.3.

The main field is `coverMass`: the equation (5) lower bound `eq5Bound` (in applications
`γ² − 1/|Ω| − δ`) is at most the probability that *some* candidate in the list locally explains
the sampled view, in the `goodIndexedEvent` form, at the sampler threshold `level`.  The other
fields are the sampler data required by the agreement sampler (Corollary 5.6) and Lemma 6.3,
all for the same candidate list `Qlist` and oracle `B`:

* `Sample`: the sampler sample space (a subfield-direction `F`-line sample);
* `density i`: the per-candidate local agreement-hitting density;
* `level`, `τ`, `ε`, `H`: the sharp Lemma 6.3 sampler parameters, with conclusion threshold `τ`;
* `densityVar`: the Corollary 5.6 per-candidate variance bound `≤ 1/H`, centred at the global
  agreement `lowDegreeAgreementProb B (Qlist i)`.

The union-bound condition `(4/δ)/(H ε²) < eq5Bound` is a hypothesis of `lemma82_engine`, not a
field, since `δ` and `ε` are chosen by the parameter selection of Section 8.  In applications
`density i = agreementHittingRate B (Qlist i)` (`concreteAtildeBridge_of_coverMass`).
-/
structure AtildeBridge
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι) (eq5Bound : ℝ) where
  /-- The sampler sample space (concretely: a subfield-direction `F`-line sample). -/
  Sample : Type*
  /-- `Sample` is finite (the uniform sampler distribution). -/
  [sampleFintype : Fintype Sample]
  /-- Per-candidate local density (concretely the agreement-hitting rate of
  `Qlist i` against `B`). -/
  density : ι → Sample → ℝ
  /-- The sampler threshold defining the cover event. -/
  level : ℝ
  /-- The Lemma 6.3 selection threshold appearing in the conclusion. -/
  τ : ℝ
  /-- The Chebyshev deviation radius. -/
  ε : ℝ
  /-- The Corollary 5.6 variance scale. -/
  H : ℝ
  εPos : 0 < ε
  HPos : 0 < H
  /-- `ε ≤ level − τ`: the sampler-deviation containment slack. -/
  εLe : ε ≤ level - τ
  /-- The distributional-oracle cover: the equation (5) explained mass is at most the
  probability that some candidate in `Good` locally explains the sampled view at threshold
  `level`. -/
  coverMass :
    eq5Bound ≤
      eventProb (fun s : Sample =>
        ListSoundness.goodIndexedEvent Good (fun i s => level ≤ density i s) s)
  /-- The Corollary-5.6 per-candidate sampling variance bound, with the
  global density `lowDegreeAgreementProb B (Qlist i)`. -/
  densityVar :
    ∀ i : ι, i ∈ Good →
      Probability.avg (fun s : Sample =>
        (density i s - lowDegreeAgreementProb B (Qlist i)) ^ (2 : ℕ)) ≤
        1 / H

attribute [instance] AtildeBridge.sampleFintype

/--
The cover data `AtildeBridge` for the subfield-line agreement sampler, given the cover-mass
inequality `hcoverMass`.

The sampler fields are:

* `Sample = (Fin k → K) × (Fin k → F)`, the subfield-direction line sampler;
* `density i = agreementHittingRate B (Qlist i)`;
* `H = |K|`, using the Corollary 5.6 variance bound `agreementHittingRate_variance_le_inv_card`.

The hypothesis `hcoverMass` is the paper's cover-mass claim for `Ã`, obtained in §8.2 from
the distributional oracle built from the explained pair event.
-/
def concreteAtildeBridge_of_coverMass
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι) {eq5Bound level τ ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (hcoverMass :
      eq5Bound ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ListSoundness.goodIndexedEvent Good
            (fun i sample =>
              level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
            sample)) :
    AtildeBridge B Qlist Good eq5Bound where
  Sample := (Fin k → K) × (Fin k → F)
  sampleFintype := inferInstance
  density := fun i sample =>
    agreementHittingRate (K := K) (F := F) B (Qlist i) sample
  level := level
  τ := τ
  ε := ε
  H := Fintype.card K
  εPos := hε_pos
  HPos := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  εLe := hε_le
  coverMass := hcoverMass
  densityVar := by
    intro i _hi
    exact agreementHittingRate_variance_le_inv_card
      (K := K) (F := F) (m := k) B (Qlist i)

/--
The cover data `AtildeBridge` for the subfield-line sampler, from a distributional-oracle
selector.

The selector `sel` is the distributional oracle of §8.2: on a sampled subspace/line it either
commits to one candidate `Q_i` or to none.  The hypothesis `hsel` says that every committed
candidate is in the good list and has local agreement-hitting density at least `level`; the
hypothesis `hmass` says that the selector commits with probability at least the equation (5)
mass.  The cover event, the sampler variance and the normalization by `|K|` are derived.
-/
def concreteAtildeBridge_of_distributionalOracle
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι) {eq5Bound level τ ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (sel : ((Fin k → K) × (Fin k → F)) → Option ι)
    (hsel :
      ∀ sample i, sel sample = some i →
        i ∈ Good ∧
          level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    (hmass :
      eq5Bound ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ∃ i : ι, sel sample = some i)) :
    AtildeBridge B Qlist Good eq5Bound :=
  concreteAtildeBridge_of_coverMass
    (K := K) (F := F) (k := k) B Qlist Good hε_pos hε_le
    (PCP.distributionalOracle_cover_ge_of_success_mass
      Good
      (fun i sample =>
        agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
      level sel hsel hmass)

/--
The cover data `AtildeBridge` for the subfield-line sampler, from an explained-event
predicate.

The input `expl i sample` means that candidate `Qlist i` is selected by the distributional
oracle on `sample`.  The selector is `PCP.distributionalOracleSelector`, and its success mass
equals the explained-event mass by `PCP.distributionalOracleSelector_success_prob_eq`.

The hypothesis `hExplDens` says that an explaining candidate has local agreement-hitting
density at least `level`: the paper's statement that the committed restriction agrees with the
oracle on the sampled flat.
-/
def concreteAtildeBridge_of_explainedMass
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι) {eq5Bound level τ ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (expl : ι → ((Fin k → K) × (Fin k → F)) → Prop)
    (hExplDens :
      ∀ sample i, i ∈ Good → expl i sample →
        level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    (hmass :
      eq5Bound ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ∃ i : ι, i ∈ Good ∧ expl i sample)) :
    AtildeBridge B Qlist Good eq5Bound :=
  concreteAtildeBridge_of_distributionalOracle
    (K := K) (F := F) (k := k) B Qlist Good hε_pos hε_le
    (PCP.distributionalOracleSelector Good expl)
    (PCP.distributionalOracleSelector_sound
      Good
      (fun i sample =>
        agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
      level expl hExplDens)
    (PCP.distributionalOracleSelector_success_mass_ge Good expl hmass)

omit [DecidableEq F] in
/--
Lemma 8.2, probabilistic part.

Let `E` be a single-sample consistency event with `0 ≤ γ ≤ eventProb E`, `0 < δ`, `Bad` an
unexplained pair event with `eventProb Bad ≤ δ`, and `Good` a candidate list with
`|Good| ≤ 4/δ`.  Given cover data `hAtilde` at the equation (5) bound `γ² − 1/|Ω| − δ`, with
conclusion threshold `τ = γ² − 3δ` and `(4/δ)/(H ε²) < γ² − 1/|Ω| − δ`, some `i ∈ Good` has
global point agreement at least `γ² − 3δ`.

The proof applies `lemma82_listDecode_explained` (equation (5)), then `hAtilde.coverMass`, then
`exists_heavy_candidate_of_mr_sampler_budget` (sharp Lemma 6.3, with the Corollary 5.6
variance `hAtilde.densityVar`).
-/
theorem lemma82_engine
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (E : Ω → Prop) (Bad : (Ω × Ω) → Prop)
    {γ δ : ℝ}
    (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ eventProb E)
    (hδ_pos : 0 < δ)
    (hBad : eventProb Bad ≤ δ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hAtilde : AtildeBridge B Qlist Good
      (γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ))
    -- the selection threshold of the sharp Lemma 6.3 is `γ² − 3δ`
    (hτ : hAtilde.τ = γ ^ 2 - 3 * δ)
    -- the union bound lies below the equation (5) cover mass
    (hBudget :
      (4 / δ) * (1 / (hAtilde.H * hAtilde.ε ^ (2 : ℕ))) <
        γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ) :
    ∃ i : ι, i ∈ Good ∧
      γ ^ 2 - 3 * δ ≤ lowDegreeAgreementProb B (Qlist i) := by
  -- Equation (5) from the list decoding.
  have heq5 := lemma82_listDecode_explained (Ω := Ω) E hγ_nonneg hγ Bad hBad
  -- The cover mass lower bound for `Ã`.
  have hMass := hAtilde.coverMass
  -- Sharp Lemma 6.3, with the Corollary 5.6 variance from `hAtilde`.
  obtain ⟨i, hi_mem, hi_heavy⟩ :=
    exists_heavy_candidate_of_mr_sampler_budget
      (Ω := hAtilde.Sample) (ι := ι)
      Good hAtilde.density
      (fun i => lowDegreeAgreementProb B (Qlist i))
      (level := hAtilde.level) (τ := hAtilde.τ) (ε := hAtilde.ε)
      (γ := γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ) (δ := δ) (H := hAtilde.H)
      hAtilde.εPos hδ_pos hAtilde.HPos hAtilde.εLe hCard hMass hBudget
      hAtilde.densityVar
  refine ⟨i, hi_mem, ?_⟩
  rw [hτ] at hi_heavy
  exact hi_heavy

/--
Lemma 8.2, probabilistic part, with the subfield-line sampler and a distributional-oracle
selector.

This is `lemma82_engine` with `AtildeBridge` built by
`concreteAtildeBridge_of_distributionalOracle` over the sampler `(Fin k → K) × (Fin k → F)`.
The hypotheses are:

* the single-sample consistency lower bound `γ ≤ Pr[E]`;
* the unexplained-pair bound `Pr[Bad] ≤ δ`;
* the list-size bound `|Good| ≤ 4/δ`;
* the selector `sel`, which commits only to good candidates whose `agreementHittingRate` is at
  least `level`, and commits with probability at least the equation (5) mass;
* the Lemma 6.3 union-bound condition with variance scale `|K|`.

The conclusion is the output of Lemma 8.2: some listed polynomial has global agreement at
least `γ² - 3δ`.
-/
theorem lemma82_engine_concrete_distributionalOracle
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (E : Ω → Prop) (Bad : (Ω × Ω) → Prop)
    {γ δ level τ ε : ℝ}
    (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ eventProb E)
    (hδ_pos : 0 < δ)
    (hBad : eventProb Bad ≤ δ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (sel : ((Fin k → K) × (Fin k → F)) → Option ι)
    (hsel :
      ∀ sample i, sel sample = some i →
        i ∈ Good ∧
          level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    (hmass :
      γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ∃ i : ι, sel sample = some i))
    (hτ : τ = γ ^ 2 - 3 * δ)
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ) :
    ∃ i : ι, i ∈ Good ∧
      γ ^ 2 - 3 * δ ≤ lowDegreeAgreementProb B (Qlist i) := by
  let hAtilde :=
    concreteAtildeBridge_of_distributionalOracle
      (K := K) (F := F) (k := k) B Qlist Good hε_pos hε_le sel hsel hmass
  exact
    lemma82_engine
      (Ω := Ω) B Qlist Good E Bad
      hγ_nonneg hγ hδ_pos hBad hCard hAtilde hτ hBudget

/--
Lemma 8.2, probabilistic part, from an explained-event predicate; the distributional-oracle
selector is `PCP.distributionalOracleSelector`.

Instead of `sel`, `hsel` and the selector-success mass of
`lemma82_engine_concrete_distributionalOracle`, the hypotheses are the predicate `expl`, its
density bound `hExplDens`, and a lower bound on the explained-event mass; the selector and its
mass identity come from `PCP.LDT.OracleCover`.
-/
theorem lemma82_engine_concrete_explainedMass
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (E : Ω → Prop) (Bad : (Ω × Ω) → Prop)
    {γ δ level τ ε : ℝ}
    (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ eventProb E)
    (hδ_pos : 0 < δ)
    (hBad : eventProb Bad ≤ δ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (expl : ι → ((Fin k → K) × (Fin k → F)) → Prop)
    (hExplDens :
      ∀ sample i, i ∈ Good → expl i sample →
        level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    (hmass :
      γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ∃ i : ι, i ∈ Good ∧ expl i sample))
    (hτ : τ = γ ^ 2 - 3 * δ)
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ) :
    ∃ i : ι, i ∈ Good ∧
      γ ^ 2 - 3 * δ ≤ lowDegreeAgreementProb B (Qlist i) := by
  let hAtilde :=
    concreteAtildeBridge_of_explainedMass
      (K := K) (F := F) (k := k) B Qlist Good hε_pos hε_le
      expl hExplDens hmass
  exact
    lemma82_engine
      (Ω := Ω) B Qlist Good E Bad
      hγ_nonneg hγ hδ_pos hBad hCard hAtilde hτ hBudget

/--
Lemma 8.2, probabilistic part, from an explained pair event and a dominated pair-to-sampler
marginal.

This is the finite probability argument of the distributional oracle of §8.2.  The explained
sampler mass is derived:

1. `lemma82_listDecode_explained` gives the equation (5) lower bound on the pair event
   `(E p.1 ∧ E p.2 ∧ p.1 ≠ p.2) ∧ ¬ Bad p`.
2. `hpairExpl` says that every such pair has a good explaining candidate on `toSample p`.
3. `hdom` transfers the pair-event mass to the sampler explained event.
4. `distributionalOracleSelector` gives the selector, and Lemma 6.3 gives a globally heavy
   candidate.

The geometric hypotheses are the fibration data of the paper: the map `toSample`, its dominated
marginal `hdom`, and the implication `hpairExpl`.
-/
theorem lemma82_engine_concrete_pairEventDomination
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (E : Ω → Prop) (Bad : (Ω × Ω) → Prop)
    {γ δ level τ ε : ℝ}
    (hγ_nonneg : 0 ≤ γ) (hγ : γ ≤ eventProb E)
    (hδ_pos : 0 < δ)
    (hBad : eventProb Bad ≤ δ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (toSample : (Ω × Ω) → ((Fin k → K) × (Fin k → F)))
    (hdom :
      ∀ A : ((Fin k → K) × (Fin k → F)) → Prop,
        eventProb (fun pair : Ω × Ω => A (toSample pair)) ≤ eventProb A)
    (expl : ι → ((Fin k → K) × (Fin k → F)) → Prop)
    (hpairExpl :
      ∀ pair : Ω × Ω,
        ((E pair.1 ∧ E pair.2 ∧ pair.1 ≠ pair.2) ∧ ¬ Bad pair) →
          ∃ i : ι, i ∈ Good ∧ expl i (toSample pair))
    (hExplDens :
      ∀ sample i, i ∈ Good → expl i sample →
        level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    (hτ : τ = γ ^ 2 - 3 * δ)
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ) :
    ∃ i : ι, i ∈ Good ∧
      γ ^ 2 - 3 * δ ≤ lowDegreeAgreementProb B (Qlist i) := by
  let PairEvent : (Ω × Ω) → Prop :=
    fun pair => (E pair.1 ∧ E pair.2 ∧ pair.1 ≠ pair.2) ∧ ¬ Bad pair
  have hpairMass :
      γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ ≤ eventProb PairEvent := by
    dsimp [PairEvent]
    exact lemma82_listDecode_explained E hγ_nonneg hγ Bad hBad
  have hmass :
      γ ^ 2 - 1 / (Fintype.card Ω : ℝ) - δ ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ∃ i : ι, i ∈ Good ∧ expl i sample) :=
    PCP.explained_mass_ge_of_pair_event_domination
      Good expl toSample PairEvent hdom
      (by
        intro pair hpair
        exact hpairExpl pair hpair)
      hpairMass
  exact
    lemma82_engine_concrete_explainedMass
      (Ω := Ω) B Qlist Good E Bad
      hγ_nonneg hγ hδ_pos hBad hCard hε_pos hε_le
      expl hExplDens hmass hτ hBudget

/--
Lemma 8.2, probabilistic part, with the separate events of equation (5).

This follows the paper's proof of Lemma 8.2 most closely, with the events kept apart rather than
merged into one `Bad` event:

* `pointAgree` is the paper's event `X`;
* `consistentPair` is the paper's event `C`;
* `explainedPair` is the paper's event `E`;
* `hInconsistentOrExplained` is the Lemma 7.4 list-decoding lower bound
  `Pr[¬C ∨ E] ≥ 1 - δ - 1/|H|`;
* `hSZ` is the Schwartz–Zippel bound on `Pr[¬C ∧ X]`;
* `hclose` is the numerical slack that turns equation (5) into `γ² - 2δ`.

The distributional-oracle data are: `toSample`, the paper's map from the random experiment of
equation (5) to the sampler seen by `Ã`; its dominated marginal `hdom`; and `hpairExpl`, saying
that every agreeing and explained pair has a good candidate explanation on that sample.  The
selector and cover mass are then built, and the sharp Lemma 6.3 produces a globally heavy
candidate.
-/
theorem lemma82_engine_concrete_eq5_pairEventDomination
    {Pair : Type*} [Fintype Pair] [Nonempty Pair]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (pointAgree consistentPair explainedPair : Pair → Prop)
    {γ δ invH szd level τ ε : ℝ}
    (hX : γ ^ 2 - invH ≤ eventProb pointAgree)
    (hInconsistentOrExplained :
      1 - δ - invH ≤
        eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair))
    (hSZ :
      eventProb (fun pair : Pair => ¬ consistentPair pair ∧ pointAgree pair) ≤ szd)
    (hclose : 2 * invH + szd ≤ δ)
    (hδ_pos : 0 < δ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (toSample : Pair → ((Fin k → K) × (Fin k → F)))
    (hdom :
      ∀ A : ((Fin k → K) × (Fin k → F)) → Prop,
        eventProb (fun pair : Pair => A (toSample pair)) ≤ eventProb A)
    (expl : ι → ((Fin k → K) × (Fin k → F)) → Prop)
    (hpairExpl :
      ∀ pair : Pair, pointAgree pair ∧ explainedPair pair →
        ∃ i : ι, i ∈ Good ∧ expl i (toSample pair))
    (hExplDens :
      ∀ sample i, i ∈ Good → expl i sample →
        level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    (hτ : τ = γ ^ 2 - 3 * δ)
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ 2 - 2 * δ) :
    ∃ i : ι, i ∈ Good ∧
      γ ^ 2 - 3 * δ ≤ lowDegreeAgreementProb B (Qlist i) := by
  have hCnotE :
      eventProb (fun pair : Pair => consistentPair pair ∧ ¬ explainedPair pair) ≤
        δ + invH :=
    PCP.MRLowDegree.eventProb_consistentAndUnexplained_le_of_inconsistentOrExplained_ge
      consistentPair explainedPair hInconsistentOrExplained
  have hpairMass :
      γ ^ 2 - 2 * δ ≤
        eventProb (fun pair : Pair => pointAgree pair ∧ explainedPair pair) :=
    PCP.MRLowDegree.eq5_pointAgreementExplained_ge_paperForm
      pointAgree consistentPair explainedPair hX hCnotE hSZ hclose
  have hsampleMass :
      γ ^ 2 - 2 * δ ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ∃ i : ι, i ∈ Good ∧ expl i sample) :=
    PCP.explained_mass_ge_of_pair_event_domination
      Good expl toSample
      (fun pair : Pair => pointAgree pair ∧ explainedPair pair)
      hdom hpairExpl hpairMass
  have hcoverMass :
      γ ^ 2 - 2 * δ ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ListSoundness.goodIndexedEvent Good
            (fun i sample =>
              level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
            sample) :=
    PCP.distributionalOracle_cover_ge_of_explained_mass
      Good
      (fun i sample =>
        agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
      level expl hExplDens hsampleMass
  obtain ⟨i, hi_mem, hi_heavy⟩ :=
    exists_heavy_candidate_of_mr_sampler_budget
      (Ω := (Fin k → K) × (Fin k → F)) (ι := ι)
      Good
      (fun i sample =>
        agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
      (fun i => lowDegreeAgreementProb B (Qlist i))
      (level := level) (τ := τ) (ε := ε)
      (γ := γ ^ 2 - 2 * δ) (δ := δ) (H := Fintype.card K)
      hε_pos hδ_pos
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))
      hε_le hCard hcoverMass hBudget
      (by
        intro i _hi
        exact agreementHittingRate_variance_le_inv_card
          (K := K) (F := F) (m := k) B (Qlist i))
  refine ⟨i, hi_mem, ?_⟩
  rw [hτ] at hi_heavy
  exact hi_heavy

omit [DecidableEq F] [Algebra K F] in
/--
Lemma 8.2, probabilistic part, from the §6.2 conditional-density cover (the Lemma 6.3 form of
the paper).

Instead of a pair-to-sampler map (`toSample`/`hdom`) with pointwise explanation and density
hypotheses (`expl`/`hpairExpl`/`hExplDens`) as in
`lemma82_engine_concrete_eq5_pairEventDomination`, this version takes one cover inequality
`hcoverPair`

  `Pr_pair[X ∧ E] ≤ Pr_smp[∃ i ∈ Good, level ≤ density i smp] + level`

(the paper's `Pr[C∧E] ≤ Pr[B] + Pr[C | E∧¬B]` step, provided by
`coverPair_transport_of_product`) together with the per-candidate Corollary 5.6 sampler variance
`hvar` over a Lemma 6.3 sampler `Samp` (in the paper, the codimension-2 subspace ensemble).  The
union-bound condition is at the transferred mass `γ² − 2δ − level`.  The proof applies
`eq5_pointAgreementExplained_ge_paperForm` (equation (5)), then `hcoverPair`, then
`exists_heavy_candidate_of_mr_sampler_budget` (sharp Lemma 6.3). -/
theorem lemma82_engine_concrete_eq5_coverPair
    {Pair : Type*} [Fintype Pair] [Nonempty Pair] {Samp : Type*} [Fintype Samp]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (pointAgree consistentPair explainedPair : Pair → Prop)
    (density : ι → Samp → ℝ)
    {γ δ invH szd level τ ε : ℝ}
    (hX : γ ^ 2 - invH ≤ eventProb pointAgree)
    (hInconsistentOrExplained :
      1 - δ - invH ≤
        eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair))
    (hSZ :
      eventProb (fun pair : Pair => ¬ consistentPair pair ∧ pointAgree pair) ≤ szd)
    (hclose : 2 * invH + szd ≤ δ)
    (hδ_pos : 0 < δ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (hcoverPair :
      eventProb (fun pair : Pair => pointAgree pair ∧ explainedPair pair) ≤
        eventProb (fun smp : Samp => ∃ i ∈ Good, level ≤ density i smp) + level)
    (hvar : ∀ i ∈ Good,
      Probability.avg (fun smp : Samp =>
        (density i smp - lowDegreeAgreementProb B (Qlist i)) ^ (2 : ℕ)) ≤
        1 / (Fintype.card K : ℝ))
    (hτ : τ = γ ^ 2 - 3 * δ)
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ 2 - 2 * δ - level) :
    ∃ i : ι, i ∈ Good ∧
      γ ^ 2 - 3 * δ ≤ lowDegreeAgreementProb B (Qlist i) := by
  have hCnotE :
      eventProb (fun pair : Pair => consistentPair pair ∧ ¬ explainedPair pair) ≤
        δ + invH :=
    PCP.MRLowDegree.eventProb_consistentAndUnexplained_le_of_inconsistentOrExplained_ge
      consistentPair explainedPair hInconsistentOrExplained
  have hpairMass :
      γ ^ 2 - 2 * δ ≤
        eventProb (fun pair : Pair => pointAgree pair ∧ explainedPair pair) :=
    PCP.MRLowDegree.eq5_pointAgreementExplained_ge_paperForm
      pointAgree consistentPair explainedPair hX hCnotE hSZ hclose
  have hMass :
      γ ^ 2 - 2 * δ - level ≤
        eventProb (fun smp : Samp =>
          ListSoundness.goodIndexedEvent Good
            (fun i smp => level ≤ density i smp) smp) := by
    show γ ^ 2 - 2 * δ - level ≤
      eventProb (fun smp : Samp => ∃ i ∈ Good, level ≤ density i smp)
    linarith [hpairMass, hcoverPair]
  obtain ⟨i, hi_mem, hi_heavy⟩ :=
    exists_heavy_candidate_of_mr_sampler_budget
      (Ω := Samp) (ι := ι) Good density
      (fun i => lowDegreeAgreementProb B (Qlist i))
      (level := level) (τ := τ) (ε := ε)
      (γ := γ ^ 2 - 2 * δ - level) (δ := δ) (H := Fintype.card K)
      hε_pos hδ_pos
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))
      hε_le hCard hMass hBudget hvar
  refine ⟨i, hi_mem, ?_⟩
  rw [hτ] at hi_heavy
  exact hi_heavy

/--
Lemma 8.3 (linear form), probabilistic part, from pair-event domination.

This is the linear counterpart of `lemma82_engine_concrete_eq5_pairEventDomination`.  Where
Lemma 8.2 obtains the consistent-and-explained pair mass `γ² − 2δ` from the pair counting
`eq5_pointAgreementExplained_ge_paperForm`, this theorem uses the consistency directly
(`hConsist : γ ≤ eventProb consistentPair`) and the Lemma 6.1 whole-subspace cover (`hCover`)
to obtain the linear mass `γ − δcov`.  The proof:

* `consistentExplained_mass_ge`: `Pr[C ∧ E] ≥ Pr[C] − δcov ≥ γ − δcov` (hypotheses (1) and (2)
  of Lemma 6.3: consistency and whole-subspace cover);
* `explained_mass_ge_of_pair_event_domination` (`toSample`/`hdom`/`hpairExpl`): transfers the
  pair mass to the line-sampler explained mass;
* `distributionalOracle_cover_ge_of_explained_mass` (`hExplDens`): turns explanation into the
  `goodIndexedEvent` cover mass;
* `lemma83_consolidation_of_coverMass`: the sharp Lemma 6.3 selection with Corollary 5.6
  variance, giving a candidate at the threshold `τ`.

The threshold `τ` is a parameter: the Lemma 8.3 threshold `γ − 2θ₀` is obtained by choosing
`level`, `ε` and `δcov` with `τ = level − ε = γ − 2θ₀`.  Because `explainedPair` is the
whole-subspace event (the commitment of `Ã` is to a whole hyperplane), there is no
reverse-Markov loss at the marginal threshold. -/
theorem lemma83_engine_of_consistency_cover
    {Pair : Type*} [Fintype Pair] [Nonempty Pair]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (consistentPair explainedPair : Pair → Prop)
    {γ δcov δ' level τ ε : ℝ}
    (hConsist : γ ≤ eventProb consistentPair)
    (hCover :
      1 - δcov ≤
        eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair))
    (hδ'_pos : 0 < δ')
    (hCard : (Good.card : ℝ) ≤ 4 / δ')
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (toSample : Pair → ((Fin k → K) × (Fin k → F)))
    (hdom :
      ∀ A : ((Fin k → K) × (Fin k → F)) → Prop,
        eventProb (fun pair : Pair => A (toSample pair)) ≤ eventProb A)
    (expl : ι → ((Fin k → K) × (Fin k → F)) → Prop)
    (hpairExpl :
      ∀ pair : Pair, consistentPair pair ∧ explainedPair pair →
        ∃ i : ι, i ∈ Good ∧ expl i (toSample pair))
    (hExplDens :
      ∀ sample i, i ∈ Good → expl i sample →
        level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    (hBudget :
      (4 / δ') * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) < γ - δcov) :
    ∃ i : ι, i ∈ Good ∧
      τ ≤ lowDegreeAgreementProb B (Qlist i) := by
  -- Pair space: consistency and whole-subspace cover give the consistent-and-explained mass.
  have hpairMass :
      γ - δcov ≤
        eventProb (fun pair : Pair =>
          consistentPair pair ∧ explainedPair pair) := by
    have h := consistentExplained_mass_ge consistentPair explainedPair hCover
    linarith [h, hConsist]
  -- Transfer of the pair mass to the line-sampler explained mass.
  have hsampleMass :
      γ - δcov ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ∃ i : ι, i ∈ Good ∧ expl i sample) :=
    explained_mass_ge_of_pair_event_domination
      Good expl toSample
      (fun pair : Pair => consistentPair pair ∧ explainedPair pair)
      hdom hpairExpl hpairMass
  -- The density bound gives the `goodIndexedEvent` cover mass.
  have hcoverMass :
      γ - δcov ≤
        eventProb (fun sample : (Fin k → K) × (Fin k → F) =>
          ListSoundness.goodIndexedEvent Good
            (fun i sample =>
              level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
            sample) :=
    distributionalOracle_cover_ge_of_explained_mass
      Good
      (fun i sample =>
        agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
      level expl hExplDens hsampleMass
  -- Sharp Lemma 6.3, linear form (variance from Corollary 5.6).
  exact lemma83_consolidation_of_coverMass
    (K := K) (F := F) (m := k) B Qlist Good
    (M := γ - δcov) (level := level) (τ := τ) (ε := ε) (δ' := δ')
    hε_pos hδ'_pos hε_le hCard hcoverMass hBudget

/--
Lemma 8.2, probabilistic part, with the paper's choice of `δ`.

Lemma 8.2 takes `δ = 16 * max (sqrt (d / |F|)) (4 * sqrt (1 / |H|))`.  This version takes
square-root witnesses `A`, `B` with `A^2 = szd`, `B^2 = invH`, `A ≤ 1`, `0 < B ≤ 1` and
`δ = 16 * max A (4 * B)`, derives `0 < δ` and the slack `2 / |H| + d / |F| ≤ δ` from
`PCP.MRLowDegree.eq5_delta_pos_and_close_of_delta_eq_sqrt_terms`, and applies
`lemma82_engine_concrete_eq5_pairEventDomination`.

The other hypotheses are the non-numerical steps of the paper's proof of Lemma 8.2: the
Lemma 8.1 point-agreement lower bound, the Lemma 7.4 bound on `Pr[¬C ∨ E]`, the Schwartz–Zippel
bound on inconsistent agreement, the distributional-oracle pair-to-sampler domination, and the
Lemma 6.3 union-bound condition.
-/
theorem lemma82_engine_concrete_eq5_pairEventDomination_paperDelta
    {Pair : Type*} [Fintype Pair] [Nonempty Pair]
    (Bfun : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (pointAgree consistentPair explainedPair : Pair → Prop)
    {γ δ invH szd A B level τ ε : ℝ}
    (hX : γ ^ 2 - invH ≤ eventProb pointAgree)
    (hInconsistentOrExplained :
      1 - δ - invH ≤
        eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair))
    (hSZ :
      eventProb (fun pair : Pair => ¬ consistentPair pair ∧ pointAgree pair) ≤ szd)
    (hA_nonneg : 0 ≤ A) (hA_le_one : A ≤ 1) (hA_sq : A ^ 2 = szd)
    (hB_pos : 0 < B) (hB_le_one : B ≤ 1) (hB_sq : B ^ 2 = invH)
    (hδ_eq : δ = 16 * max A (4 * B))
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (toSample : Pair → ((Fin k → K) × (Fin k → F)))
    (hdom :
      ∀ Aevent : ((Fin k → K) × (Fin k → F)) → Prop,
        eventProb (fun pair : Pair => Aevent (toSample pair)) ≤ eventProb Aevent)
    (expl : ι → ((Fin k → K) × (Fin k → F)) → Prop)
    (hpairExpl :
      ∀ pair : Pair, pointAgree pair ∧ explainedPair pair →
        ∃ i : ι, i ∈ Good ∧ expl i (toSample pair))
    (hExplDens :
      ∀ sample i, i ∈ Good → expl i sample →
        level ≤ agreementHittingRate (K := K) (F := F) Bfun (Qlist i) sample)
    (hτ : τ = γ ^ 2 - 3 * δ)
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ 2 - 2 * δ) :
    ∃ i : ι, i ∈ Good ∧
      γ ^ 2 - 3 * δ ≤ lowDegreeAgreementProb Bfun (Qlist i) := by
  have hnum :
      0 < δ ∧ 2 * invH + szd ≤ δ :=
    PCP.MRLowDegree.eq5_delta_pos_and_close_of_delta_eq_sqrt_terms
      hA_nonneg hA_le_one hA_sq hB_pos hB_le_one hB_sq hδ_eq
  exact
    lemma82_engine_concrete_eq5_pairEventDomination
      (K := K) (F := F) (ι := ι) (k := k)
      Bfun Qlist Good pointAgree consistentPair explainedPair
      hX hInconsistentOrExplained hSZ hnum.2 hnum.1 hCard hε_pos hε_le
      toSample hdom expl hpairExpl hExplDens hτ hBudget

/--
Lemma 8.2, probabilistic part, with the paper's choice of `δ`, where the pair-to-sampler map
has fibers of constant size.

Compared with `lemma82_engine_concrete_eq5_pairEventDomination_paperDelta`, the domination
hypothesis `hdom` is replaced by the paper's uniform-fibration fact that every sampler value has
exactly `N` preimages under `toSample`.  Domination follows from
`eventProb_preimage_eq_eventProb_of_fiber_card_const`, the uniform-pair-to-uniform-flat
marginalization also used in Lemma 8.1.
-/
theorem lemma82_engine_concrete_eq5_pairEventUniformFibration_paperDelta
    {Pair : Type*} [Fintype Pair] [Nonempty Pair] [DecidableEq K]
    (Bfun : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F)
    (Good : Finset ι)
    (pointAgree consistentPair explainedPair : Pair → Prop)
    {γ δ invH szd A B level τ ε : ℝ}
    (hX : γ ^ 2 - invH ≤ eventProb pointAgree)
    (hInconsistentOrExplained :
      1 - δ - invH ≤
        eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair))
    (hSZ :
      eventProb (fun pair : Pair => ¬ consistentPair pair ∧ pointAgree pair) ≤ szd)
    (hA_nonneg : 0 ≤ A) (hA_le_one : A ≤ 1) (hA_sq : A ^ 2 = szd)
    (hB_pos : 0 < B) (hB_le_one : B ≤ 1) (hB_sq : B ^ 2 = invH)
    (hδ_eq : δ = 16 * max A (4 * B))
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (toSample : Pair → ((Fin k → K) × (Fin k → F)))
    (N : ℕ) (hN_pos : 0 < N)
    (hfiber :
      ∀ sample : (Fin k → K) × (Fin k → F),
        Fintype.card {pair : Pair // toSample pair = sample} = N)
    (expl : ι → ((Fin k → K) × (Fin k → F)) → Prop)
    (hpairExpl :
      ∀ pair : Pair, pointAgree pair ∧ explainedPair pair →
        ∃ i : ι, i ∈ Good ∧ expl i (toSample pair))
    (hExplDens :
      ∀ sample i, i ∈ Good → expl i sample →
        level ≤ agreementHittingRate (K := K) (F := F) Bfun (Qlist i) sample)
    (hτ : τ = γ ^ 2 - 3 * δ)
    (hBudget :
      (4 / δ) * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ 2 - 2 * δ) :
    ∃ i : ι, i ∈ Good ∧
      γ ^ 2 - 3 * δ ≤ lowDegreeAgreementProb Bfun (Qlist i) := by
  classical
  let Sample := (Fin k → K) × (Fin k → F)
  have : Nonempty Sample := ⟨(fun _ => 0, fun _ => 0)⟩
  have : ∀ sample : Sample, Nonempty {pair : Pair // toSample pair = sample} := by
    intro sample
    exact Fintype.card_pos_iff.mp (by
      rw [hfiber sample]
      exact hN_pos)
  have hdom :
      ∀ Aevent : Sample → Prop,
        eventProb (fun pair : Pair => Aevent (toSample pair)) ≤ eventProb Aevent := by
    intro Aevent
    have hpush :
        eventProb (fun pair : Pair => Aevent (toSample pair)) = eventProb Aevent :=
      eventProb_preimage_eq_eventProb_of_fiber_card_const
        (Ω := Pair) (Point := Sample) toSample N hfiber Aevent
    exact le_of_eq hpush
  exact
    lemma82_engine_concrete_eq5_pairEventDomination_paperDelta
      (K := K) (F := F) (ι := ι) (k := k)
      Bfun Qlist Good pointAgree consistentPair explainedPair
      hX hInconsistentOrExplained hSZ
      hA_nonneg hA_le_one hA_sq hB_pos hB_le_one hB_sq hδ_eq
      hCard hε_pos hε_le toSample hdom expl hpairExpl hExplDens hτ hBudget

end

end
end PCP.MRLowDegree
