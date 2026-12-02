import Codes.ListDecoding.Soundness
import PCP.Composition.PaperSoundness

/-!
# Distributional-oracle cover step (Moshkovitz–Raz §6.2 / §8.2)

This file proves the combinatorial core of the Moshkovitz–Raz (MR) distributional
oracle (`Ã`): the step that converts a **single-candidate-per-sample commitment**
into the per-candidate cover mass `eventProb (goodIndexedEvent …)` required by
`exists_heavy_candidate_of_mr_sampler_budget` (Lemma 6.3).

The point of the distributional oracle is to avoid the
**union-vs-per-candidate gap**: a high *union* agreement mass does not give a
single candidate with high density on a given sample (the union can be spread
thinly across the list).  By committing *one* candidate `Ã(s)` per sample `s`
(with that candidate certified to have high density on `s`), the per-candidate
cover `∃ i ∈ Good, level ≤ dens i s` holds on every sample where the oracle
commits, so the cover mass is at least the oracle's success mass.

`distributionalOracle_cover_ge` is the sample-space-agnostic statement of this step (a
one-line `eventProb_mono`).  It reduces the cover-mass hypothesis `hMass` of the §8.3 consolidation
to: a selection `sel` that (i) commits only high-density `Good` candidates and (ii) succeeds on a
`γ`-mass of samples.  *Constructing* such a selection for the concrete `(B,A)` oracle, i.e. showing
that an explained-and-(whole-subspace-)consistent sample carries a committed candidate of full
density, is the §6.2 / §8.2 geometry and is not done here.

## References

* [MR] D. Moshkovitz and R. Raz, *Sub-Constant Error Low Degree Test of Almost Linear Size*.
-/

namespace PCP
open Probability Codes

open scoped BigOperators

/--
The distributional-oracle selector from MR §8.2.

For a sample `ω`, if some good candidate explains it, commit to one such
candidate; otherwise commit to `none` (the paper's null polynomial).
The particular explaining candidate is chosen by `Classical.choose`; the paper
only uses the facts that the committed candidate is good, explains the sample,
and that the selector commits exactly on the explained event.
-/
noncomputable def distributionalOracleSelector {Ω ι : Type*}
    (Good : Finset ι) (expl : ι → Ω → Prop) (ω : Ω) : Option ι := by
  classical
  exact
    if h : ∃ i : ι, i ∈ Good ∧ expl i ω then
      some (Classical.choose h)
    else
      none

/-- If the distributional-oracle selector commits to `i`, then `i` is good and
explains the sample. -/
theorem distributionalOracleSelector_some_spec {Ω ι : Type*}
    (Good : Finset ι) (expl : ι → Ω → Prop) {ω : Ω} {i : ι}
    (hsel : distributionalOracleSelector Good expl ω = some i) :
    i ∈ Good ∧ expl i ω := by
  classical
  unfold distributionalOracleSelector at hsel
  by_cases h : ∃ j : ι, j ∈ Good ∧ expl j ω
  · rw [dite_eq_left h] at hsel
    injection hsel with hi
    simpa [hi] using Classical.choose_spec h
  · rw [dite_eq_right h] at hsel
    cases hsel

/-- The selector commits on exactly the samples that have a good explaining
candidate.  This is the formal version of MR §8.2:
non-null output iff the sampled flat/pair is explained by one of the listed
polynomials. -/
theorem distributionalOracleSelector_success_iff {Ω ι : Type*}
    (Good : Finset ι) (expl : ι → Ω → Prop) (ω : Ω) :
    (∃ i : ι, distributionalOracleSelector Good expl ω = some i) ↔
      ∃ i : ι, i ∈ Good ∧ expl i ω := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, distributionalOracleSelector_some_spec Good expl hi⟩
  · intro hgood
    refine ⟨Classical.choose hgood, ?_⟩
    unfold distributionalOracleSelector
    rw [dite_eq_left hgood]

/-- Equal finite events have equal uniform probabilities. -/
theorem eventProb_eq_of_iff {Ω : Type*} [Fintype Ω] {E F : Ω → Prop}
    (h : ∀ ω : Ω, E ω ↔ F ω) :
    eventProb E = eventProb F := by
  apply le_antisymm
  · apply eventProb_mono
    intro ω hω
    exact (h ω).1 hω
  · apply eventProb_mono
    intro ω hω
    exact (h ω).2 hω

/-- The selector's success mass is exactly the mass of the explained event. -/
theorem distributionalOracleSelector_success_prob_eq {Ω ι : Type*} [Fintype Ω]
    (Good : Finset ι) (expl : ι → Ω → Prop) :
    eventProb (fun ω : Ω =>
        ∃ i : ι, distributionalOracleSelector Good expl ω = some i) =
      eventProb (fun ω : Ω => ∃ i : ι, i ∈ Good ∧ expl i ω) :=
  eventProb_eq_of_iff (distributionalOracleSelector_success_iff Good expl)

/-- A lower bound on explained mass is the same lower bound on selector-success
mass for the canonical distributional-oracle selector. -/
theorem distributionalOracleSelector_success_mass_ge {Ω ι : Type*} [Fintype Ω]
    (Good : Finset ι) (expl : ι → Ω → Prop) {γ : ℝ}
    (hmass : γ ≤ eventProb (fun ω : Ω => ∃ i : ι, i ∈ Good ∧ expl i ω)) :
    γ ≤ eventProb (fun ω : Ω =>
      ∃ i : ι, distributionalOracleSelector Good expl ω = some i) := by
  rw [distributionalOracleSelector_success_prob_eq]
  exact hmass

/-- Soundness of the canonical distributional-oracle selector against a density
certificate: every committed candidate is good and has density at least
`level`. -/
theorem distributionalOracleSelector_sound {Ω ι : Type*}
    (Good : Finset ι) (dens : ι → Ω → ℝ) (level : ℝ)
    (expl : ι → Ω → Prop)
    (hExplDens : ∀ ω i, i ∈ Good → expl i ω → level ≤ dens i ω) :
    ∀ ω i, distributionalOracleSelector Good expl ω = some i →
      i ∈ Good ∧ level ≤ dens i ω := by
  intro ω i hsel
  have hspec := distributionalOracleSelector_some_spec Good expl hsel
  exact ⟨hspec.1, hExplDens ω i hspec.1 hspec.2⟩

/--
Canonical distributional-oracle cover/mass construction.

This combines the selector of MR §8.2 with the mass
identity that follows it there: if the explained event has mass at least `γ` and
every explanation certifies density at least `level`, then the per-candidate
cover event used in Lemma 6.3 also has mass at least `γ`.
-/
theorem distributionalOracle_cover_ge_of_explained_mass {Ω ι : Type*} [Fintype Ω]
    (Good : Finset ι) (dens : ι → Ω → ℝ) (level : ℝ)
    (expl : ι → Ω → Prop) {γ : ℝ}
    (hExplDens : ∀ ω i, i ∈ Good → expl i ω → level ≤ dens i ω)
    (hmass : γ ≤ eventProb (fun ω : Ω => ∃ i : ι, i ∈ Good ∧ expl i ω)) :
    γ ≤ eventProb (fun ω : Ω =>
      ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ dens i ω) ω) := by
  calc
    γ ≤ eventProb (fun ω : Ω => ∃ i : ι, i ∈ Good ∧ expl i ω) := hmass
    _ ≤ eventProb (fun ω : Ω =>
          ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ dens i ω) ω) := by
        apply eventProb_mono
        rintro ω ⟨i, hiGood, hexpl⟩
        exact ⟨i, hiGood, hExplDens ω i hiGood hexpl⟩

/--
Transfer explained mass from the pair space to the sampler space.

This is the finite probability content behind MR §8.2:
eq.(5) is proved on the random pair used to define `Ã`; the selector/cover
lemma needs a mass lower bound on the sampler that sees only the sampled
subspace/point.  If the pair event always produces an explaining candidate
after applying `toSample`, and the `toSample` marginal is dominated by the
uniform sampler distribution, then the pair-event lower bound transfers to the
sampler explained event.

In concrete uses, the paper's geometry enters exactly through `hdom` (the appropriate
uniform/dominated marginal for the pair-to-flat/point sampler) and `hpair`.
-/
theorem explained_mass_ge_of_pair_event_domination {Pair Sample ι : Type*}
    [Fintype Pair] [Fintype Sample]
    (Good : Finset ι) (expl : ι → Sample → Prop)
    (toSample : Pair → Sample) (PairEvent : Pair → Prop)
    (hdom :
      ∀ A : Sample → Prop,
        eventProb (fun pair : Pair => A (toSample pair)) ≤ eventProb A)
    (hpair :
      ∀ pair : Pair, PairEvent pair →
        ∃ i : ι, i ∈ Good ∧ expl i (toSample pair))
    {γ : ℝ}
    (hmass : γ ≤ eventProb PairEvent) :
    γ ≤ eventProb (fun sample : Sample =>
      ∃ i : ι, i ∈ Good ∧ expl i sample) := by
  calc
    γ ≤ eventProb PairEvent := hmass
    _ ≤ eventProb (fun pair : Pair =>
          ∃ i : ι, i ∈ Good ∧ expl i (toSample pair)) := by
        apply eventProb_mono
        intro pair hpairEvent
        exact hpair pair hpairEvent
    _ ≤ eventProb (fun sample : Sample =>
          ∃ i : ι, i ∈ Good ∧ expl i sample) :=
        hdom (fun sample : Sample => ∃ i : ι, i ∈ Good ∧ expl i sample)

/--
Pair-event form of the canonical distributional-oracle cover construction.

This combines `explained_mass_ge_of_pair_event_domination` with the density
certificate and is the finite skeleton of the paper's passage from
eq. (5) through the distributional oracle to Lemma 6.3.  A concrete Section 8
instantiation proves `hdom` from the relevant affine-flat fibration and
`hpair` from the non-null case of the `Ã` construction.
-/
theorem distributionalOracle_cover_ge_of_pair_event_domination
    {Pair Sample ι : Type*} [Fintype Pair] [Fintype Sample]
    (Good : Finset ι) (dens : ι → Sample → ℝ) (level : ℝ)
    (expl : ι → Sample → Prop)
    (toSample : Pair → Sample) (PairEvent : Pair → Prop)
    (hdom :
      ∀ A : Sample → Prop,
        eventProb (fun pair : Pair => A (toSample pair)) ≤ eventProb A)
    (hpair :
      ∀ pair : Pair, PairEvent pair →
        ∃ i : ι, i ∈ Good ∧ expl i (toSample pair))
    (hExplDens : ∀ sample i, i ∈ Good → expl i sample → level ≤ dens i sample)
    {γ : ℝ}
    (hmass : γ ≤ eventProb PairEvent) :
    γ ≤ eventProb (fun sample : Sample =>
      ListSoundness.goodIndexedEvent Good (fun i sample => level ≤ dens i sample) sample) := by
  exact
    distributionalOracle_cover_ge_of_explained_mass Good dens level expl hExplDens
      (explained_mass_ge_of_pair_event_domination
        Good expl toSample PairEvent hdom hpair hmass)

/-- **Distributional-oracle cover step.**  A selection `sel : Ω → Option ι` (the
distributional oracle, committing at most one candidate per sample) which,
whenever it commits a candidate `i`, certifies `i ∈ Good` and a high per-candidate
density `level ≤ dens i ω`, yields a per-candidate cover at least its success
mass `eventProb (∃ i, sel ω = some i)`.

This is the §6.2 mechanism that avoids the union-vs-per-candidate gap. -/
theorem distributionalOracle_cover_ge {Ω ι : Type*} [Fintype Ω]
    (Good : Finset ι) (dens : ι → Ω → ℝ) (level : ℝ) (sel : Ω → Option ι)
    (hsel : ∀ ω i, sel ω = some i → i ∈ Good ∧ level ≤ dens i ω) :
    eventProb (fun ω : Ω => ∃ i, sel ω = some i) ≤
      eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ dens i ω) ω) := by
  classical
  apply eventProb_mono
  intro ω hω
  obtain ⟨i, hi⟩ := hω
  obtain ⟨hiGood, hdens⟩ := hsel ω i hi
  exact ⟨i, hiGood, hdens⟩

/-- The per-candidate cover mass is at least `γ` once the distributional oracle
both (i) commits only high-density `Good` candidates and (ii) succeeds on a
`γ`-mass of samples.  This is the cover-mass hypothesis of
`exists_heavy_candidate_of_mr_sampler_budget` (Lemma 6.3) and the hypothesis `hMass` of the
§8.3 consolidation. -/
theorem distributionalOracle_cover_ge_of_success_mass {Ω ι : Type*} [Fintype Ω]
    (Good : Finset ι) (dens : ι → Ω → ℝ) (level : ℝ) (sel : Ω → Option ι) {γ : ℝ}
    (hsel : ∀ ω i, sel ω = some i → i ∈ Good ∧ level ≤ dens i ω)
    (hmass : γ ≤ eventProb (fun ω : Ω => ∃ i, sel ω = some i)) :
    γ ≤ eventProb (fun ω : Ω =>
      ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ dens i ω) ω) :=
  le_trans hmass (distributionalOracle_cover_ge Good dens level sel hsel)

/-- **Cover from explanation + density certificate.**  If a per-candidate
explanation predicate `expl` certifies high density (`expl i ω → level ≤ dens i ω`
for `i ∈ Good`), then the explained mass `Pr[∃ i ∈ Good, expl i ω]` lower-bounds
the per-candidate cover mass.  (The `Option`-valued `sel` of
`distributionalOracle_cover_ge` is the same step phrased via a selection; this is
the directly-usable predicate form.) -/
theorem cover_ge_explained {Ω ι : Type*} [Fintype Ω]
    (Good : Finset ι) (dens : ι → Ω → ℝ) (level : ℝ) (expl : ι → Ω → Prop)
    (hExplDens : ∀ ω i, i ∈ Good → expl i ω → level ≤ dens i ω) :
    eventProb (fun ω : Ω => ∃ i ∈ Good, expl i ω) ≤
      eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ dens i ω) ω) := by
  classical
  apply eventProb_mono
  rintro ω ⟨i, hiGood, hexpl⟩
  exact ⟨i, hiGood, hExplDens ω i hiGood hexpl⟩

/-- **Consistent-and-explained mass.**  From a list-decoding coverage
`1 − δ ≤ Pr[¬C ∨ S]`, the consistent-and-explained mass is `Pr[C ∧ S] ≥ Pr[C] − δ`.
(Abstract event-algebra: `¬C ∨ S = ¬(C ∧ ¬S)`, so `Pr[C ∧ ¬S] ≤ δ`, and
`Pr[C] ≤ Pr[C ∧ S] + Pr[C ∧ ¬S]`.) -/
theorem consistentExplained_mass_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (C S : Ω → Prop) {δ : ℝ}
    (hcover : 1 - δ ≤ eventProb (fun ω : Ω => ¬ C ω ∨ S ω)) :
    eventProb (fun ω : Ω => C ω) - δ ≤ eventProb (fun ω : Ω => C ω ∧ S ω) := by
  classical
  have hbad : eventProb (fun ω : Ω => C ω ∧ ¬ S ω) ≤ δ := by
    have heq :
        eventProb (fun ω : Ω => ¬ C ω ∨ S ω) =
          1 - eventProb (fun ω : Ω => C ω ∧ ¬ S ω) := by
      rw [← eventProb_not_eq_one_sub (fun ω : Ω => C ω ∧ ¬ S ω)]
      congr 1
      funext ω
      apply propext
      constructor
      · rintro (hnc | hs)
        · exact fun h => hnc h.1
        · exact fun h => h.2 hs
      · intro h
        by_cases hc : C ω
        · exact Or.inr (by by_contra hns; exact h ⟨hc, hns⟩)
        · exact Or.inl hc
    rw [heq] at hcover
    linarith
  have hsplit :
      eventProb (fun ω : Ω => C ω) ≤
        eventProb (fun ω : Ω => C ω ∧ S ω) +
          eventProb (fun ω : Ω => C ω ∧ ¬ S ω) := by
    have hsub :
        eventProb (fun ω : Ω => C ω) ≤
          eventProb (fun ω : Ω => (C ω ∧ S ω) ∨ (C ω ∧ ¬ S ω)) := by
      apply eventProb_mono
      intro ω hc
      by_cases hs : S ω
      · exact Or.inl ⟨hc, hs⟩
      · exact Or.inr ⟨hc, hs⟩
    have hor := eventProb_or_le (fun ω : Ω => C ω ∧ S ω) (fun ω : Ω => C ω ∧ ¬ S ω)
    linarith [hsub, hor]
  linarith [hbad, hsplit]

/-- **§6.2 cover-mass from coverage + the density certificate.**  This is the
clean reduction of the §8.3 consolidation's `hMass` to a *single* obligation, the
**density certificate** `hcert`: a consistent (`C ω`) and explained
(`subExpl i ω`) sample carries a candidate of high density (`level ≤ dens i ω`).
Given that certificate and a list-decoding coverage `1 − δ ≤ Pr[¬C ∨ ∃ i ∈ Good,
subExpl i]`, the per-candidate cover mass is at least `Pr[C] − δ` (i.e.
`consistency − δ`).

Everything except `hcert` is proved here (event-algebra + the
explanation-to-cover step).  `hcert` is the §6.2 / §8.2 geometry
(an explained-and-whole-subspace-consistent sample has full candidate density).
It is *coupled*: it uses both `C` and `subExpl`.  The decoupled form, without the
consistency `C`, is false. -/
theorem cover_ge_consistency_sub {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (Good : Finset ι) (dens : ι → Ω → ℝ) (level : ℝ)
    (C : Ω → Prop) (subExpl : ι → Ω → Prop) {δ : ℝ}
    (hcert : ∀ ω i, i ∈ Good → C ω → subExpl i ω → level ≤ dens i ω)
    (hcover : 1 - δ ≤ eventProb (fun ω : Ω => ¬ C ω ∨ ∃ i ∈ Good, subExpl i ω)) :
    eventProb (fun ω : Ω => C ω) - δ ≤
      eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ dens i ω) ω) := by
  classical
  have h1 :
      eventProb (fun ω : Ω => C ω) - δ ≤
        eventProb (fun ω : Ω => C ω ∧ ∃ i ∈ Good, subExpl i ω) :=
    consistentExplained_mass_ge C (fun ω : Ω => ∃ i ∈ Good, subExpl i ω) hcover
  have h2 :
      eventProb (fun ω : Ω => C ω ∧ ∃ i ∈ Good, subExpl i ω) ≤
        eventProb (fun ω : Ω =>
          ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ dens i ω) ω) := by
    apply eventProb_mono
    rintro ω ⟨hC, i, hiGood, hexpl⟩
    exact ⟨i, hiGood, hcert ω i hiGood hC hexpl⟩
  linarith [h1, h2]

end PCP
