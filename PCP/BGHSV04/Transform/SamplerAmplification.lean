import PCP.BGHSV04.Basic
import PCP.DinurReingold.NeighborHitter

/-!
# Oblivious-sampler soundness amplification for PCPPs

This file formalizes the verifier-transport step of Corollary 6 of Ben-Sasson–Sudan, *Simple PCPs
with Poly-log Rate and Query Complexity*, for the `PCP.BGHSV04.PCPPVerifier` API (Definition 2.3
of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*).

The construction amplifies soundness without extra randomness: a base PCPP verifier whose
soundness error `s` is only bounded away from `1` (in the application to Ben-Sasson–Goldreich–
Harsha–Sudan–Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*, `s` is
`1 - Θ(1/polylog T)`) becomes one with constant soundness error. The query complexity is
multiplied by a polynomial in `1/(1-s)` with an absolute exponent, and the random string is
unchanged.

An expander walk does not achieve this: it costs `O(1)` bits per step and would need
`Θ(polylog T)` steps, exceeding the randomness budget `log T + O(log log T)`. The construction
uses instead the one-shot expander-neighbourhood hitter
(`PCP.DinurReingold.exists_neighborHitterFamily_target_deg`), whose seed space has the same
cardinality as the base random space. Here the seed type is taken to be the base random type
`Rand` itself, so the absence of randomness overhead holds by `rfl`.

## Main results

* `ObliviousSampler`: a finite averaging (oblivious) sampler, with `sampleCount` base random
  strings per seed and the event-hitting inequality used in Corollary 6. It is the analogue of
  `PCP.BenSassonSudan.ObliviousSampler` with the bad fraction `bad` a parameter rather than fixed
  at `1/2`.
* `ObliviousSampler.ofHittingSetFamily`: the passage from `PCP.DinurReingold.HittingSetFamily`
  (a `Finset.filter`-cardinality statement) to the `Probability.eventProb` form, with
  `Seed = Rand`.
* `ObliviousSampler.toHitterSampler`: the complementary form as a `PCP.HitterSampler`, the input
  that `PCP.BGHSV04.PCPPVerifier.hitterRepeat` takes.
* `exists_amplified_pcppVerifier_const` / `exists_amplified_pcppVerifier`: every `PCPPVerifier`
  with soundness `s < 1` yields one with soundness an arbitrary constant `γ` (respectively `1/2`),
  over the same random string type, with query complexity `k * queryCount` for
  `k ≤ hitterDegBase * (1 + 1/(γ*(1-s))) ^ hitterDegExp`.
* `exists_amplified_pcppVerifier_seed`: the same statement with an explicit seed type, recording
  `Fintype.card Seed = Fintype.card Rand`.
-/

namespace PCP.BGHSV04
section

open PCP.DinurReingold

universe u

noncomputable section

/-- A finite **oblivious (averaging) sampler** for events of mass at least `threshold`.

The sampler's seed is the amplified verifier's random string, and its `sampleCount` outputs are the
base verifier random strings used in one amplified run. The `hit` field is the averaging-sampler
property used in Ben-Sasson–Sudan's Corollary 6: any event of base mass at least `threshold` is
hit by some sample, except for a `bad` fraction of the seeds. -/
structure ObliviousSampler (Base Seed : Type*) [Fintype Base] [Fintype Seed]
    (sampleCount : ℕ) (threshold bad : ℝ) where
  /-- The `sampleCount` base random strings produced from one seed. -/
  sample : Seed → Fin sampleCount → Base
  /-- The hitting guarantee: a `threshold`-dense event is hit from all but a `bad` fraction of
  seeds. -/
  hit : ∀ E : Base → Prop, threshold ≤ Probability.eventProb E →
    1 - bad ≤ Probability.eventProb (fun seed => ∃ i : Fin sampleCount, E (sample seed i))

namespace ObliviousSampler

/-! ### From a hitting-set family to an oblivious sampler

`PCP.DinurReingold.HittingSetFamily N N k μ β` is a family of `k`-tuples of `[N]`, indexed by `[N]`
itself: the seed space and the base space have the same cardinality, which is why the one-shot
neighbourhood hitter is used rather than a walk. Transporting it along
`Fintype.equivFin Rand : Rand ≃ Fin (Fintype.card Rand)` gives a sampler whose seed type is
`Rand`. -/

/-- The sampling map of a hitting-set family on `Rand`'s own index set, transported back to
`Rand`. Both the seed and the sampled points live in `Rand` itself. -/
def hittingSample {Rand : Type*} [Fintype Rand] {k : ℕ} {μ β : ℝ}
    (Fam : HittingSetFamily (Fintype.card Rand) (Fintype.card Rand) k μ β) :
    Rand → Fin k → Rand :=
  fun seed i => (Fintype.equivFin Rand).symm (Fam.F (Fintype.equivFin Rand seed) i)

/-- The hitting-set family's `Finset.filter`-cardinality guarantee, restated in
`Probability.eventProb` form for `hittingSample`. The target set `T` is the index set of the
event `E`, and the two `Finset.filter`s are transported along `Fintype.equivFin Rand`. -/
theorem eventProb_exists_hittingSample {Rand : Type*} [Fintype Rand] [Nonempty Rand]
    {k : ℕ} {μ β : ℝ}
    (Fam : HittingSetFamily (Fintype.card Rand) (Fintype.card Rand) k μ β)
    (E : Rand → Prop) (hE : μ ≤ Probability.eventProb E) :
    1 - β ≤ Probability.eventProb (fun seed : Rand => ∃ i : Fin k, E (hittingSample Fam seed i)) := by
  classical
  let N : ℕ := Fintype.card Rand
  let e : Rand ≃ Fin N := Fintype.equivFin Rand
  have he : e = Fintype.equivFin Rand := rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    show (0 : ℝ) < (Fintype.card Rand : ℝ)
    exact_mod_cast Fintype.card_pos
  let T : Finset (Fin N) := Finset.univ.filter (fun x => E (e.symm x))
  have hT : T = Finset.univ.filter (fun x => E (e.symm x)) := rfl
  -- `|T| = |{r | E r}|`, by reindexing along `e`.
  have hTcardNat : T.card = (Finset.univ.filter E).card := by
    rw [hT, Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp e.symm (fun r : Rand => if E r then 1 else 0)
  have hEprob : Probability.eventProb E = ((Finset.univ.filter E).card : ℝ) / (N : ℝ) :=
    eventProb_eq_filter_card_div E
  -- The density hypothesis, in the form `HittingSetFamily.hit` wants.
  have hTge : (μ * N : ℝ) ≤ (T.card : ℝ) := by
    have hTcard : (T.card : ℝ) = ((Finset.univ.filter E).card : ℝ) := by
      exact_mod_cast hTcardNat
    rw [hTcard]
    rw [hEprob, le_div_iff₀ hNpos] at hE
    exact hE
  have hhit := Fam.hit T hTge
  -- The two "hit" filters agree, again by reindexing along `e`.
  have hpred : ∀ x : Fin N,
      (∃ i : Fin k, E (hittingSample Fam (e.symm x) i)) ↔ (∃ j, Fam.F x j ∈ T) := by
    intro x
    have hstep : ∀ i : Fin k, hittingSample Fam (e.symm x) i = e.symm (Fam.F x i) := by
      intro i
      simp [hittingSample, he]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [hstep i] at hi
      simpa [hT] using hi
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [hstep j]
      simpa [hT] using hj
  have hset : (Finset.univ.filter fun seed : Rand => ∃ i : Fin k, E (hittingSample Fam seed i)) =
      (Finset.univ.filter fun x : Fin N => ∃ j, Fam.F x j ∈ T).image e.symm := by
    ext seed
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨e seed, ?_, by simp⟩
      exact (hpred (e seed)).mp (by simpa using h)
    · rintro ⟨x, hx, rfl⟩
      exact (hpred x).mpr hx
  have hcardNat :
      (Finset.univ.filter fun seed : Rand => ∃ i : Fin k, E (hittingSample Fam seed i)).card =
        (Finset.univ.filter fun x : Fin N => ∃ j, Fam.F x j ∈ T).card := by
    rw [hset, Finset.card_image_of_injective _ e.symm.injective]
  have hcard :
      ((Finset.univ.filter fun seed : Rand => ∃ i : Fin k, E (hittingSample Fam seed i)).card : ℝ) =
        ((Finset.univ.filter fun x : Fin N => ∃ j, Fam.F x j ∈ T).card : ℝ) := by
    exact_mod_cast hcardNat
  rw [eventProb_eq_filter_card_div, hcard, le_div_iff₀ hNpos]
  linarith [hhit]

/-- **From hitting sets to samplers.** A `HittingSetFamily` on `Rand`'s own index set is an
oblivious sampler whose seed type is `Rand` itself, so it uses no additional randomness. -/
def ofHittingSetFamily {Rand : Type*} [Fintype Rand] [Nonempty Rand] {k : ℕ} {μ β : ℝ}
    (Fam : HittingSetFamily (Fintype.card Rand) (Fintype.card Rand) k μ β) :
    ObliviousSampler Rand Rand k μ β where
  sample := hittingSample Fam
  hit := eventProb_exists_hittingSample Fam

/-- An oblivious sampler at threshold `μ` is a `PCP.HitterSampler` at base density `s` and
error `β`, whenever `μ ≤ 1 - s`.

`HitterSampler.sound` bounds the probability that all samples land in a sparse event `A`; the
sampler's `hit` field lower-bounds the probability that some sample lands in the dense event
`¬ A`. The two events are complements of each other. -/
def toHitterSampler {Base Seed : Type*} [Fintype Base] [Fintype Seed] [Nonempty Base]
    [Nonempty Seed] {k : ℕ} {μ β s : ℝ} (S : ObliviousSampler Base Seed k μ β)
    (hs : μ ≤ 1 - s) :
    PCP.HitterSampler Base Seed k s β where
  queries := S.sample
  sound := by
    classical
    intro A hA
    have hE : μ ≤ Probability.eventProb (fun r => ¬ A r) := by
      rw [eventProb_compl A]
      linarith
    have hhit := S.hit (fun r => ¬ A r) hE
    have heq : (fun seed : Seed => ∀ j : Fin k, A (S.sample seed j)) =
        fun seed : Seed => ¬ ∃ j : Fin k, ¬ A (S.sample seed j) := by
      funext seed
      apply propext
      constructor
      · rintro h ⟨j, hj⟩
        exact hj (h j)
      · intro h j
        by_contra hj
        exact h ⟨j, hj⟩
    rw [heq, eventProb_compl]
    linarith

end ObliviousSampler

/-! ### The transport theorem

Given the sampler, the amplified verifier is `PCP.BGHSV04.PCPPVerifier.hitterRepeat`: its query
index type is `Fin (k * queryCount)`, split by `finProdFinEquiv` into a sample block and a base
query, and it accepts iff all `k` sampled base executions accept. Completeness is inherited (the
base proof works at every base random string, hence at every sample); soundness is the hitting
inequality applied to the base rejection event. -/

/-- **Corollary 6 of Ben-Sasson–Sudan, arbitrary constant soundness.**

A PCPP verifier with soundness error `s < 1` is amplified to one with soundness error an arbitrary
constant `γ ∈ (0,1)`, over the same random string type `Rand` (no randomness overhead), at the
cost of multiplying the query complexity by `k ≤ hitterDegBase * (1 + 1/(γ*(1-s))) ^ hitterDegExp`,
where `hitterDegBase` and `hitterDegExp` are absolute constants. -/
theorem exists_amplified_pcppVerifier_const
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    [Nonempty Rand] {L : PairLanguage X K answerBits} {δ s γ : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hs : s < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ (hitterDegBase : ℝ) * (1 + 1 / (γ * (1 - s))) ^ hitterDegExp ∧
      Nonempty (PCPPVerifier X K proofLen answerBits (k * queryCount) Rand L δ γ) := by
  classical
  obtain ⟨k, hkpos, hkbound, Fam, -⟩ :=
    exists_neighborHitterFamily_target_deg (Fintype.card Rand) (1 - s) γ (by linarith) hγ0 hγ1
  refine ⟨k, hkpos, hkbound, ⟨?_⟩⟩
  exact V.hitterRepeat
    ((ObliviousSampler.ofHittingSetFamily Fam).toHitterSampler (le_refl (1 - s)))

/-- **Corollary 6 of Ben-Sasson–Sudan, soundness `1/2`.** The `γ = 1/2` instance of
`exists_amplified_pcppVerifier_const`: constant soundness error, unchanged random string type, and
query complexity multiplied by a polynomial in `1/(1-s)` with an absolute exponent. -/
theorem exists_amplified_pcppVerifier
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    [Nonempty Rand] {L : PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hs : s < 1) :
    ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ (hitterDegBase : ℝ) * (1 + 1 / ((1 - s) * (1 / 2))) ^ hitterDegExp ∧
      Nonempty (PCPPVerifier X K proofLen answerBits (k * queryCount) Rand L δ (1 / 2)) := by
  obtain ⟨k, hkpos, hkbound, hV⟩ :=
    exists_amplified_pcppVerifier_const V hs (γ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨k, hkpos, by rwa [mul_comm (1 - s) (1 / 2 : ℝ)], hV⟩

/-- **Corollary 6 of Ben-Sasson–Sudan, with an explicit seed type.**

The same statement as `exists_amplified_pcppVerifier`, phrased with an explicit seed type so that
the conclusion `Fintype.card Seed = Fintype.card Rand` (no randomness overhead) appears in the
statement. The witness is `Seed = Rand`, so the cardinality equality is `rfl`. -/
theorem exists_amplified_pcppVerifier_seed
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type u} [Fintype Rand]
    [Nonempty Rand] {L : PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hs : s < 1) :
    ∃ (k : ℕ) (Seed : Type u) (_ : Fintype Seed),
      0 < k ∧
      (k : ℝ) ≤ (hitterDegBase : ℝ) * (1 + 1 / ((1 - s) * (1 / 2))) ^ hitterDegExp ∧
      Fintype.card Seed = Fintype.card Rand ∧
      Nonempty (PCPPVerifier X K proofLen answerBits (k * queryCount) Seed L δ (1 / 2)) := by
  obtain ⟨k, hkpos, hkbound, hV⟩ := exists_amplified_pcppVerifier V hs
  exact ⟨k, Rand, inferInstance, hkpos, hkbound, rfl, hV⟩

end

end
end PCP.BGHSV04
