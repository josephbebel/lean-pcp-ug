import PCP.LDT.SubspaceListDecoding
import PCP.MRLowDegree.Section6.Consolidation.Sampler
import PCP.MRLowDegree.Sampling.AgreementCorollary56
import PCP.LDT.OracleCover

/-!
# §8.3 consolidation: a decoder that samples well gives a linear going-up bound

This file proves the §8.3 consolidation of Moshkovitz–Raz, *Sub-constant error low degree
test of almost-linear size*: from a *decoder* for a subspace low-degree-test system (Lemma 8.2,
possibly *quadratic* in the decoding function `f`) that *samples well*, we derive the linear
going-up bound: there is a single polynomial `Q` of degree `≤ d'` whose point agreement with the
fixed oracle `a₀` is at least `δ − 3√(d'/|F|)`.

## The 6.1 → 6.3 chain

The proof composes two lemmas:

* **Lemma 6.1** (`subspaceLDT_listDecoding_of_decoding`) takes the decoder
  `f` and produces a finite list `L` of degree-`≤ d'` polynomials, of size
  `|L| ≤ 2/δ'` (with `δ' = f(δ−ε₀) − ε₀`, `ε₀ = √(d'/|F|)`), explaining all but
  `δ` of the subspace consistency.  The *linear* compression `ε₀ = √(d'/|F|)`
  happens inside Lemma 6.1 (Prop 3.5 + Schwartz–Zippel); the value of `f`
  enters only through the bound on the list size.
* **Lemma 6.3** (`exists_heavy_candidate_of_mr_sampler_budget`) consolidates the
  list to a single globally heavy candidate, using the Chebyshev/variance bound.
  Its output `τ ≤ global Q` is the linear point-agreement bound, with
  `τ = δ − 3 ε₀`.

## From the subspace space to the sampling space

Lemma 6.1 controls the subspace consistency event over `𝒮.Ω`.  Lemma 6.3
requires a per-candidate density that concentrates over the line-sampling
space `(Fin m → K) × (Fin m → F)`, plus the cover mass over that same space.
These are different sample spaces, and two hypotheses connect them:

* `hSamplesWell`: the Corollary 5.6 variance bound, with the same statement as
  `agreementHittingRate_variance_le`. It is taken as a hypothesis so that the consolidation is
  stated abstractly; `samplesWell_of_corollary56` below proves it.
* `hMass`: the cover mass over the sampling space: at least `γ` of sampled lines
  hit some candidate above the level threshold.  This is the §6.2 consolidation step
  connecting the subspace coverage of Lemma 6.1 to the line-sampling distribution.

`subspaceLDT_consolidation_of_sampler` chains Lemmas 6.1 and 6.3 with these two hypotheses.
`subspaceLDT_consolidation_of_sampler_faithful` replaces `hMass` by the premises of the paper's
Lemma 6.3 (consistency, cover and a density certificate) and derives the mass from them.
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

open MvPolynomial Codes.ReedMuller Probability Codes Codes.ReedMuller Probability Codes Codes.ReedMuller Probability Codes Codes.ReedMuller Probability Codes

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  {m : ℕ}

/--
The samples-well variance bound, from Corollary 5.6:
for *every* polynomial `Q`, the agreement-hitting rate of `a₀` against `Q` over a
random subfield-direction line concentrates around `lowDegreeAgreementProb a₀ Q`
with second moment `≤ lowDegreeAgreementProb a₀ Q / |K|`.

This is `PCP.MRLowDegree.agreementHittingRate_variance_le` (proved from
Fourier/Parseval energy), in the universal form of the `hSamplesWell` hypothesis of the
consolidation theorem; in particular that hypothesis is satisfiable. -/
theorem samplesWell_of_corollary56 [Algebra K F] (a₀ : (Fin m → F) → F) :
    ∀ Q : MvPolynomial (Fin m) F,
      Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        (agreementHittingRate (K := K) (F := F) a₀ Q sample -
          lowDegreeAgreementProb (K := F) (n := m) a₀ Q) ^ (2 : ℕ)) ≤
        lowDegreeAgreementProb (K := F) (n := m) a₀ Q / (Fintype.card K : ℝ) := by
  intro Q
  exact agreementHittingRate_variance_le (K := K) (F := F) a₀ Q

/--
**Lemma 8.3 for a given list.**  Let `L` be a list of polynomials of degree `≤ d'` (as produced
by Lemma 6.1) with `|L| ≤ 2/δ'`, where `δ' = f(δ−ε₀) − ε₀` and `ε₀ = √(d'/|F|)`. Suppose the
level threshold satisfies `ε₀ ≤ level − (δ − 3ε₀)`, the Corollary 5.6 variance bound holds with
constant `1/H`, the Chebyshev condition `(4/δ')·(1/(H·ε₀²)) < γ` holds, and at least `γ` of the
sampled lines hit some `Q ∈ L` at the level threshold (`hmass`). Then there is a polynomial `Q`
of degree `≤ d'` with point agreement at least `(δ − ε₀) − 2ε₀ = δ − 3ε₀`.

This is the Lemma 6.3 consolidation step of `subspaceLDT_consolidation_of_sampler`; the decoder
and Schwartz–Zippel hypotheses enter only through Lemma 6.1, which produces `L`. The hypotheses
`hLcover` and `hLheavy` are not used by the proof. -/
theorem subspaceLDT_consolidation_of_sampler_core
    [Algebra K F]
    {𝒮 : SubspaceLDTSystem F m}
    {d' : ℕ}
    {f : ℝ → ℝ}
    (a₀ : (Fin m → F) → F)
    {δ : ℝ}
    {H : ℝ}
    (hH_pos : 0 < H)
    (hδ'_pos : 0 < f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (L : Finset (MvPolynomial (Fin m) F))
    (hLcard : (L.card : ℝ) ≤
      2 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))))
    (hLdeg : ∀ Q ∈ L, Q.totalDegree ≤ d')
    (hLcover : 1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
      ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω))
    (hLheavy : ∀ Q ∈ L,
      f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
        pointAgreementOracle a₀ Q)
    {level γ : ℝ}
    (hlevel : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      level - (δ - 3 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))))
    (hsqrt_pos : 0 < Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hBudget :
      (4 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))) *
        (1 / (H * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ^ (2 : ℕ))) < γ)
    (hSamplesWell : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        (agreementHittingRate (K := K) (F := F) a₀ Q sample -
          lowDegreeAgreementProb (K := F) (n := m) a₀ Q) ^ (2 : ℕ)) ≤
        (1 : ℝ) / H)
    (hmass : γ ≤ eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
      ListSoundness.goodIndexedEvent L
        (fun Q sample => level ≤ agreementHittingRate (K := K) (F := F) a₀ Q sample)
        sample)) :
    ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ d' ∧
      (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
        pointAgreementOracle a₀ Q := by
  classical
  have _ : 1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
      ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) := hLcover
  have _ : ∀ Q ∈ L,
      f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
        pointAgreementOracle a₀ Q := hLheavy
  set ε₀ : ℝ := Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) with hε₀def
  set δ' : ℝ := f (δ - ε₀) - ε₀ with hδ'def
  -- Step 3 (Lemma 6.3): consolidate the list to a single globally heavy candidate.
  have hδ'_pos' : (0 : ℝ) < δ' := hδ'_pos
  -- Lemma 6.1 gives `|L| ≤ 2/δ'`; Lemma 6.3 wants `|L| ≤ 4/δ'` (a weaker bound).
  have hLcard4 : (L.card : ℝ) ≤ 4 / δ' := by
    refine hLcard.trans ?_
    rw [div_le_div_iff_of_pos_right hδ'_pos']
    norm_num
  obtain ⟨Q, hQmem, hQheavy⟩ :=
    exists_heavy_candidate_of_mr_sampler_budget
      (Ω := (Fin m → K) × (Fin m → F))
      (ι := MvPolynomial (Fin m) F)
      L
      (fun Q sample => agreementHittingRate (K := K) (F := F) a₀ Q sample)
      (fun Q => lowDegreeAgreementProb (K := F) (n := m) a₀ Q)
      (level := level)
      (τ := δ - 3 * ε₀)
      (ε := ε₀)
      (γ := γ)
      (δ := δ')
      (H := H)
      hsqrt_pos hδ'_pos' hH_pos
      hlevel hLcard4 hmass hBudget
      (fun Q hQ => hSamplesWell Q (hLdeg Q hQ))
  -- Step 4: the candidate's global agreement is its point agreement.
  refine ⟨Q, hLdeg Q hQmem, ?_⟩
  have hpt : lowDegreeAgreementProb (K := F) (n := m) a₀ Q =
      pointAgreementOracle a₀ Q := rfl
  rw [hpt] at hQheavy
  have hτeq : (δ - ε₀) - 2 * ε₀ = δ - 3 * ε₀ := by ring
  rw [hτeq]
  exact hQheavy

/--
**Lemma 8.3 (consolidation): a decoder that samples well gives a linear bound.**

Given a subspace-LDT system `𝒮` admitting a decoder at degree `d'` and decoding
function `f` (Lemma 8.2, possibly quadratic), the subspace Schwartz–Zippel bound,
a fixed point oracle `a₀`, the locality parameter `δ` between `√(d'/|F|)` and `1`,
the samples-well variance bound `hSamplesWell` (Corollary 5.6), and a
cover mass `hMass` for the sampling distribution, there is a single polynomial `Q`
of degree `≤ d'` whose point agreement with `a₀` is at least the linear bound
`δ − 3√(d'/|F|)`.

The bound is `(δ − ε₀) − 2ε₀ = δ − 3ε₀` with `ε₀ = √(d'/|F|)`, matching §8.3's
`γ − O(θ)` with `θ = √(d'/|F|)`.  Lemma 6.3 is applied with index type
`ι := MvPolynomial (Fin m) F` and `Good := L`, the list from Lemma 6.1. -/
theorem subspaceLDT_consolidation_of_sampler
    [Algebra K F]
    (𝒮 : SubspaceLDTSystem F m)
    {d' : ℕ}
    (hd' : d' + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ d') (hm1 : 1 ≤ m)
    {f : ℝ → ℝ}
    (hDecode : IsSubspaceDecoder 𝒮 d' f)
    (hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧ MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        (d' : ℝ) / (Fintype.card F : ℝ))
    (a₀ : (Fin m → F) → F)
    {δ : ℝ}
    (hδ_lo : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) < δ)
    (hδ_hi : δ < 1)
    (hδ' : 2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    {H : ℝ}
    (hH_pos : 0 < H)
    -- Cor 5.6 samples-well variance bound (cf. `samplesWell_of_corollary56`).
    (hSamplesWell : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        (agreementHittingRate (K := K) (F := F) a₀ Q sample -
          lowDegreeAgreementProb (K := F) (n := m) a₀ Q) ^ (2 : ℕ)) ≤
        (1 : ℝ) / H)
    -- The level threshold and the variance condition of Lemma 6.3.
    {level γ : ℝ}
    (hlevel : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      level - (δ - 3 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))))
    (hsqrt_pos : 0 < Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hBudget :
      (4 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))) *
        (1 / (H * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ^ (2 : ℕ))) < γ)
    -- Cover mass: the sampling distribution hits some heavy candidate
    -- with mass ≥ γ (the §6.2 samples-well consolidation property).
    (hMass : ∀ L : Finset (MvPolynomial (Fin m) F),
      (L.card : ℝ) ≤
        2 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) →
      (∀ Q ∈ L, Q.totalDegree ≤ d') →
      1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) →
      γ ≤ eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        ListSoundness.goodIndexedEvent L
          (fun Q sample => level ≤ agreementHittingRate (K := K) (F := F) a₀ Q sample)
          sample)) :
    ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ d' ∧
      (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
        pointAgreementOracle a₀ Q := by
  classical
  set ε₀ : ℝ := Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) with hε₀def
  set δ' : ℝ := f (δ - ε₀) - ε₀ with hδ'def
  -- Step 1 (Lemma 6.1): obtain the heavy list `L`.
  obtain ⟨L, hLcard, hLdeg, hLheavy, hLcover⟩ :=
    subspaceLDT_listDecoding_of_decoding 𝒮 hd' hd1 hm1 hDecode hSZ a₀
      hδ_lo hδ_hi hδ' hδ'_pos
  -- Step 2: cover mass over the sampling space.
  have hmass := hMass L hLcard hLdeg hLcover
  -- Steps 3–4: Lemma 6.3 via `subspaceLDT_consolidation_of_sampler_core`.
  exact subspaceLDT_consolidation_of_sampler_core a₀ hH_pos hδ'_pos L hLcard hLdeg
    hLcover hLheavy hlevel hsqrt_pos hBudget hSamplesWell hmass

/--
**Lemma 8.3 from the premises of Lemma 6.3: consistency + cover + density certificate ⇒
linear bound.**

Unlike `subspaceLDT_consolidation_of_sampler`, which takes the cover mass
`hMass : γ ≤ Pr[goodIndexedEvent at level]` as a hypothesis, this version derives that mass from
the consistency premise, as the paper does in its proof of Lemma 6.3.

The three Lemma 6.3 hypotheses, all over the line-sampling space `(Fin m → K) × (Fin m → F)`
(the space on which `agreementHittingRate` concentrates):

* `hConsist`, **consistency** (premise 1 of Lemma 6.3):
  `γmass ≤ Pr_sample[C sample]`, where `C` is the line-sampler consistency predicate.
* `hCoverLine`, **cover** (premise 2), with the list `L` from Lemma 6.1:
  `1 − δcov ≤ Pr_sample[¬C ∨ ∃ Q ∈ L, subExpl Q sample]`.
* `hcert`, the **density certificate** (the §6.2 geometry): on a consistent (`C sample`) and
  explained (`subExpl Q sample`) line, `level ≤ agreementHittingRate a₀ Q sample`.  The level
  is required only on consistent and explained samples, not globally.

By `cover_ge_consistency_sub` (`PCP.LDT.OracleCover`) the `goodIndexedEvent` mass is
`≥ Pr[C] − δcov ≥ γmass − δcov`; then
`exists_heavy_candidate_of_mr_sampler_budget` (with the Corollary 5.6 variance bound) yields a
single candidate of degree `≤ d'` with point agreement `≥ (δ − ε₀) − 2ε₀ = δ − 3ε₀`, the same
linear bound as `subspaceLDT_consolidation_of_sampler`. -/
theorem subspaceLDT_consolidation_of_sampler_faithful
    [Algebra K F]
    (𝒮 : SubspaceLDTSystem F m)
    {d' : ℕ}
    (hd' : d' + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ d') (hm1 : 1 ≤ m)
    {f : ℝ → ℝ}
    (hDecode : IsSubspaceDecoder 𝒮 d' f)
    (hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧ MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        (d' : ℝ) / (Fintype.card F : ℝ))
    (a₀ : (Fin m → F) → F)
    {δ : ℝ}
    (hδ_lo : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) < δ)
    (hδ_hi : δ < 1)
    (hδ' : 2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    {H : ℝ}
    (hH_pos : 0 < H)
    (hSamplesWell : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d' →
      Probability.avg (fun sample : (Fin m → K) × (Fin m → F) =>
        (agreementHittingRate (K := K) (F := F) a₀ Q sample -
          lowDegreeAgreementProb (K := F) (n := m) a₀ Q) ^ (2 : ℕ)) ≤
        (1 : ℝ) / H)
    {level γmass δcov : ℝ}
    (hlevel : Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
      level - (δ - 3 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))))
    (hsqrt_pos : 0 < Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))
    (hBudget :
      (4 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)))) *
        (1 / (H * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ^ (2 : ℕ))) <
        γmass - δcov)
    -- Lemma 6.3 inputs over the line-sampling space.
    (C : (Fin m → K) × (Fin m → F) → Prop) [DecidablePred C]
    (subExpl : MvPolynomial (Fin m) F → (Fin m → K) × (Fin m → F) → Prop)
    -- Consistency (paper premise 1): the line-sampler consistency is `≥ γmass`.
    (hConsist : γmass ≤ eventProb C)
    -- Density certificate (§6.2 geometry, conditional on `C ∧ subExpl`): a
    -- consistent+explained line carries a candidate of density `≥ level`.
    (hcert : ∀ sample Q, C sample → subExpl Q sample →
        level ≤ agreementHittingRate (K := K) (F := F) a₀ Q sample)
    -- Line-space cover (paper premise 2), with the Lemma-6.1 list `L`.
    (hCoverLine : ∀ L : Finset (MvPolynomial (Fin m) F),
      (L.card : ℝ) ≤
        2 / (f (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) →
      (∀ Q ∈ L, Q.totalDegree ≤ d') →
      1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) →
      1 - δcov ≤ eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        ¬ C sample ∨ ∃ Q ∈ L, subExpl Q sample)) :
    ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ d' ∧
      (δ - Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ))) -
        2 * Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) ≤
        pointAgreementOracle a₀ Q := by
  classical
  set ε₀ : ℝ := Real.sqrt ((d' : ℝ) / (Fintype.card F : ℝ)) with hε₀def
  set δ' : ℝ := f (δ - ε₀) - ε₀ with hδ'def
  -- Step 1 (Lemma 6.1): obtain the heavy list `L`.
  obtain ⟨L, hLcard, hLdeg, hLheavy, hLcover⟩ :=
    subspaceLDT_listDecoding_of_decoding 𝒮 hd' hd1 hm1 hDecode hSZ a₀
      hδ_lo hδ_hi hδ' hδ'_pos
  -- Step 2 (cover mass): derive the `goodIndexedEvent` mass from the
  -- consistency premise via `cover_ge_consistency_sub`.
  have hcoverLine := hCoverLine L hLcard hLdeg hLcover
  have hgood :=
    PCP.cover_ge_consistency_sub (Ω := (Fin m → K) × (Fin m → F))
      (ι := MvPolynomial (Fin m) F)
      L (fun Q sample => agreementHittingRate (K := K) (F := F) a₀ Q sample)
      level C subExpl
      (fun sample Q _hQ hC hE => hcert sample Q hC hE) hcoverLine
  have hmass : γmass - δcov ≤ eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
      ListSoundness.goodIndexedEvent L
        (fun Q sample => level ≤ agreementHittingRate (K := K) (F := F) a₀ Q sample)
        sample) := by
    linarith [hgood, hConsist]
  -- Steps 3–4: Lemma 6.3 via `subspaceLDT_consolidation_of_sampler_core`.
  exact subspaceLDT_consolidation_of_sampler_core a₀ hH_pos hδ'_pos L hLcard hLdeg
    hLcover hLheavy hlevel hsqrt_pos hBudget hSamplesWell hmass

end
end PCP.MRLowDegree
