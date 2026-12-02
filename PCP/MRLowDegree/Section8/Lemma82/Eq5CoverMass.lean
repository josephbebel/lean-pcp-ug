import PCP.LDT.SubspaceListDecoding
import PCP.MRLowDegree.Sampling.HittingRateThresholdMass
import PCP.MRLowDegree.Section8.Lemma83
import PCP.MRLowDegree.Section8.Lemma82.Eq5EventDecomposition
import PCP.MRLowDegree.Section8.Lemma82.NeighbourExistence

/-!
# §8.2 equation (5) cover mass and the §6.3 Chebyshev condition for the plane-oracle going-up step

Two inequalities used in the plane-oracle going-up step of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size*.  Both are stated over an arbitrary point oracle `a₀`, a
finite candidate list `L`, and scalar parameters `δ, ε₀, level, γmass`.  In the going-up step
one takes `a₀ = B ∘ s.point`, `ε₀ = √(2kd₀/|F|)`, `δ = γ − (8k−10)θ_k` and
`level = γmass = δ − 2ε₀`.

## The §6.3 Chebyshev condition

This is the inequality `(4/δ')·(1/(|K|·ε₀²)) < γmass`, with `δ' = (δ−ε₀)² − 3ε₀ − ε₀ =
(δ−ε₀)² − 4ε₀ > 0` the decoding threshold of §8.2 and `γmass = δ − 2ε₀`.  The paper obtains it
from its choice of field size (`|K|·ε₀² ≫ 1/δ'`).  Here that choice is the hypothesis
`4 < γmass·(δ'·(|K|·ε₀²))`, from which the inequality follows
(`planeOracleEq5CoverMass_hBudget`).

## The §6.2 cover mass (equation (5))

The cover-mass statement is `γmass ≤ Pr_sample[goodIndexedEvent]`, where
`goodIndexedEvent L (level ≤ agreementHittingRate a₀ Q ·) sample` asks for a candidate `Q ∈ L`
whose subfield-direction line agreement rate reaches `level`.  This is the `hMass` hypothesis of
`subspaceLDT_consolidation_of_sampler` (in `PCP.MRLowDegree.Section8.Lemma83`).

`planeOracleEq5CoverMass_mass_of_heavyCandidate`: once a single candidate `Q* ∈ L` has global
low-degree agreement probability with `a₀` at least `γmass·(1−level)+level`, the §6.2
reverse-Markov threshold lift (`div_le_eventProb_level_le_agreementHittingRate`, combining
the §5.3 unbiasedness with Markov's inequality) and monotonicity of `goodIndexedEvent` give
cover mass at least `γmass`.

The heavy candidate (`exists_heavyExplainedCandidate_of_coveredSubspaceMass`) comes from the
§6.2 averaging step (`Finset.exists_le_of_sum_le`) over the list-decoded candidates
`Q₁,…,Q_t`.  Its hypothesis is the list-averaged global agreement bound
`|L|·(γmass·(1−level)+level) ≤ ∑_{Q∈L} lowDegreeAgreementProb a₀ Q` (`hEq5sum`), which in the
paper is the output of the equation (5) argument: the Lemma 8.1 pair count `γ²−1/|H|`,
`eq5_pointAgreementExplained_ge_of_inconsistentOrExplained`, and the list-decoding pigeonhole.
The subspace cover event alone gives only the union bound
`coveredSubspaceMass_le_sum_lowDegreeAgreementProb`.
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

open Probability Codes Probability Codes MvPolynomial Probability Codes

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]

/-! ## §6.3 Chebyshev/variance condition (arithmetic) -/

/--
**§6.3 Chebyshev condition, numerical form.**

The inequality `(4/δ')·(1/(c·ε₀²)) < γmass` of the plane-oracle going-up step, where
`δ' = (δ−ε₀)² − 3ε₀ − ε₀ > 0` is the decoding threshold of §8.2, `c > 0` is the Corollary 5.6
variance scale (`|K|` in applications), `ε₀ > 0` the compression radius and `γmass` the
cover-mass threshold, follows from `hregime : 4 < γmass · (δ' · (c · ε₀²))`, the paper's
field-size choice `c·ε₀² ≫ 1/δ'`. -/
theorem eq5_arithmetic_hBudget
    {c δ ε₀ γmass : ℝ}
    (hc_pos : 0 < c)
    (hsqrt_pos : 0 < ε₀)
    (hδ'_pos : 0 < (δ - ε₀) ^ 2 - 3 * ε₀ - ε₀)
    (hregime : 4 < γmass * (((δ - ε₀) ^ 2 - 3 * ε₀ - ε₀) * (c * ε₀ ^ 2))) :
    4 / ((δ - ε₀) ^ 2 - 3 * ε₀ - ε₀) * (1 / (c * ε₀ ^ 2)) < γmass := by
  have hcε : 0 < c * ε₀ ^ 2 := by positivity
  rw [div_mul_div_comm, mul_one, div_lt_iff₀ (by positivity)]
  nlinarith [hregime]

/--
**§6.3 Chebyshev condition** in the variables of the going-up step: with
`δ' = (δ−ε₀)² − 3ε₀ − ε₀`, `(4/δ')·(1/(c·ε₀²)) < γmass` follows from
`4 < γmass·(δ'·(c·ε₀²))`.  In applications `c = |K|`. -/
theorem planeOracleEq5CoverMass_hBudget
    {c δ ε₀ γmass : ℝ}
    (hc_pos : 0 < c)
    (hsqrt_pos : 0 < ε₀)
    (hδ'_pos : 0 < (δ - ε₀) ^ 2 - 3 * ε₀ - ε₀)
    (hregime : 4 < γmass * (((δ - ε₀) ^ 2 - 3 * ε₀ - ε₀) * (c * ε₀ ^ 2))) :
    4 / ((δ - ε₀) ^ 2 - 3 * ε₀ - ε₀) * (1 / (c * ε₀ ^ 2)) < γmass :=
  eq5_arithmetic_hBudget hc_pos hsqrt_pos hδ'_pos hregime

/-! ## §6.2 cover-mass: heavy candidate ⇒ line-sampler threshold mass -/

variable [Algebra K F] {m : ℕ}

/-! ### §5.3/§8.1 product marginals and the union-bound half of equation (5)

The §8.1 hyperplane-pair sample space presents the ambient point set as a uniform product
`(direction) × (point)`; the cover event `subExplains Q ω` depends only on the point coordinate.
Two lemmas handle this part of equation (5):

* `eventProb_prod_snd_eq'`: the §5.3 second-factor marginal.  Adding an independent nonempty
  first coordinate and projecting to the second factor preserves uniform event probability.
* `coveredSubspaceMass_le_sum_lowDegreeAgreementProb`: the §6.2 union bound.  From the subspace
  cover `1 − δ ≤ Pr_ω[¬eq ∨ ∃ Q ∈ L, subExplains Q ω]` and the per-candidate identity
  `Pr_ω[subExplains Q ω] = lowDegreeAgreementProb a₀ Q`, the list-summed global agreement plus
  the disagreement mass is at least `1 − δ`.

The per-candidate bound `γmass·(1−level)+level ≤ lowDegreeAgreementProb a₀ Q` used below comes
from the list decoding of §6.1, through the hypothesis `hEq5sum`. -/

/-- **§5.3 second-factor marginal.**  Adding an independent nonempty first coordinate and
projecting to the second factor preserves uniform event probability.  This is the mirror of
`eventProb_prod_fst_eq`. -/
theorem _root_.PCP.MRLowDegree.eventProb_prod_snd_eq'
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (E : B → Prop) :
    eventProb (fun sample : A × B => E sample.2) = eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_right (fun p : A × B => E p.2)]
  have hfib : (fun a : A => eventProb (fun b : B => E (a, b).2)) =
      fun _ : A => eventProb E := rfl
  rw [hfib, PCP.MRLowDegree.avg_const_eq]

omit [DecidableEq F] in
/-- **§6.2 cover-mass union bound.**  If the subspace cover holds
(`1 − δ ≤ Pr_ω[¬eq ∨ ∃ Q ∈ L, subExplains Q ω]`) and each candidate's cover-event probability
equals its global low-degree agreement probability (`hbridge`, the §5.3 unbiasedness
identity), then the list-summed global agreement plus the disagreement mass `Pr_ω[¬eq]` is at
least `1 − δ` (the union-bound half of equation (5)). -/
theorem coveredSubspaceMass_le_sum_lowDegreeAgreementProb
    (𝒮 : SubspaceLDTSystem F m)
    (a₀ : (Fin m → F) → F) (L : Finset (MvPolynomial (Fin m) F))
    {δ : ℝ}
    (hbridge : ∀ Q ∈ L,
      eventProb (fun ω : 𝒮.Ω => 𝒮.subExplains Q ω) =
        Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Q)
    (hcover : 1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
      ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω)) :
    1 - δ ≤
      ∑ Q ∈ L, Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Q +
        eventProb (fun ω : 𝒮.Ω => ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω))) := by
  classical
  -- Union bound on the disjunction: `Pr[¬eq ∨ ∃Q] ≤ Pr[¬eq] + Pr[∃Q]`.
  have hunion :
      eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) ≤
        eventProb (fun ω : 𝒮.Ω => ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω))) +
          eventProb (fun ω : 𝒮.Ω => ∃ Q ∈ L, 𝒮.subExplains Q ω) := by
    have h := eventProb_union3_le
      (Ω := 𝒮.Ω)
      (Bad := fun ω => ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω)
      (A := fun ω => ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)))
      (B := fun ω => ∃ Q ∈ L, 𝒮.subExplains Q ω)
      (C := fun _ => False)
      (fun ω hω => by rcases hω with h | h; exacts [Or.inl h, Or.inr (Or.inl h)])
    simpa using h
  -- The existential cover mass is at most the list sum of the per-candidate probabilities.
  have hexists :
      eventProb (fun ω : 𝒮.Ω => ∃ Q ∈ L, 𝒮.subExplains Q ω) ≤
        ∑ Q ∈ L, Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Q := by
    have hsub :=
      eventProb_exists_le_sum (Ω := 𝒮.Ω) (ι := {Q // Q ∈ L})
        (fun Q ω => 𝒮.subExplains (Q : MvPolynomial (Fin m) F) ω)
    have hev :
        eventProb (fun ω : 𝒮.Ω => ∃ Q : {Q // Q ∈ L}, 𝒮.subExplains (Q : _) ω) =
          eventProb (fun ω : 𝒮.Ω => ∃ Q ∈ L, 𝒮.subExplains Q ω) := by
      congr 1; funext ω; apply propext
      constructor
      · rintro ⟨⟨Q, hQ⟩, hE⟩; exact ⟨Q, hQ, hE⟩
      · rintro ⟨Q, hQ, hE⟩; exact ⟨⟨Q, hQ⟩, hE⟩
    rw [hev] at hsub
    refine hsub.trans (le_of_eq ?_)
    rw [← Finset.sum_attach L
        (fun Q => Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Q)]
    refine Finset.sum_congr rfl ?_
    rintro ⟨Q, hQ⟩ _
    exact hbridge Q hQ
  linarith [hcover.trans hunion, hexists]

set_option linter.unusedSectionVars false in
/--
**§6.2 cover mass from one heavy candidate.**

If a single candidate `Q* ∈ L` has *global* low-degree agreement probability
with the point oracle `a₀` at least `γmass·(1−level)+level`, then the
line-sampler cover-mass of `goodIndexedEvent` is at least `γmass`.

This is the §6.2 reverse-Markov threshold lift: the §5.3 unbiasedness
`E_sample[agreementHittingRate a₀ Q* ·] = lowDegreeAgreementProb a₀ Q*` plus the
§6.2 Markov bound `(lowDegreeAgreementProb − level)/(1−level) ≤
Pr_sample[level ≤ agreementHittingRate]` (`div_le_eventProb_level_le_agreementHittingRate`),
then monotonicity of `goodIndexedEvent` (one good candidate suffices). -/
theorem planeOracleEq5CoverMass_mass_of_heavyCandidate
    (a₀ : (Fin m → F) → F) (L : Finset (MvPolynomial (Fin m) F))
    (Qstar : MvPolynomial (Fin m) F) (hmem : Qstar ∈ L) {level γmass : ℝ}
    (hlevel_lt : level < 1)
    (hagree : γmass * (1 - level) + level ≤
        Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Qstar) :
    γmass ≤ eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
      ListSoundness.goodIndexedEvent L
        (fun Q sample => level ≤ agreementHittingRate (K := K) (F := F) a₀ Q sample)
        sample) := by
  have hrm := div_le_eventProb_level_le_agreementHittingRate (K := K) (F := F) a₀ Qstar hlevel_lt
  have hpos : 0 < 1 - level := by linarith
  have hge : γmass ≤
      (Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Qstar - level) / (1 - level) := by
    rw [le_div_iff₀ hpos]; nlinarith [hagree]
  refine le_trans (le_trans hge hrm) (eventProb_mono ?_)
  intro sample hsample
  exact ⟨Qstar, hmem, hsample⟩

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/--
**§6.2 averaging: a list-averaged bound gives one heavy candidate.**

Given the list-averaged global agreement lower bound

`(γmass·(1−level)+level)·|L| ≤ ∑_{Q∈L} lowDegreeAgreementProb a₀ Q`

(the paper's `E_a[Pr_x[X ∧ E]] ≥ γ²−2δ`, summed over the list-decoded candidates `Q₁,…,Q_t`)
for a nonempty list `L`, some candidate `Q* ∈ L` reaches the threshold `γmass·(1−level)+level`
(`Finset.exists_le_of_sum_le`).  This is the §6.2 step selecting an index `i` with
`Pr_x[Q_i = A] ≥ γ²−3δ`.  The hypothesis `hcover` (the paper's subspace cover) is not needed for
the conclusion.
-/
theorem exists_heavyExplainedCandidate_of_coveredSubspaceMass
    (𝒮 : SubspaceLDTSystem F m)
    (a₀ : (Fin m → F) → F) (L : Finset (MvPolynomial (Fin m) F))
    {δ level γmass : ℝ}
    (hL : L.Nonempty)
    (hcover : 1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
      ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω))
    (hEq5sum :
      (L.card : ℝ) * (γmass * (1 - level) + level) ≤
        ∑ Q ∈ L, Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Q) :
    ∃ Qstar ∈ L,
      γmass * (1 - level) + level ≤
        Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Qstar := by
  have hconst :
      (∑ _Q ∈ L, (γmass * (1 - level) + level)) ≤
        ∑ Q ∈ L, Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Q := by
    rw [Finset.sum_const, nsmul_eq_mul]; exact hEq5sum
  exact Finset.exists_le_of_sum_le hL hconst

/--
**§6.2 equation (5) cover mass.**

For a nonempty candidate list `L` with the list-averaged agreement bound `hEq5sum`, the
line-sampler cover mass of `goodIndexedEvent` (threshold `level ≤ agreementHittingRate a₀ Q ·`)
is at least `γmass`.  In the going-up step `a₀ = B ∘ s.point` and `level = γmass = δ − 2ε₀`.

The proof combines `exists_heavyExplainedCandidate_of_coveredSubspaceMass` (the §6.2 averaging
step) and `planeOracleEq5CoverMass_mass_of_heavyCandidate` (the §6.2 reverse-Markov threshold
lift).  The conclusion is the `hMass` hypothesis of `subspaceLDT_consolidation_of_sampler`. -/
theorem planeOracleEq5CoverMass_mass
    (𝒮 : SubspaceLDTSystem F m)
    (a₀ : (Fin m → F) → F)
    {δ level γmass : ℝ}
    (hlevel_lt : level < 1)
    (L : Finset (MvPolynomial (Fin m) F))
    (hL : L.Nonempty)
    (hcover : 1 - δ ≤ eventProb (fun ω : 𝒮.Ω =>
      ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω))
    (hEq5sum :
      (L.card : ℝ) * (γmass * (1 - level) + level) ≤
        ∑ Q ∈ L, Codes.ReedMuller.lowDegreeAgreementProb (K := F) (n := m) a₀ Q) :
    γmass ≤ eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
      ListSoundness.goodIndexedEvent L
        (fun Q sample => level ≤ agreementHittingRate (K := K) (F := F) a₀ Q sample)
        sample) := by
  obtain ⟨Qstar, hmem, hagree⟩ :=
    exists_heavyExplainedCandidate_of_coveredSubspaceMass
      𝒮 a₀ L (δ := δ) (level := level) (γmass := γmass) hL hcover hEq5sum
  exact planeOracleEq5CoverMass_mass_of_heavyCandidate (K := K) a₀ L Qstar hmem hlevel_lt hagree

end

end
end PCP.MRLowDegree
