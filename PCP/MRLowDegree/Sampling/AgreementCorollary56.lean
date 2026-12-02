import PCP.MRLowDegree.Section5.LineEventVariance
import Codes.ReedMuller.LowDegreeAgreement
import Codes.ListDecoding.Soundness
import PCP.MRLowDegree.Section6.Consolidation.Sampler

/-!
# Corollary 5.6 of Moshkovitz–Raz, instantiated for the low-degree-agreement set

This file instantiates the abstract Corollary 5.6 line-sampler theorem of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*
(`PCP.MRLowDegree.subfieldLineEventDensity_deviation_le_eventProb_div_card_mul`), at the
low-degree-agreement event

  `A_Q = { x : Fin m → F | B x = MvPolynomial.eval x Q }`

for a point prover `B : (Fin m → F) → F` and a polynomial `Q : MvPolynomial (Fin m) F`.

* The global density of `A_Q` is `lowDegreeAgreementProb B Q`.
* The per-sample density `agreementHittingRate B Q s` is the fraction of points of the sampled
  `F`-line that lie in `A_Q`, defined through `subfieldLineEventDensity`.
* The variance bound used in Chebyshev's inequality is proved from the Fourier (Parseval)
  energy of `A_Q`, which equals `lowDegreeAgreementProb B Q`, via
  `subfieldLineEventDensity_variance_le_eventProb_div_card`.

## Main results

* `lowDegreeAgreement_sampling_deviation_le`: Corollary 5.6 for the agreement set on the
  subfield-direction line sampler, and its normalized form
  `lowDegreeAgreement_sampling_deviation_le_inv`.
* `agreementHittingRate_concentration_ge`: the one-sided form used in Section 8.2.
* `eventProb_goodIndexedEvent_ge_of_mem_heavy`: a heavy candidate in a list gives the cover
  mass needed by `exists_heavy_candidate_of_mr_sampler_budget`.
* `lemma83_consolidation_of_coverMass`: the consolidation step of Lemma 8.3 with a generic
  output threshold.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open Probability Codes.ReedMuller Codes

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

/--
The low-degree-agreement event at a point: `B x = Q(x)`.  This is exactly the
event whose density is `lowDegreeAgreementProb B Q`.
-/
def lowDegreeAgreementEvent {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) : (Fin m → F) → Prop :=
  fun x : Fin m → F => B x = MvPolynomial.eval x Q

/--
The agreement hitting rate of `A_Q` on the sampled `F`-line: the fraction
of points `z + t · y` (over `t : F`) at which the prover `B` agrees with `Q`.
This is the per-sample density of Corollary 5.6 for the event `A_Q`.
-/
def agreementHittingRate {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F)
    (sample : (Fin m → K) × (Fin m → F)) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F)
    (lowDegreeAgreementEvent (F := F) B Q) sample

omit [DecidableEq F] in
/--
The global density of the agreement event is the point-agreement probability
`lowDegreeAgreementProb B Q` (by unfolding the definitions).
-/
theorem eventProb_lowDegreeAgreementEvent_eq {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) :
    eventProb (lowDegreeAgreementEvent (F := F) B Q) =
      lowDegreeAgreementProb (K := F) (n := m) B Q := by
  rfl

/--
**Corollary 5.6 of the paper, instantiated for the low-degree-agreement set.**

For a point prover `B`, a polynomial `Q`, and a deviation `ε > 0`, the
probability that a random subfield-direction `F`-line has agreement hitting rate
deviating from `lowDegreeAgreementProb B Q` by at least `ε` is at most

  `lowDegreeAgreementProb B Q / (|K| · ε²)`.

The variance used in the Chebyshev step is proved from the Fourier (Parseval)
energy of `A_Q`, which is `lowDegreeAgreementProb B Q`.
-/
theorem lowDegreeAgreement_sampling_deviation_le {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun sample : (Fin m → K) × (Fin m → F) =>
          ε ≤ |agreementHittingRate (K := K) (F := F) B Q sample -
                lowDegreeAgreementProb (K := F) (n := m) B Q|) ≤
      lowDegreeAgreementProb (K := F) (n := m) B Q /
        ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have h :=
    subfieldLineEventDensity_deviation_le_eventProb_div_card_mul
      (K := K) (F := F) (m := m) (lowDegreeAgreementEvent (F := F) B Q) hε_pos
  rw [eventProb_lowDegreeAgreementEvent_eq] at h
  exact h

/--
The variance bound underlying Corollary 5.6, in agreement form: the second
moment of the agreement-hitting-rate deviation is at most
`lowDegreeAgreementProb B Q / |K|`.  Proved from `A_Q`'s Fourier energy.
-/
theorem agreementHittingRate_variance_le {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) :
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          (agreementHittingRate (K := K) (F := F) B Q sample -
            lowDegreeAgreementProb (K := F) (n := m) B Q) ^ (2 : ℕ)) ≤
      lowDegreeAgreementProb (K := F) (n := m) B Q / (Fintype.card K : ℝ) := by
  have h :=
    subfieldLineEventDensity_variance_le_eventProb_div_card
      (K := K) (F := F) (m := m) (lowDegreeAgreementEvent (F := F) B Q)
  rw [eventProb_lowDegreeAgreementEvent_eq] at h
  exact h

/--
Normalized variance bound for the agreement hitting rate: its second moment around
`lowDegreeAgreementProb B Q` is at most `1 / |K|`.

This is the Corollary 5.6 variance input to Lemma 6.3 and to the construction of `Ã` in
Lemma 8.2 of Moshkovitz–Raz; it follows from `agreementHittingRate_variance_le` and
`lowDegreeAgreementProb B Q ≤ 1`.
-/
theorem agreementHittingRate_variance_le_inv_card {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) :
    Probability.avg
        (fun sample : (Fin m → K) × (Fin m → F) =>
          (agreementHittingRate (K := K) (F := F) B Q sample -
            lowDegreeAgreementProb (K := F) (n := m) B Q) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  have hvar :=
    agreementHittingRate_variance_le (K := K) (F := F) (m := m) B Q
  have hprob :
      lowDegreeAgreementProb (K := F) (n := m) B Q ≤ 1 := by
    exact eventProb_le_one _
  exact hvar.trans (div_le_div_of_nonneg_right hprob (by positivity))

/--
Normalized Corollary 5.6 for the agreement set: since `lowDegreeAgreementProb`
is a probability (`≤ 1`), the deviation probability is at most `1 / (|K| ε²)`.
-/
theorem lowDegreeAgreement_sampling_deviation_le_inv {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun sample : (Fin m → K) × (Fin m → F) =>
          ε ≤ |agreementHittingRate (K := K) (F := F) B Q sample -
                lowDegreeAgreementProb (K := F) (n := m) B Q|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) := by
  have h :=
    subfieldLineEventDensity_deviation_le_inv_card_mul
      (K := K) (F := F) (m := m) (lowDegreeAgreementEvent (F := F) B Q) hε_pos
  -- The event is the agreement-hitting-rate deviation event,
  -- and `eventProb A_Q = lowDegreeAgreementProb B Q`
  rw [show (fun sample : (Fin m → K) × (Fin m → F) =>
        ε ≤ |agreementHittingRate (K := K) (F := F) B Q sample -
              lowDegreeAgreementProb (K := F) (n := m) B Q|) =
      (fun sample : (Fin m → K) × (Fin m → F) =>
        ε ≤ |subfieldLineEventDensity (K := K) (F := F)
              (lowDegreeAgreementEvent (F := F) B Q) sample -
              eventProb (lowDegreeAgreementEvent (F := F) B Q)|) from by
    funext sample
    rw [eventProb_lowDegreeAgreementEvent_eq]
    rfl]
  exact h

/--
**One-sided Corollary 5.6 concentration (Section 8.2).**

For `ε > 0`, the agreement hitting rate of `Q` against `B` on a random subfield-direction
`F`-line is at least `μ − ε`, where `μ := lowDegreeAgreementProb B Q`, except on a fraction at
most `μ/(|K| ε²)` of the lines:

  `1 − μ/(|K|ε²) ≤ Pr_line[ agreementHittingRate B Q ≥ μ − ε ]`.

This is the sampling step of Section 8.2 of the paper: a `Q` with large global agreement has
large agreement on most subfield lines. It follows from the two-sided deviation bound
`lowDegreeAgreement_sampling_deviation_le` by taking complements. -/
theorem agreementHittingRate_concentration_ge {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) {ε : ℝ}
    (hε_pos : 0 < ε) :
    1 - lowDegreeAgreementProb (K := F) (n := m) B Q /
        ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) ≤
      eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        lowDegreeAgreementProb (K := F) (n := m) B Q - ε ≤
          agreementHittingRate (K := K) (F := F) B Q sample) := by
  classical
  have hdev :=
    lowDegreeAgreement_sampling_deviation_le (K := K) (F := F) (m := m) B Q hε_pos
  set μ := lowDegreeAgreementProb (K := F) (n := m) B Q with hμ
  -- The "bad" line event (below the level) is contained in the deviation event.
  have hmono :
      eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
          ¬ (μ - ε ≤ agreementHittingRate (K := K) (F := F) B Q sample)) ≤
        eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
          ε ≤ |agreementHittingRate (K := K) (F := F) B Q sample - μ|) := by
    apply eventProb_mono
    intro sample hbad
    rw [not_le] at hbad
    rw [le_abs]
    exact Or.inr (by linarith)
  -- The good event is the complement of the bad event.
  have hcompl :=
    eventProb_not_eq_one_sub (fun sample : (Fin m → K) × (Fin m → F) =>
      μ - ε ≤ agreementHittingRate (K := K) (F := F) B Q sample)
  linarith [hdev, hmono, hcompl]

/--
**Cover mass from a heavy candidate.**

If `Q ∈ L` and `level ≤ μ − ε` with `μ := lowDegreeAgreementProb B Q` and `ε > 0`, then the
event `goodIndexedEvent L (level ≤ agreementHittingRate ·)` (some candidate of `L` has hitting
rate at least `level` on the line) has probability at least `1 − μ/(|K|ε²)`. The proof applies
`agreementHittingRate_concentration_ge`, with `Q` itself the witness on every line where its
hitting rate is at least `μ − ε`. This supplies the `hMass` hypothesis of
`exists_heavy_candidate_of_mr_sampler_budget` when the list contains such a candidate. -/
theorem eventProb_goodIndexedEvent_ge_of_mem_heavy {m : ℕ}
    (B : (Fin m → F) → F) (L : Finset (MvPolynomial (Fin m) F))
    {Q : MvPolynomial (Fin m) F} (hQ : Q ∈ L) {level ε : ℝ} (hε_pos : 0 < ε)
    (hheavy : level ≤ lowDegreeAgreementProb (K := F) (n := m) B Q - ε) :
    1 - lowDegreeAgreementProb (K := F) (n := m) B Q /
        ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) ≤
      eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        ListSoundness.goodIndexedEvent L
          (fun Q' sample => level ≤ agreementHittingRate (K := K) (F := F) B Q' sample)
          sample) := by
  refine le_trans
    (agreementHittingRate_concentration_ge (K := K) (F := F) B Q hε_pos) ?_
  apply eventProb_mono
  intro sample hsample
  exact ⟨Q, hQ, le_trans hheavy hsample⟩

/--
**Consolidation step of Lemma 8.3, with a generic output threshold `τ`.**

Let `Good` be a list of indices with `|Good| ≤ 4/δ'` (`δ' > 0`), let `0 < ε ≤ level − τ`, and
suppose the cover mass
`M ≤ Pr_line[∃ i ∈ Good, agreementHittingRate B (Qlist i) ≥ level]` exceeds
`(4/δ') · 1/(|K| ε²)`. Then some `i ∈ Good` has global agreement
`τ ≤ lowDegreeAgreementProb B (Qlist i)`.

This is the consolidation of Lemma 8.3 (via Lemma 6.3) of Moshkovitz–Raz. Unlike
`lemma82_engine`, which fixes the quadratic output `τ = γ² − 3δ` of Lemma 8.2, the threshold
`τ` is arbitrary; the linear output `γ − 2θ₀` of Lemma 8.3 is obtained with
`level = τ + ε`. The proof applies `exists_heavy_candidate_of_mr_sampler_budget` with the
variance bound `agreementHittingRate_variance_le_inv_card`. In the paper the cover mass comes
from the distributional-oracle cover of Section 6.2. -/
theorem lemma83_consolidation_of_coverMass {m : ℕ} {ι : Type*} [DecidableEq ι]
    (B : (Fin m → F) → F) (Qlist : ι → MvPolynomial (Fin m) F) (Good : Finset ι)
    {M level τ ε δ' : ℝ}
    (hε_pos : 0 < ε) (hδ'_pos : 0 < δ') (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ')
    (hcoverMass :
      M ≤ eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        ListSoundness.goodIndexedEvent Good
          (fun i sample =>
            level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
          sample))
    (hBudget :
      (4 / δ') * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) < M) :
    ∃ i : ι, i ∈ Good ∧
      τ ≤ lowDegreeAgreementProb (K := F) (n := m) B (Qlist i) := by
  exact exists_heavy_candidate_of_mr_sampler_budget
    (Ω := (Fin m → K) × (Fin m → F)) (ι := ι)
    Good (fun i sample => agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    (fun i => lowDegreeAgreementProb (K := F) (n := m) B (Qlist i))
    (level := level) (τ := τ) (ε := ε) (γ := M) (δ := δ') (H := (Fintype.card K : ℝ))
    hε_pos hδ'_pos (by exact_mod_cast Fintype.card_pos) hε_le hCard hcoverMass hBudget
    (fun i _ => agreementHittingRate_variance_le_inv_card (K := K) (F := F) B (Qlist i))

end

end
end PCP.MRLowDegree
