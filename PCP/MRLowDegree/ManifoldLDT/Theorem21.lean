import PCP.MRLowDegree.ManifoldLDT.Plotkin

/-!
# Theorem 21 for the manifold sampler, with the `t₀ = 0` slice

Theorem 21 of Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*) concerns
the manifold low-degree test with the degenerate parameter `t₀ = 0` excluded.
`PCP.MRLowDegree.ManifoldLDT.Plotkin` builds the list-decoder certificate from an extraction
hypothesis for the sampler.  This file starts instead from an extraction hypothesis for the
acceptance event restricted to `t₀ ≠ 0`, and obtains a certificate for the unconditioned sampler;
the slice `t₀ = 0` has probability `1/|F|` and is absorbed into the linear error `δ` when
`1/|F| ≤ δ`.
-/

namespace PCP.MRLowDegree
namespace ReedMuller
open Codes.ReedMuller Codes Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}

/--
The list-decoder certificate of Theorem 21 for the unconditioned manifold sampler, from an
extraction hypothesis `E` for acceptance with `t₀ ≠ 0`.  Given a heavy list `H`, `0 < δ ≤ τ`,
`0 < ε ≤ C δ`, `d / |F| ≤ δ² / 4` and `1/|F| ≤ δ`, the list has at most `2 / δ` members and the
probability of acceptance outside the list is at most `(C + 1) δ`.  These are the consequences
used by Dinur–Harsha–Kindler (DHK).
-/
def manifoldLDTTheorem21CertificateOfNonzeroExtractionPlotkinDelta
    [Fintype F] [Fintype K] [DecidableEq F]
    {d : ℕ} {B : ManifoldAmbient F m → F} {A : ManifoldLDTOracle K F m}
    {δ C ε τ : ℝ}
    (E : LowDegreeExtraction (K := F) (Rand := ManifoldLDTSample K F m) (n := m)
      B manifoldQuery (fun R => manifoldLDTAccepts B A R ∧ R.1 ≠ 0) d τ)
    (H : LowDegreeHeavyList (K := F) (n := m) B d τ)
    (hδ_pos : 0 < δ)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4)
    (hzero : 1 / (Fintype.card F : ℝ) ≤ δ) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTSample K F m)
      {P : MvPolynomial (Fin m) F // P ∈ H.candidates} F :=
  H.toListDecoderCertificate manifoldQuery (manifoldLDTAccepts B A)
    outside_bound card_bound
where
  field_tau :
      (d : ℝ) / (Fintype.card F : ℝ) ≤ τ ^ (2 : ℕ) / 4 := by
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    have hδsq_le_tausq : δ ^ (2 : ℕ) ≤ τ ^ (2 : ℕ) :=
      pow_le_pow_left₀ hδ_nonneg hδ_le_tau 2
    have hdiv : δ ^ (2 : ℕ) / 4 ≤ τ ^ (2 : ℕ) / 4 :=
      div_le_div_of_nonneg_right hδsq_le_tausq (by norm_num)
    exact hfield_delta.trans hdiv
  card_budget : 2 / τ ≤ 2 / δ := by
    exact div_le_div_of_nonneg_left (by norm_num) hδ_pos hδ_le_tau
  card_bound : (H.candidates.card : ℝ) ≤ 2 / δ := by
    exact
      (H.card_le_two_div_tau (hδ_pos.trans_le hδ_le_tau) field_tau).trans
        card_budget
  nonzero_outside_bound :
      eventProb (fun R : ManifoldLDTSample K F m =>
        (manifoldLDTAccepts B A R ∧ R.1 ≠ 0) ∧
          outsideLowDegreeList manifoldQuery B H.candidates R) ≤ C * δ := by
    exact (E.outside_heavyList_prob_le H hε_pos).trans hε_budget
  outside_bound :
      eventProb (fun R : ManifoldLDTSample K F m =>
        manifoldLDTAccepts B A R ∧
          outsideLowDegreeList manifoldQuery B H.candidates R) ≤
        (C + 1) * δ := by
    let outsideEvent : ManifoldLDTSample K F m → Prop :=
      fun R =>
        manifoldLDTAccepts B A R ∧
          outsideLowDegreeList manifoldQuery B H.candidates R
    have hnonzero :
        eventProb (fun R : ManifoldLDTSample K F m =>
          outsideEvent R ∧ R.1 ≠ 0) ≤ C * δ := by
      have hsubset :
          ∀ R : ManifoldLDTSample K F m,
            outsideEvent R ∧ R.1 ≠ 0 →
              (manifoldLDTAccepts B A R ∧ R.1 ≠ 0) ∧
                outsideLowDegreeList manifoldQuery B H.candidates R := by
        intro R hR
        exact ⟨⟨hR.1.1, hR.2⟩, hR.1.2⟩
      exact (eventProb_mono hsubset).trans nonzero_outside_bound
    exact manifoldLDT_eventProb_le_linear_budget_of_nonzero_t0_bound
      (K := K) (F := F) (m := m) outsideEvent hnonzero hzero

end

end ReedMuller
end PCP.MRLowDegree
