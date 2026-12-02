import PCP.MRLowDegree.DimensionInduction.GoingUp.ListDecoding
import Codes.ListDecoding.LocalDecoding
import PCP.MRLowDegree.Theorem21.NonzeroLineVariance

/-!
# The going-up step with success-dependent densities

In the low degree test of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, a candidate that explains two sampled local views gives a lower bound on the
point-agreement density only on samples where those views also agree with the point oracle. This
file proves the finite list-decoding step of Section 8 with the density lower bound assumed only
on that success event
(`exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler_onSuccess`), and applies
it to the nonzero manifold sampler, where the subfield-line density is at least `1 / |F|` on
successful explained samples
(`exists_heavy_globalPolynomial_of_nonzeroBridge_pairCertificate_baseLine_mrTheorem21Budget`).
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability Codes PCP.MRLowDegree.ReedMuller

noncomputable section

variable {Core Point Hyper Candidate : Type*}

/--
The list-decoding step of MR Section 8 with the sampler bound of Corollary 5.6, where the
density lower bound `level ≤ density c sample` is assumed only on samples in the two-hyperplane
success event that `c` explains.

If the one-hyperplane success probability is at least `γ ≥ 0`, successful nonedge pairs lie in
`BadPoly`, the bad events have probabilities at most `βGeom` and `ζ`, each listed candidate's
density has variance at most `1 / H` around `global c`, `ε ≤ level − τ`, and
`(4 / δPair) · (1 / (H ε²)) < γ² − (δPair + βGeom + ζ)`, then some listed candidate `c` has
`τ ≤ global c`.

The proof bounds below by `γ² − (δPair + βGeom + ζ)` the probability that some listed candidate
explains a successful sample (`eventProb_actual_ge_sq_sub_two_bad_of_oneHyperplaneSuccess`),
passes to the density threshold, and applies `exists_heavy_candidate_of_mr_sampler_budget`.
-/
theorem exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler_onSuccess
    [Fintype Core] [Nonempty Core] [Fintype Point] [Nonempty Point]
    [Fintype Hyper] [Nonempty Hyper] [DecidableEq Candidate]
    (success : Core → Hyper → Point → Prop)
    (E : Hyper → Hyper → Prop)
    (pairExplains : Candidate → Hyper → Prop)
    {δPair : ℝ}
    (cert : HyperplanePairListCertificate E pairExplains δPair)
    (density : Candidate → (Core × Point) × (Hyper × Hyper) → ℝ)
    (global : Candidate → ℝ)
    (BadGeom BadPoly : (Core × Point) × (Hyper × Hyper) → Prop)
    {level τ ε γ βGeom ζ H : ℝ}
    (hε_pos : 0 < ε) (hδPair_pos : 0 < δPair) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_success_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (Hyper × Hyper)),
        twoHyperplaneSuccessEvent success sample →
          pairSampleExplains (Core := Core) (Point := Point) pairExplains c sample →
            level ≤ density c sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (Hyper × Hyper),
        twoHyperplaneSuccessEvent success sample →
          ¬ E sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hvar :
      ∀ c : Candidate, c ∈ cert.candidates →
        Probability.avg (fun sample : (Core × Point) × (Hyper × Hyper) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  classical
  let PairExplains :
      Candidate → (Core × Point) × (Hyper × Hyper) → Prop :=
    pairSampleExplains (Core := Core) (Point := Point) pairExplains
  let PairExplainsOnSuccess :
      Candidate → (Core × Point) × (Hyper × Hyper) → Prop :=
    fun c sample => twoHyperplaneSuccessEvent success sample ∧ PairExplains c sample
  let BadCertOrGeom : (Core × Point) × (Hyper × Hyper) → Prop :=
    fun sample =>
      pairSampleUnexplained
        (Core := Core) (Point := Point) E pairExplains cert.candidates sample ∨
        BadGeom sample
  have hBadCert :
      eventProb (pairSampleUnexplained
        (Core := Core) (Point := Point) E pairExplains cert.candidates) ≤ δPair :=
    eventProb_pairSampleUnexplained_le
      (Core := Core) (Point := Point) E pairExplains cert.candidates
      cert.edge_unexplained_bound
  have hBadCertOrGeom : eventProb BadCertOrGeom ≤ δPair + βGeom := by
    have hor := eventProb_or_le
      (fun sample : (Core × Point) × (Hyper × Hyper) =>
        pairSampleUnexplained
          (Core := Core) (Point := Point) E pairExplains cert.candidates sample)
      BadGeom
    dsimp [BadCertOrGeom] at hor ⊢
    linarith
  have hMassPair :
      γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ) ≤
        eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
          ListSoundness.goodIndexedEvent cert.candidates PairExplainsOnSuccess sample) := by
    have hMass :
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ) ≤
          eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
            ListSoundness.goodIndexedEvent cert.candidates PairExplainsOnSuccess sample) :=
      eventProb_actual_ge_sq_sub_two_bad_of_oneHyperplaneSuccess
        success
        (fun sample : (Core × Point) × (Hyper × Hyper) =>
          ListSoundness.goodIndexedEvent cert.candidates PairExplainsOnSuccess sample)
        BadCertOrGeom BadPoly hγ_nonneg hγ ?_ hBadCertOrGeom hBadPoly
    · exact hMass
    · intro sample hsuccess
      by_cases hE : E sample.2.1 sample.2.2
      · by_cases hex :
          ∃ c : Candidate,
            c ∈ cert.candidates ∧
              pairExplains c sample.2.1 ∧ pairExplains c sample.2.2
        · rcases hex with ⟨c, hc, hcPair⟩
          exact Or.inl ⟨c, hc, hsuccess, hcPair⟩
        · exact Or.inr (Or.inl (Or.inl ⟨hE, hex⟩))
      · exact Or.inr (Or.inr (hnonedge_bad sample hsuccess hE))
  have hMassLevel :
      γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ) ≤
        eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
          ListSoundness.goodIndexedEvent cert.candidates
            (fun c sample => level ≤ density c sample) sample) := by
    calc
      γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ)
          ≤ eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
              ListSoundness.goodIndexedEvent cert.candidates PairExplainsOnSuccess sample) :=
            hMassPair
      _ ≤ eventProb (fun sample : (Core × Point) × (Hyper × Hyper) =>
              ListSoundness.goodIndexedEvent cert.candidates
                (fun c sample => level ≤ density c sample) sample) := by
            apply eventProb_mono
            intro sample hsample
            rcases hsample with ⟨c, hc, hsuccess, hcx⟩
            exact ⟨c, hc, hExplains_success_le_density c sample hsuccess hcx⟩
  exact exists_heavy_candidate_of_mr_sampler_budget
    (Ω := (Core × Point) × (Hyper × Hyper)) (ι := Candidate)
    cert.candidates density global
    (level := level) (τ := τ) (ε := ε)
    (γ := γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (δ := δPair) (H := H)
    hε_pos hδPair_pos hH_pos hε_le cert.card_bound hMassLevel hBudget hvar

section SubfieldLineLower

variable {K F : Type*} [Field K] [Field F] [Fintype F] [Algebra K F]

/--
A subfield-line event density is at least one point of mass when the event
holds at the base point of the line.
-/
theorem subfieldLineEventDensity_ge_inv_card_of_base
    {m : ℕ} (E : (Fin m → F) → Prop) (y : Fin m → K) (x : Fin m → F)
    (hx : E x) :
    1 / (Fintype.card F : ℝ) ≤
      subfieldLineEventDensity (K := K) (F := F) E (y, x) := by
  classical
  unfold subfieldLineEventDensity Probability.avg
  have hzero :
      Agreement.propIndicator
          (E (x + subfieldLineMap (K := K) (F := F) m y 0)) = 1 := by
    simp [hx, Agreement.propIndicator]
  have hsum_ge :
      (1 : ℝ) ≤
        ∑ t : F,
          Agreement.propIndicator
            (E (x + subfieldLineMap (K := K) (F := F) m y t)) := by
    let f : F → ℝ := fun t : F =>
      Agreement.propIndicator
        (E (x + subfieldLineMap (K := K) (F := F) m y t))
    have hf_nonneg : ∀ t : F, t ∈ (Finset.univ : Finset F) → 0 ≤ f t := by
      intro t _ht
      by_cases ht : E (x + subfieldLineMap (K := K) (F := F) m y t)
      · simp [f, Agreement.propIndicator, ht]
      · simp [f, Agreement.propIndicator, ht]
    have hsingle : f (0 : F) ≤ ∑ t : F, f t :=
      Finset.single_le_sum hf_nonneg (Finset.mem_univ (0 : F))
    calc
      (1 : ℝ)
          = Agreement.propIndicator
              (E (x + subfieldLineMap (K := K) (F := F) m y 0)) := hzero.symm
      _ ≤ ∑ t : F,
            Agreement.propIndicator
              (E (x + subfieldLineMap (K := K) (F := F) m y t)) := by
          simpa [f] using hsingle
  have hcard_nonneg : 0 ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  calc
    1 / (Fintype.card F : ℝ)
        ≤ (∑ t : F,
            Agreement.propIndicator
              (E (x + subfieldLineMap (K := K) (F := F) m y t))) /
            (Fintype.card F : ℝ) :=
          div_le_div_of_nonneg_right hsum_ge hcard_nonneg
    _ = (∑ t : F,
            Agreement.propIndicator
              (E (x + subfieldLineMap (K := K) (F := F) m y t))) /
          (Fintype.card F : ℝ) := rfl

/--
If a pair sample of the nonzero manifold sampler is in the success event and the global
polynomial `P` explains its first local view, then the subfield-line density of agreement of `B`
with `P` through the query point is at least `1 / |F|` (the line's base point agrees).
-/
theorem manifoldNonzeroBridgeSubfieldLineDensity_ge_inv_card_of_success_of_pairExplains
    {m d₀ : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F)
    (sample : ManifoldNonzeroBridgePairSample K F m)
    (hsuccess :
      twoHyperplaneSuccessEvent
        (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A) sample)
    (hexplains :
      pairSampleExplains
        (Core := ManifoldNonzeroCore F)
        (Point := ManifoldAmbient F m)
        (manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A)
        P sample) :
    1 / (Fintype.card F : ℝ) ≤
      manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P sample := by
  let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
  have hbase : E sample.1.2 := by
    exact hsuccess.1.symm.trans (hexplains.1 sample.1.1 sample.1.2)
  simpa [E, manifoldNonzeroBridgeSubfieldLineDensity] using
    subfieldLineEventDensity_ge_inv_card_of_base
      (K := K) (F := F)
      E sample.2.1.1 sample.1.2 hbase

/--
The list-decoding step for the nonzero manifold sampler: under the hypotheses of
`exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler_onSuccess` with density
threshold `1 / |F|`, `ε ≤ 1 / |F| − τ`, `mrTheorem21DeltaLowerBound K F m d₀ ≤ δ` and
`(4 / δPair) · (2δ / ε²) < γ² − (δPair + βGeom + ζ)`, some listed polynomial `P` has global
agreement density `τ ≤ manifoldNonzeroBridgeGlobalDensity B P`.

The variance bound is the subfield-line bound `1 / |K|`, and the condition on `δ` is used to
bound `1 / (|K| ε²)` by `2δ / ε²`.
-/
theorem exists_heavy_globalPolynomial_of_nonzeroBridge_pairCertificate_baseLine_mrTheorem21Budget
    [Fintype K] [DecidableEq F] [Fintype Fˣ]
    [DecidableEq (MvPolynomial (Fin m) F)]
    {m d₀ : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (Erel : ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m → Prop)
    {δPair : ℝ}
    (cert : HyperplanePairListCertificate Erel
      (manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A) δPair)
    (BadGeom BadPoly : ManifoldNonzeroBridgePairSample K F m → Prop)
    {τ ε γ βGeom ζ δ : ℝ}
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ)
    (hε_pos : 0 < ε)
    (hδPair_pos : 0 < δPair)
    (hε_le : ε ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ :
      γ ≤ eventProb (oneHyperplaneSuccessEvent
        (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A)))
    (hnonedge_bad :
      ∀ sample : ManifoldNonzeroBridgePairSample K F m,
        twoHyperplaneSuccessEvent
            (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A) sample →
          ¬ Erel sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hBudget :
      (4 / δPair) * (2 * δ / ε ^ (2 : ℕ)) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ)) :
    ∃ P : MvPolynomial (Fin m) F,
      P ∈ cert.candidates ∧
        τ ≤ manifoldNonzeroBridgeGlobalDensity (F := F) B P := by
  have hH_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hrawBudget :
      (4 / δPair) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ) := by
    have hbudget_le :=
      subfieldLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
        (K := K) (F := F) (m := m) (d := d₀)
        hm hδ_bound hε_pos
    have hfactor_nonneg : 0 ≤ 4 / δPair := by
      positivity
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hbudget_le hfactor_nonneg) hBudget
  exact
    exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler_onSuccess
      (Core := ManifoldNonzeroCore F)
      (Point := ManifoldAmbient F m)
      (Hyper := ManifoldNonzeroHyper K m)
      (Candidate := MvPolynomial (Fin m) F)
      (success := manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A)
      (E := Erel)
      (pairExplains :=
        manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A)
      (cert := cert)
      (density := fun P sample =>
        manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P sample)
      (global := fun P => manifoldNonzeroBridgeGlobalDensity (F := F) B P)
      (BadGeom := BadGeom) (BadPoly := BadPoly)
      (level := 1 / (Fintype.card F : ℝ))
      hε_pos hδPair_pos hH_pos hε_le hγ_nonneg hγ
      (by
        intro P sample hsuccess hexplains
        exact
          manifoldNonzeroBridgeSubfieldLineDensity_ge_inv_card_of_success_of_pairExplains
            (K := K) (F := F) (m := m) B A P sample hsuccess hexplains)
      hnonedge_bad hBadGeom hBadPoly hrawBudget
      (by
        intro P _hP
        exact manifoldNonzeroBridgeSubfieldLineDensity_variance_le_inv_card
          (K := K) (F := F) (m := m) B P)

end SubfieldLineLower

end

end
end PCP.MRLowDegree
