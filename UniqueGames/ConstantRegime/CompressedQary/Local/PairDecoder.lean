import UniqueGames.ConstantRegime.CompressedQary.Quotient.CompatibleEdgeMass

/-!
# UniqueGames.ConstantRegime.CompressedQary.Local.PairDecoder

Abstract finite local decoder interfaces for the compressed quotient route.

This file records the corrected local layer: endpoint-list mass alone does not imply a
compatible pair, so compatible-pair decoding must be an explicit local hypothesis.  From that
hypothesis, the downstream averaged compatible-mass inequalities are purely finite algebra.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Endpoint hits do not imply a simultaneous compatible pair. -/
theorem twoPoint_endpointHit_not_implies_compatiblePair :
    let θ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let L0 : Finset (Fin 2) := {0}
    let L1 : Finset (Fin 2) := {1}
    (∃ a : Fin 2, a ∈ L0 ∨ θ a ∈ L1) ∧
      ¬ (∃ a : Fin 2, a ∈ L0 ∧ θ a ∈ L1) := by
  dsimp
  constructor
  · exact ⟨0, by simp⟩
  · intro h
    rcases h with ⟨a, ha0, ha1⟩
    fin_cases a <;> simp at ha0 ha1

/--
Endpoint-list mass alone cannot be used as a compatible-pair decoder.  This packages the
two-point counterexample in an existential form so downstream files can reference the obstruction
without depending on the concrete witness.
-/
theorem endpointDecodeMass_not_implies_compatiblePair :
    ∃ A : Type, ∃ _ : Fintype A, ∃ _ : DecidableEq A,
      ∃ θ : Equiv.Perm A, ∃ L0 L1 : Finset A,
        (∃ a : A, a ∈ L0 ∨ θ a ∈ L1) ∧
          ¬ (∃ a : A, a ∈ L0 ∧ θ a ∈ L1) := by
  refine ⟨Fin 2, inferInstance, inferInstance, Equiv.refl (Fin 2), {0}, {1}, ?_⟩
  exact twoPoint_endpointHit_not_implies_compatiblePair

/-- Local pair-list decoder interface: a table has a bounded list of candidate labels. -/
structure SmallLocalPairListDecoder
    (A Table Edge : Type*) [Fintype A] [DecidableEq A] where
  M : ℕ
  M_pos : 0 < M
  tau : ℝ
  tau_nonneg : 0 ≤ tau
  tau_lt_one : tau < 1
  decode : Table → Finset A
  decode_card : ∀ t, (decode t).card ≤ M
  theta : Edge → Equiv.Perm A
  localValue : Edge → Table → Table → ℝ
  localValue_nonneg : ∀ e t0 t1, 0 ≤ localValue e t0 t1
  localValue_le_one : ∀ e t0 t1, localValue e t0 t1 ≤ 1
  sound :
    ∀ e t0 t1,
      localValue e t0 t1 ≤
        tau + (1 - tau) *
          (if ∃ a ∈ decode t0, theta e a ∈ decode t1 then (1 : ℝ) else 0)

namespace SmallLocalPairListDecoder

variable {A Table Edge Patch : Type*} [Fintype A] [DecidableEq A]

/--
Universal exact pair-list decoder: every table decodes to the full local label space.

This is always valid for nonempty finite label spaces when local values lie in `[0, 1]`.  It is
weak, but useful as a sanity-check instance of the pair-list decoder interface.
-/
def allLabels [Nonempty A]
    (theta : Edge → Equiv.Perm A)
    (localValue : Edge → Table → Table → ℝ)
    (hlocal_nonneg : ∀ e t0 t1, 0 ≤ localValue e t0 t1)
    (hlocal_le_one : ∀ e t0 t1, localValue e t0 t1 ≤ 1) :
    SmallLocalPairListDecoder A Table Edge where
  M := Fintype.card A
  M_pos := Fintype.card_pos_iff.mpr inferInstance
  tau := 0
  tau_nonneg := by norm_num
  tau_lt_one := by norm_num
  decode := fun _ => Finset.univ
  decode_card := by
    intro t
    simp
  theta := theta
  localValue := localValue
  localValue_nonneg := hlocal_nonneg
  localValue_le_one := hlocal_le_one
  sound := by
    intro e t0 t1
    simp [hlocal_le_one e t0 t1]

set_option linter.unusedSectionVars false in
/--
Thresholded score lists have size at most the ceiling of the total mass divided by the threshold.
-/
lemma thresholdDecode_card_le_of_mass_bound
    (score : Table → A → ℝ) {C κ : ℝ}
    (hscore_nonneg : ∀ t a, 0 ≤ score t a)
    (hmass : ∀ t, (∑ a : A, score t a) ≤ C)
    (hκ_pos : 0 < κ) (t : Table) :
    (((Finset.univ : Finset A).filter fun a : A => κ ≤ score t a).card : ℝ) ≤
      Nat.ceil (C / κ) := by
  classical
  let decode : Finset A := (Finset.univ : Finset A).filter fun a : A => κ ≤ score t a
  have hsum_decode_lower : (decode.card : ℝ) * κ ≤ ∑ a ∈ decode, score t a := by
    calc
      (decode.card : ℝ) * κ = ∑ a ∈ decode, κ := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ decode, score t a := by
          apply Finset.sum_le_sum
          intro a ha
          exact (Finset.mem_filter.mp ha).2
  have hsum_decode_le_all : ∑ a ∈ decode, score t a ≤ ∑ a : A, score t a := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by intro a _ha; exact Finset.mem_univ a)
      (by intro a _ha_univ _ha_not; exact hscore_nonneg t a)
  have hcard_le_div : (decode.card : ℝ) ≤ C / κ := by
    rw [le_div_iff₀ hκ_pos]
    nlinarith [hsum_decode_lower, hsum_decode_le_all, hmass t]
  exact le_trans hcard_le_div (Nat.le_ceil _)

set_option linter.unusedSectionVars false in
/--
If no threshold-compatible pair exists, then transported score overlap is small.  This is the
finite algebraic core behind the overlap-to-pair-list decoder reduction.
-/
lemma overlap_sum_le_two_mul_mass_mul_threshold_of_no_compatible
    (theta : Edge → Equiv.Perm A)
    (score : Table → A → ℝ)
    {C κ : ℝ}
    (hscore_nonneg : ∀ t a, 0 ≤ score t a)
    (hmass : ∀ t, (∑ a : A, score t a) ≤ C)
    (hκ_pos : 0 < κ)
    (e : Edge) (t0 t1 : Table)
    (hno :
      ¬ ∃ a ∈ ((Finset.univ : Finset A).filter fun a : A => κ ≤ score t0 a),
          theta e a ∈ ((Finset.univ : Finset A).filter fun a : A => κ ≤ score t1 a)) :
    (∑ a : A, score t0 a * score t1 (theta e a)) ≤ 2 * C * κ := by
  classical
  have hpoint : ∀ a : A,
      score t0 a * score t1 (theta e a) ≤
        κ * score t1 (theta e a) + κ * score t0 a := by
    intro a
    have hs0 : 0 ≤ score t0 a := hscore_nonneg t0 a
    have hs1 : 0 ≤ score t1 (theta e a) := hscore_nonneg t1 (theta e a)
    by_cases h0 : κ ≤ score t0 a
    · have h1not : ¬ κ ≤ score t1 (theta e a) := by
        intro h1
        exact hno ⟨a, by simp [h0], by simp [h1]⟩
      have hs1le : score t1 (theta e a) ≤ κ := le_of_not_ge h1not
      have hprod_le : score t0 a * score t1 (theta e a) ≤ score t0 a * κ :=
        mul_le_mul_of_nonneg_left hs1le hs0
      have hextra : 0 ≤ κ * score t1 (theta e a) := by
        exact mul_nonneg (le_of_lt hκ_pos) hs1
      nlinarith
    · have hs0le : score t0 a ≤ κ := le_of_not_ge h0
      have hprod_le : score t0 a * score t1 (theta e a) ≤ κ * score t1 (theta e a) :=
        mul_le_mul_of_nonneg_right hs0le hs1
      have hextra : 0 ≤ κ * score t0 a := by
        exact mul_nonneg (le_of_lt hκ_pos) hs0
      nlinarith
  have hsum_point :
      (∑ a : A, score t0 a * score t1 (theta e a)) ≤
        ∑ a : A, (κ * score t1 (theta e a) + κ * score t0 a) := by
    exact Finset.sum_le_sum (fun a _ha => hpoint a)
  have hsum_rewrite :
      (∑ a : A, (κ * score t1 (theta e a) + κ * score t0 a)) =
        κ * (∑ a : A, score t1 (theta e a)) +
          κ * (∑ a : A, score t0 a) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hperm :
      (∑ a : A, score t1 (theta e a)) = ∑ a : A, score t1 a := by
    simpa using (Equiv.sum_comp (theta e) (fun a => score t1 a))
  have hoverlap :
      (∑ a : A, score t0 a * score t1 (theta e a)) ≤
        κ * (∑ a : A, score t1 a) + κ * (∑ a : A, score t0 a) := by
    calc
      (∑ a : A, score t0 a * score t1 (theta e a)) ≤
          ∑ a : A, (κ * score t1 (theta e a) + κ * score t0 a) := hsum_point
      _ = κ * (∑ a : A, score t1 a) + κ * (∑ a : A, score t0 a) := by
          rw [hsum_rewrite, hperm]
  nlinarith [hoverlap, hmass t0, hmass t1, le_of_lt hκ_pos]

/--
An overlap-controlled local acceptance theorem gives a simultaneous pair-list decoder by
thresholding the endpoint scores.
-/
def ofOverlapBound
    (theta : Edge → Equiv.Perm A)
    (localValue : Edge → Table → Table → ℝ)
    (score : Table → A → ℝ)
    {C τ0 Λ κ : ℝ}
    (hscore_nonneg : ∀ t a, 0 ≤ score t a)
    (hmass : ∀ t, (∑ a : A, score t a) ≤ C)
    (hlocal_nonneg : ∀ e t0 t1, 0 ≤ localValue e t0 t1)
    (hlocal_le_one : ∀ e t0 t1, localValue e t0 t1 ≤ 1)
    (hoverlap :
      ∀ e t0 t1,
        localValue e t0 t1 ≤
          τ0 + Λ * (∑ a : A, score t0 a * score t1 (theta e a)))
    (hτ_nonneg : 0 ≤ τ0 + 2 * Λ * C * κ)
    (hτ_lt_one : τ0 + 2 * Λ * C * κ < 1)
    (hκ_pos : 0 < κ)
    (hΛ_nonneg : 0 ≤ Λ) :
    SmallLocalPairListDecoder A Table Edge where
  M := Nat.ceil (C / κ) + 1
  M_pos := Nat.succ_pos _
  tau := τ0 + 2 * Λ * C * κ
  tau_nonneg := hτ_nonneg
  tau_lt_one := hτ_lt_one
  decode := fun t => (Finset.univ : Finset A).filter fun a : A => κ ≤ score t a
  decode_card := by
    intro t
    have hcard_real :=
      thresholdDecode_card_le_of_mass_bound score hscore_nonneg hmass hκ_pos t
    have hcard_nat :
        (((Finset.univ : Finset A).filter fun a : A => κ ≤ score t a).card) ≤
          Nat.ceil (C / κ) := by
      exact_mod_cast hcard_real
    exact Nat.le_trans hcard_nat (Nat.le_succ _)
  theta := theta
  localValue := localValue
  localValue_nonneg := hlocal_nonneg
  localValue_le_one := hlocal_le_one
  sound := by
    intro e t0 t1
    by_cases hcompat :
        ∃ a ∈ ((Finset.univ : Finset A).filter fun a : A => κ ≤ score t0 a),
          theta e a ∈ ((Finset.univ : Finset A).filter fun a : A => κ ≤ score t1 a)
    · rw [ite_eq_left hcompat]
      nlinarith [hlocal_le_one e t0 t1]
    · have hoverlap_small :=
        overlap_sum_le_two_mul_mass_mul_threshold_of_no_compatible
          theta score hscore_nonneg hmass hκ_pos e t0 t1 hcompat
      have hmul :
          Λ * (∑ a : A, score t0 a * score t1 (theta e a)) ≤ Λ * (2 * C * κ) :=
        mul_le_mul_of_nonneg_left hoverlap_small hΛ_nonneg
      have hlocal_small :
          localValue e t0 t1 ≤ τ0 + 2 * Λ * C * κ := by
        nlinarith [hoverlap e t0 t1, hmul]
      rw [ite_eq_right hcompat]
      nlinarith [hlocal_small]

/-- Compatibility predicate certified by a pair-list decoder on one edge. -/
@[reducible] def Compatible (D : SmallLocalPairListDecoder A Table Edge)
    (left right : Edge → Patch) (ℓ : Patch → Table) (e : Edge) : Prop :=
  ∃ a ∈ D.decode (ℓ (left e)), D.theta e a ∈ D.decode (ℓ (right e))

instance instDecidablePred_compatible
    (D : SmallLocalPairListDecoder A Table Edge)
    (left right : Edge → Patch) (ℓ : Patch → Table) :
    DecidablePred (D.Compatible left right ℓ) := by
  classical
  infer_instance

/-- Weighted compressed value of a table labeling under a pair-list decoder. -/
def compressedValue [Fintype Edge]
    (D : SmallLocalPairListDecoder A Table Edge)
    (w : Edge → NNReal) (left right : Edge → Patch) (ℓ : Patch → Table) : ℝ :=
  CompatibleEdgeMass.weightedValue w
    (fun e => D.localValue e (ℓ (left e)) (ℓ (right e)))

/-- Weighted mass of edges whose decoded endpoint lists contain a compatible pair. -/
abbrev compatibleMass [Fintype Edge]
    (D : SmallLocalPairListDecoder A Table Edge)
    (w : Edge → NNReal) (left right : Edge → Patch) (ℓ : Patch → Table) : ℝ :=
  CompatibleEdgeMass.weightedMass w (D.Compatible left right ℓ)

/-- Agreement mass of a deterministic patch-label assignment for a pair-list decoder. -/
def patchAgreement [Fintype Edge]
    (D : SmallLocalPairListDecoder A Table Edge)
    (w : Edge → NNReal) (left right : Edge → Patch) (labels : Patch → A) : ℝ :=
  CompatibleEdgeMass.weightedMass w
    (fun e => labels (right e) = D.theta e (labels (left e)))

/--
Pair-list decoder soundness averaged over compressed edges.
-/
theorem compressedValue_le_tau_add_compatibleDecodedMass
    [Fintype Edge]
    (D : SmallLocalPairListDecoder A Table Edge)
    (w : Edge → NNReal)
    (hw : (∑ e : Edge, (w e : ℝ)) = 1)
    (left right : Edge → Patch) (ℓ : Patch → Table) :
    D.compressedValue w left right ℓ ≤
      D.tau + (1 - D.tau) * D.compatibleMass w left right ℓ := by
  classical
  exact CompatibleEdgeMass.compressedValue_le_tau_add_compatibleDecodedMass
    w
    (fun e => D.localValue e (ℓ (left e)) (ℓ (right e)))
    (D.Compatible left right ℓ)
    hw
    (fun e => by
      simpa [SmallLocalPairListDecoder.Compatible] using
        D.sound e (ℓ (left e)) (ℓ (right e)))

/--
If a probability distribution over deterministic patch-label assignments realizes the compatible
pair-list mass up to the expected `M^2` loss, then some deterministic assignment has the
corresponding agreement lower bound.

The realization hypothesis is explicit because constructing the independent product distribution
from the table-local lists is sampler-specific; this theorem is the finite averaging step needed
after that construction is supplied.
-/
theorem exists_patchLabels_with_agreement_of_pairListDecoder
    [Fintype Edge] [Fintype (Patch → A)] [Nonempty (Patch → A)]
    (D : SmallLocalPairListDecoder A Table Edge)
    (w : Edge → NNReal)
    (hw : (∑ e : Edge, (w e : ℝ)) = 1)
    (left right : Edge → Patch) (ℓ : Patch → Table)
    (μ : (Patch → A) → NNReal)
    (hμ : (∑ labels : Patch → A, (μ labels : ℝ)) = 1)
    (hrealize :
      D.compatibleMass w left right ℓ ≤
        (D.M : ℝ)^2 *
          CompatibleEdgeMass.weightedValue μ
            (fun labels => D.patchAgreement w left right labels)) :
    ∃ labels : Patch → A,
      (D.compressedValue w left right ℓ - D.tau) /
          ((1 - D.tau) * (D.M : ℝ)^2) ≤
        D.patchAgreement w left right labels := by
  classical
  have htau_pos : 0 < 1 - D.tau := by linarith [D.tau_lt_one]
  have hM_pos_nat : 0 < D.M := D.M_pos
  have hM_pos : 0 < (D.M : ℝ) := by exact_mod_cast hM_pos_nat
  have hden_pos : 0 < (1 - D.tau) * (D.M : ℝ)^2 := by positivity
  have hcomp := D.compressedValue_le_tau_add_compatibleDecodedMass w hw left right ℓ
  have hT :
      (D.compressedValue w left right ℓ - D.tau) /
          ((1 - D.tau) * (D.M : ℝ)^2) ≤
        CompatibleEdgeMass.weightedValue μ
          (fun labels => D.patchAgreement w left right labels) := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  rcases Finset.exists_max_image
      (s := (Finset.univ : Finset (Patch → A)))
      (f := fun labels => D.patchAgreement w left right labels)
      (by simp) with
    ⟨labels, _hlabels, hlabels_max⟩
  have hweighted_le :
      CompatibleEdgeMass.weightedValue μ
          (fun labels => D.patchAgreement w left right labels) ≤
        D.patchAgreement w left right labels := by
    calc
      CompatibleEdgeMass.weightedValue μ
          (fun labels => D.patchAgreement w left right labels) =
          ∑ lab : Patch → A, (μ lab : ℝ) * D.patchAgreement w left right lab := rfl
      _ ≤ ∑ lab : Patch → A, (μ lab : ℝ) * D.patchAgreement w left right labels := by
            apply Finset.sum_le_sum
            intro lab _hlab
            exact mul_le_mul_of_nonneg_left
              (hlabels_max lab (Finset.mem_univ lab)) (NNReal.coe_nonneg _)
      _ = D.patchAgreement w left right labels := by
            rw [← Finset.sum_mul]
            rw [hμ]
            ring
  exact ⟨labels, le_trans hT hweighted_le⟩

end SmallLocalPairListDecoder

/-- Local distributional decoder interface. -/
structure SmallLocalDistributionalDecoder
    (A Table Edge : Type*) [Fintype A] [DecidableEq A] where
  tau : ℝ
  tau_nonneg : 0 ≤ tau
  tau_lt_one : tau < 1
  theta : Edge → Equiv.Perm A
  localValue : Edge → Table → Table → ℝ
  localValue_nonneg : ∀ e t0 t1, 0 ≤ localValue e t0 t1
  localValue_le_one : ∀ e t0 t1, localValue e t0 t1 ≤ 1
  prob : Table → A → ℝ
  prob_nonneg : ∀ t a, 0 ≤ prob t a
  prob_sum : ∀ t, (∑ a : A, prob t a) = 1
  sound :
    ∀ e t0 t1,
      localValue e t0 t1 ≤
        tau + (1 - tau) *
          (∑ a : A, prob t0 a * prob t1 (theta e a))

namespace CompatibleEdgeMass

/--
Weighted-value version of the local decoder averaging lemma, with an arbitrary edge score rather
than a predicate indicator.
-/
theorem weightedValue_le_tau_add_weightedValue
    {E : Type*} [Fintype E] (w : E → NNReal)
    (localValue score : E → ℝ) {τ : ℝ}
    (hsum : (∑ e : E, (w e : ℝ)) = 1)
    (hlocal : ∀ e, localValue e ≤ τ + (1 - τ) * score e) :
    weightedValue w localValue ≤ τ + (1 - τ) * weightedValue w score := by
  classical
  have hpoint :=
    weightedValue_le_of_pointwise w
      (A := localValue)
      (B := fun e => τ + (1 - τ) * score e)
      hlocal
  have hrewrite :
      weightedValue w (fun e => τ + (1 - τ) * score e) =
        τ + (1 - τ) * weightedValue w score := by
    unfold weightedValue
    have hconst :
        (∑ e : E, (w e : ℝ) * τ) = τ := by
      calc
        (∑ e : E, (w e : ℝ) * τ) = τ * (∑ e : E, (w e : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            ring
        _ = τ := by
            rw [hsum]
            ring
    have hscore :
        (∑ e : E, (w e : ℝ) * ((1 - τ) * score e)) =
          (1 - τ) * ∑ e : E, (w e : ℝ) * score e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    calc
      (∑ e : E, (w e : ℝ) * (τ + (1 - τ) * score e)) =
          (∑ e : E, (w e : ℝ) * τ) +
            ∑ e : E, (w e : ℝ) * ((1 - τ) * score e) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro e _
            ring
      _ = τ + (1 - τ) * ∑ e : E, (w e : ℝ) * score e := by
            rw [hconst, hscore]
  exact le_trans hpoint (le_of_eq hrewrite)

/-- A finite probability-weighted average is bounded by one of its values. -/
theorem exists_weightedValue_le_value
    {α : Type*} [Fintype α] [Nonempty α]
    (μ : α → NNReal) (hμ : (∑ x : α, (μ x : ℝ)) = 1)
    (A : α → ℝ) :
    ∃ x : α, weightedValue μ A ≤ A x := by
  classical
  rcases Finset.exists_max_image (s := (Finset.univ : Finset α)) (f := A)
      (by simp) with
    ⟨x, _hx, hxmax⟩
  refine ⟨x, ?_⟩
  calc
    weightedValue μ A = ∑ y : α, (μ y : ℝ) * A y := rfl
    _ ≤ ∑ y : α, (μ y : ℝ) * A x := by
          apply Finset.sum_le_sum
          intro y hy
          exact mul_le_mul_of_nonneg_left (hxmax y (Finset.mem_univ y)) (NNReal.coe_nonneg _)
    _ = A x := by
          rw [← Finset.sum_mul]
          rw [hμ]
          ring

/-- Deterministic realization from an abstract probability distribution over realizations. -/
theorem exists_value_ge_of_weightedExpectation
    {α : Type*} [Fintype α] [Nonempty α]
    (μ : α → NNReal) (hμ : (∑ x : α, (μ x : ℝ)) = 1)
    (A : α → ℝ) {T : ℝ}
    (hT : T ≤ weightedValue μ A) :
    ∃ x : α, T ≤ A x := by
  rcases exists_weightedValue_le_value μ hμ A with ⟨x, hx⟩
  exact ⟨x, le_trans hT hx⟩

end CompatibleEdgeMass

namespace SmallLocalDistributionalDecoder

variable {A Table Edge Patch : Type*} [Fintype A] [DecidableEq A]

/--
Uniform distributional decoder from a strict local cap.

If every local value is at most `C < 1`, then the uniform distribution on labels gives a
distributional decoder with threshold `C`; the correlation term is only used through
nonnegativity.
-/
def uniformOfStrictCap [Nonempty A]
    (theta : Edge → Equiv.Perm A)
    (localValue : Edge → Table → Table → ℝ)
    (C : ℝ)
    (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hlocal_nonneg : ∀ e t0 t1, 0 ≤ localValue e t0 t1)
    (hlocal_le_C : ∀ e t0 t1, localValue e t0 t1 ≤ C) :
    SmallLocalDistributionalDecoder A Table Edge where
  tau := C
  tau_nonneg := hC0
  tau_lt_one := hC1
  theta := theta
  localValue := localValue
  localValue_nonneg := hlocal_nonneg
  localValue_le_one := by
    intro e t0 t1
    exact le_trans (hlocal_le_C e t0 t1) (le_of_lt hC1)
  prob := fun _ _ => (1 : ℝ) / Fintype.card A
  prob_nonneg := by
    intro t a
    have hcard_pos : (0 : ℝ) < Fintype.card A := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    positivity
  prob_sum := by
    intro t
    have hcard_pos : (0 : ℝ) < Fintype.card A := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    simp [hcard_pos.ne']
  sound := by
    intro e t0 t1
    have hcard_pos : (0 : ℝ) < Fintype.card A := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    have hcorr_nonneg :
        0 ≤
          ∑ a : A,
            ((1 : ℝ) / Fintype.card A) *
              ((1 : ℝ) / Fintype.card A) := by
      apply Finset.sum_nonneg
      intro a _
      positivity
    have hcoef_nonneg : 0 ≤ 1 - C := by linarith
    have hmain :
        C ≤
          C + (1 - C) *
            (∑ a : A,
              ((1 : ℝ) / Fintype.card A) *
                ((1 : ℝ) / Fintype.card A)) := by
      nlinarith
    exact le_trans (hlocal_le_C e t0 t1) hmain

omit [DecidableEq A] in
/-- The transported correlation of two uniform label distributions is `1 / |A|`. -/
lemma uniform_correlation_eq_inv_card
    (hcard_two : 2 ≤ Fintype.card A) :
    (∑ _a : A, ((1 : ℝ) / Fintype.card A) *
        ((1 : ℝ) / Fintype.card A)) =
      (1 : ℝ) / Fintype.card A := by
  have hcard_pos : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hcard_two)
  calc
    (∑ a : A, ((1 : ℝ) / Fintype.card A) *
        ((1 : ℝ) / Fintype.card A))
        =
      (Fintype.card A : ℝ) *
        (((1 : ℝ) / Fintype.card A) * ((1 : ℝ) / Fintype.card A)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (1 : ℝ) / Fintype.card A := by
        field_simp [hcard_pos.ne']

omit [DecidableEq A] in
/--
Sharper uniform distributional decoder from a strict local cap.

For `|A| ≥ 2`, the uniform correlation is `p = 1 / |A|`, so the smallest nonnegative threshold
forced by `localValue ≤ C` is `max 0 ((C - p) / (1 - p))`.
-/
def uniformOfStrictCapOptimized
    (theta : Edge → Equiv.Perm A)
    (localValue : Edge → Table → Table → ℝ)
    (C : ℝ)
    (hcard_two : 2 ≤ Fintype.card A)
    (hC1 : C < 1)
    (hlocal_nonneg : ∀ e t0 t1, 0 ≤ localValue e t0 t1)
    (hlocal_le_C : ∀ e t0 t1, localValue e t0 t1 ≤ C) :
    SmallLocalDistributionalDecoder A Table Edge where
  tau :=
    max 0
      ((C - ((1 : ℝ) / Fintype.card A)) /
        (1 - ((1 : ℝ) / Fintype.card A)))
  tau_nonneg := le_max_left _ _
  tau_lt_one := by
    let p : ℝ := (1 : ℝ) / Fintype.card A
    have hcard_ge_two : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hcard_two
    have hcard_pos : (0 : ℝ) < Fintype.card A := by linarith
    have hp_lt_one : p < 1 := by
      rw [show p = (1 : ℝ) / Fintype.card A by rfl]
      rw [div_lt_iff₀ hcard_pos]
      linarith
    have hden_pos : 0 < 1 - p := by linarith
    rw [max_lt_iff]
    constructor
    · norm_num
    · rw [div_lt_iff₀ hden_pos]
      nlinarith [hC1]
  theta := theta
  localValue := localValue
  localValue_nonneg := hlocal_nonneg
  localValue_le_one := by
    intro e t0 t1
    exact le_trans (hlocal_le_C e t0 t1) (le_of_lt hC1)
  prob := fun _ _ => (1 : ℝ) / Fintype.card A
  prob_nonneg := by
    intro t a
    have hcard_pos : (0 : ℝ) < Fintype.card A := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hcard_two)
    positivity
  prob_sum := by
    intro t
    have hcard_pos : (0 : ℝ) < Fintype.card A := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hcard_two)
    simp [hcard_pos.ne']
  sound := by
    intro e t0 t1
    let p : ℝ := (1 : ℝ) / Fintype.card A
    let τ : ℝ := max 0 ((C - p) / (1 - p))
    have hcard_ge_two : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hcard_two
    have hcard_pos : (0 : ℝ) < Fintype.card A := by linarith
    have hp_lt_one : p < 1 := by
      rw [show p = (1 : ℝ) / Fintype.card A by rfl]
      rw [div_lt_iff₀ hcard_pos]
      linarith
    have hden_pos : 0 < 1 - p := by linarith
    have hτ_nonneg : 0 ≤ τ := by
      exact le_max_left _ _
    have hmain : C ≤ τ + (1 - τ) * p := by
      by_cases hCp : C ≤ p
      · have hp_le_rhs : p ≤ τ + (1 - τ) * p := by
          have hrearrange : τ + (1 - τ) * p = p + τ * (1 - p) := by ring
          rw [hrearrange]
          nlinarith
        exact le_trans hCp hp_le_rhs
      · have hpC : p ≤ C := le_of_not_ge hCp
        have hfrac_nonneg : 0 ≤ (C - p) / (1 - p) := by
          exact div_nonneg (sub_nonneg.mpr hpC) (le_of_lt hden_pos)
        have hτ_eq : τ = (C - p) / (1 - p) := by
          exact max_eq_right hfrac_nonneg
        rw [hτ_eq]
        field_simp [hden_pos.ne']
        linarith
    have hcorr :
        (∑ a : A, ((1 : ℝ) / Fintype.card A) *
          ((1 : ℝ) / Fintype.card A)) = p := by
      simpa [p] using uniform_correlation_eq_inv_card (A := A) hcard_two
    change
      localValue e t0 t1 ≤
        τ + (1 - τ) *
          (∑ a : A, ((1 : ℝ) / Fintype.card A) *
            ((1 : ℝ) / Fintype.card A))
    rw [hcorr]
    exact le_trans (hlocal_le_C e t0 t1) hmain

/-- Edge agreement kernel induced by two endpoint table distributions. -/
def edgeAgreementKernel
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (left right : Edge → Patch) (ℓ : Patch → Table) (e : Edge) : ℝ :=
  ∑ a : A, D.prob (ℓ (left e)) a * D.prob (ℓ (right e)) (D.theta e a)

/-- Weighted compressed value of a table labeling under a distributional decoder. -/
def compressedValue [Fintype Edge]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (w : Edge → NNReal) (left right : Edge → Patch) (ℓ : Patch → Table) : ℝ :=
  CompatibleEdgeMass.weightedValue w
    (fun e => D.localValue e (ℓ (left e)) (ℓ (right e)))

/-- Weighted expected endpoint agreement under the table distributions. -/
def expectedAgreement [Fintype Edge]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (w : Edge → NNReal) (left right : Edge → Patch) (ℓ : Patch → Table) : ℝ :=
  CompatibleEdgeMass.weightedValue w (D.edgeAgreementKernel left right ℓ)

/-- Agreement mass of a deterministic patch-label assignment for a distributional decoder. -/
def patchAgreement [Fintype Edge]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (w : Edge → NNReal) (left right : Edge → Patch) (labels : Patch → A) : ℝ :=
  CompatibleEdgeMass.weightedMass w
    (fun e => labels (right e) = D.theta e (labels (left e)))

/-- Product distribution on deterministic patch-label assignments induced by table marginals. -/
def productPatchLabelDistribution [Fintype Patch]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (ℓ : Patch → Table) (labels : Patch → A) : NNReal :=
  ∏ p : Patch, NNReal.mk (D.prob (ℓ p) (labels p)) (D.prob_nonneg (ℓ p) (labels p))

/-- The product distribution over patch labels has total mass one. -/
theorem productPatchLabelDistribution_sum_eq_one
    [Fintype Patch] [DecidableEq Patch]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (ℓ : Patch → Table) :
    (∑ labels : Patch → A, (D.productPatchLabelDistribution ℓ labels : ℝ)) = 1 := by
  unfold productPatchLabelDistribution
  simp only [NNReal.coe_prod, NNReal.coe_mk]
  conv_lhs => rw [← Fintype.prod_sum (fun p a => D.prob (ℓ p) a)]
  simp [D.prob_sum]

/--
Mass of the event fixing two distinct coordinates under the product patch-label distribution.
-/
theorem productPatchLabelDistribution_fixedTwo_sum
    [Fintype Patch] [DecidableEq Patch]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (ℓ : Patch → Table) {p0 p1 : Patch} (hp : p0 ≠ p1) (a b : A) :
    (∑ labels : Patch → A,
      (∏ p : Patch, D.prob (ℓ p) (labels p)) *
        (if labels p0 = a ∧ labels p1 = b then (1 : ℝ) else 0)) =
      D.prob (ℓ p0) a * D.prob (ℓ p1) b := by
  let f : Patch → A → ℝ := fun p x =>
    D.prob (ℓ p) x *
      (if p = p0 then (if x = a then (1 : ℝ) else 0)
       else if p = p1 then (if x = b then (1 : ℝ) else 0)
       else 1)
  have hprod_point : ∀ labels : Patch → A,
      (∏ p : Patch, f p (labels p)) =
        (∏ p : Patch, D.prob (ℓ p) (labels p)) *
          (if labels p0 = a ∧ labels p1 = b then (1 : ℝ) else 0) := by
    intro labels
    dsimp [f]
    rw [Finset.prod_mul_distrib]
    have hind : (∏ p : Patch,
        (if p = p0 then (if labels p = a then (1 : ℝ) else 0)
         else if p = p1 then (if labels p = b then (1 : ℝ) else 0)
         else 1)) =
        (if labels p0 = a ∧ labels p1 = b then (1 : ℝ) else 0) := by
      by_cases h0 : labels p0 = a
      · by_cases h1 : labels p1 = b
        · rw [ite_eq_left ⟨h0, h1⟩]
          apply Finset.prod_eq_one
          intro p _
          by_cases hp0 : p = p0
          · simp [hp0, h0]
          · by_cases hp1 : p = p1
            · subst p
              simp [hp.symm, h1]
            · simp [hp0, hp1]
        · rw [ite_eq_right (by intro h; exact h1 h.2)]
          apply Finset.prod_eq_zero (Finset.mem_univ p1)
          simp [hp.symm, h1]
      · rw [ite_eq_right (by intro h; exact h0 h.1)]
        apply Finset.prod_eq_zero (Finset.mem_univ p0)
        simp [h0]
    rw [hind]
  calc
    (∑ labels : Patch → A,
      (∏ p : Patch, D.prob (ℓ p) (labels p)) *
        (if labels p0 = a ∧ labels p1 = b then (1 : ℝ) else 0)) =
        ∑ labels : Patch → A, ∏ p : Patch, f p (labels p) := by
          apply Finset.sum_congr rfl
          intro labels _
          rw [hprod_point]
    _ = ∏ p : Patch, ∑ x : A, f p x := by
          rw [← Fintype.prod_sum]
    _ = D.prob (ℓ p0) a * D.prob (ℓ p1) b := by
          dsimp [f]
          let g : Patch → ℝ := fun p =>
            if p = p0 then D.prob (ℓ p) a else if p = p1 then D.prob (ℓ p) b else 1
          have hsum_factor : ∀ p : Patch,
              (∑ x : A,
                D.prob (ℓ p) x *
                  if p = p0 then (if x = a then (1 : ℝ) else 0)
                  else if p = p1 then (if x = b then (1 : ℝ) else 0)
                  else 1) = g p := by
            intro p
            by_cases hp0 : p = p0
            · subst p
              simp [g]
            · by_cases hp1 : p = p1
              · subst p
                simp [g, hp0]
              · simp [g, hp0, hp1, D.prob_sum]
          calc
            (∏ p : Patch,
              ∑ x : A,
                D.prob (ℓ p) x *
                  if p = p0 then (if x = a then (1 : ℝ) else 0)
                  else if p = p1 then (if x = b then (1 : ℝ) else 0)
                  else 1) = ∏ p : Patch, g p := by
                apply Finset.prod_congr rfl
                intro p _
                exact hsum_factor p
            _ = D.prob (ℓ p0) a * D.prob (ℓ p1) b := by
                rw [show (∏ p : Patch, g p) = ∏ p ∈ (Finset.univ : Finset Patch), g p by
                  simp]
                rw [Finset.prod_eq_mul_prod_sdiff_singleton p0 g (by simp)]
                have hp1mem : p1 ∈ (Finset.univ : Finset Patch) \ {p0} := by
                  simp [hp.symm]
                rw [Finset.prod_eq_mul_prod_sdiff_singleton p1 g
                  (by intro hnot; exact False.elim (hnot hp1mem))]
                have hrest : (∏ p ∈ (((Finset.univ : Finset Patch) \ {p0}) \ {p1}),
                    g p) = 1 := by
                  apply Finset.prod_eq_one
                  intro p hp_mem
                  simp at hp_mem
                  simp [g, hp_mem.1, hp_mem.2]
                simp [g, hp.symm, hrest]

/-- Decompose a transported-coordinate agreement indicator as a finite sum over left labels. -/
theorem agreement_indicator_sum
    (θ : Equiv.Perm A) (labels : Patch → A) (p0 p1 : Patch) :
    (∑ a : A, if labels p0 = a ∧ labels p1 = θ a then (1 : ℝ) else 0) =
      (if labels p1 = θ (labels p0) then (1 : ℝ) else 0) := by
  by_cases h : labels p1 = θ (labels p0)
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single (labels p0)]
    · simp [h]
    · intro b _ hb
      by_cases hpb : labels p0 = b
      · exact False.elim (hb hpb.symm)
      · simp [hpb]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : labels p0 = b
    · subst b
      simp [h]
    · simp [hb]

/--
For distinct endpoint patches, independent patch-label sampling realizes the edge-agreement
kernel exactly.
-/
theorem productPatchLabelDistribution_agreementProb_eq
    [Fintype Patch] [DecidableEq Patch]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (ℓ : Patch → Table) {p0 p1 : Patch} (hp : p0 ≠ p1) (θ : Equiv.Perm A) :
    CompatibleEdgeMass.weightedValue (D.productPatchLabelDistribution ℓ)
        (fun labels => if labels p1 = θ (labels p0) then (1 : ℝ) else 0) =
      ∑ a : A, D.prob (ℓ p0) a * D.prob (ℓ p1) (θ a) := by
  unfold CompatibleEdgeMass.weightedValue productPatchLabelDistribution
  simp only [NNReal.coe_prod, NNReal.coe_mk]
  calc
    (∑ labels : Patch → A,
        (∏ p : Patch, D.prob (ℓ p) (labels p)) *
          (if labels p1 = θ (labels p0) then (1 : ℝ) else 0)) =
      ∑ labels : Patch → A,
        (∏ p : Patch, D.prob (ℓ p) (labels p)) *
          (∑ a : A, if labels p0 = a ∧ labels p1 = θ a then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro labels _
        rw [agreement_indicator_sum θ labels p0 p1]
    _ = ∑ labels : Patch → A, ∑ a : A,
        (∏ p : Patch, D.prob (ℓ p) (labels p)) *
          (if labels p0 = a ∧ labels p1 = θ a then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro labels _
        rw [Finset.mul_sum]
    _ = ∑ a : A, ∑ labels : Patch → A,
        (∏ p : Patch, D.prob (ℓ p) (labels p)) *
          (if labels p0 = a ∧ labels p1 = θ a then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ a : A, D.prob (ℓ p0) a * D.prob (ℓ p1) (θ a) := by
        apply Finset.sum_congr rfl
        intro a _
        exact D.productPatchLabelDistribution_fixedTwo_sum ℓ hp a (θ a)

/--
If every compressed edge has distinct endpoint patches, the product distribution over patch
labels realizes the averaged distributional agreement kernel exactly.
-/
theorem expectedAgreement_eq_productPatchExpectedAgreement_of_noSelfEdges
    [Fintype Edge] [Fintype Patch] [DecidableEq Patch]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (w : Edge → NNReal) (left right : Edge → Patch) (ℓ : Patch → Table)
    (hneq : ∀ e : Edge, left e ≠ right e) :
    D.expectedAgreement w left right ℓ =
      CompatibleEdgeMass.weightedValue (D.productPatchLabelDistribution ℓ)
        (fun labels => D.patchAgreement w left right labels) := by
  classical
  unfold expectedAgreement edgeAgreementKernel patchAgreement
  unfold CompatibleEdgeMass.weightedValue CompatibleEdgeMass.weightedMass
  simp only [productPatchLabelDistribution]
  simp only [NNReal.coe_prod, NNReal.coe_mk]
  symm
  calc
    (∑ labels : Patch → A,
        ((∏ p : Patch, D.prob (ℓ p) (labels p)) : ℝ) *
          (∑ e : Edge, (w e : ℝ) *
            if labels (right e) = D.theta e (labels (left e)) then (1 : ℝ) else 0)) =
      ∑ e : Edge, ∑ labels : Patch → A,
        ((∏ p : Patch, D.prob (ℓ p) (labels p)) : ℝ) *
          ((w e : ℝ) *
            if labels (right e) = D.theta e (labels (left e)) then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.mul_sum]
    _ = ∑ e : Edge, (w e : ℝ) *
        (∑ labels : Patch → A,
          ((∏ p : Patch, D.prob (ℓ p) (labels p)) : ℝ) *
            (if labels (right e) = D.theta e (labels (left e)) then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro labels _
        ring
    _ = ∑ e : Edge, (w e : ℝ) *
        (∑ a : A, D.prob (ℓ (left e)) a * D.prob (ℓ (right e)) (D.theta e a)) := by
        apply Finset.sum_congr rfl
        intro e _
        have heq := D.productPatchLabelDistribution_agreementProb_eq ℓ (hneq e) (D.theta e)
        unfold CompatibleEdgeMass.weightedValue productPatchLabelDistribution at heq
        simp only [NNReal.coe_prod, NNReal.coe_mk] at heq
        rw [heq]
    _ = ∑ e : Edge, (w e : ℝ) *
        ∑ a : A, D.prob (ℓ (left e)) a * D.prob (ℓ (right e)) (D.theta e a) := rfl

/--
Distributional decoder soundness averaged over compressed edges.
-/
theorem compressedValue_le_tau_add_expectedAgreement
    [Fintype Edge]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (w : Edge → NNReal)
    (hw : (∑ e : Edge, (w e : ℝ)) = 1)
    (left right : Edge → Patch) (ℓ : Patch → Table) :
    D.compressedValue w left right ℓ ≤
      D.tau + (1 - D.tau) * D.expectedAgreement w left right ℓ := by
  classical
  exact CompatibleEdgeMass.weightedValue_le_tau_add_weightedValue
    w
    (fun e => D.localValue e (ℓ (left e)) (ℓ (right e)))
    (D.edgeAgreementKernel left right ℓ)
    hw
    (fun e => D.sound e (ℓ (left e)) (ℓ (right e)))

/--
If a probability distribution over deterministic patch-label assignments realizes the
distributional endpoint agreement, then some deterministic assignment has agreement at least
`(compressedValue - tau) / (1 - tau)`.

The realization hypothesis is the abstract form of the independent sampling construction
`a_P ∼ D.prob (ℓ P)`.
-/
theorem exists_patchLabels_with_agreement_of_distributionalDecoder
    [Fintype Edge] [Fintype (Patch → A)] [Nonempty (Patch → A)]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (w : Edge → NNReal)
    (hw : (∑ e : Edge, (w e : ℝ)) = 1)
    (left right : Edge → Patch) (ℓ : Patch → Table)
    (μ : (Patch → A) → NNReal)
    (hμ : (∑ labels : Patch → A, (μ labels : ℝ)) = 1)
    (hrealize :
      D.expectedAgreement w left right ℓ ≤
        CompatibleEdgeMass.weightedValue μ
          (fun labels => D.patchAgreement w left right labels)) :
    ∃ labels : Patch → A,
      (D.compressedValue w left right ℓ - D.tau) / (1 - D.tau) ≤
        D.patchAgreement w left right labels := by
  classical
  have htau_pos : 0 < 1 - D.tau := by linarith [D.tau_lt_one]
  have hcomp := D.compressedValue_le_tau_add_expectedAgreement w hw left right ℓ
  have hquot :
      (D.compressedValue w left right ℓ - D.tau) / (1 - D.tau) ≤
        D.expectedAgreement w left right ℓ := by
    rw [div_le_iff₀ htau_pos]
    nlinarith
  have hT :
      (D.compressedValue w left right ℓ - D.tau) / (1 - D.tau) ≤
        CompatibleEdgeMass.weightedValue μ
          (fun labels => D.patchAgreement w left right labels) :=
    le_trans hquot hrealize
  exact CompatibleEdgeMass.exists_value_ge_of_weightedExpectation μ hμ
    (fun labels => D.patchAgreement w left right labels) hT

/--
Direct deterministic-selection corollary for distributional decoders when each edge samples two
distinct endpoint patches.  The distinctness hypothesis is necessary for the independent-product
realization of the two endpoint marginals.
-/
theorem exists_patchLabels_with_agreement_of_distributionalDecoder_of_noSelfEdges
    [Fintype Edge] [Fintype Patch] [DecidableEq Patch] [Nonempty (Patch → A)]
    (D : SmallLocalDistributionalDecoder A Table Edge)
    (w : Edge → NNReal)
    (hw : (∑ e : Edge, (w e : ℝ)) = 1)
    (left right : Edge → Patch) (ℓ : Patch → Table)
    (hneq : ∀ e : Edge, left e ≠ right e) :
    ∃ labels : Patch → A,
      (D.compressedValue w left right ℓ - D.tau) / (1 - D.tau) ≤
        D.patchAgreement w left right labels := by
  classical
  exact D.exists_patchLabels_with_agreement_of_distributionalDecoder
    w hw left right ℓ
    (D.productPatchLabelDistribution ℓ)
    (D.productPatchLabelDistribution_sum_eq_one ℓ)
    (le_of_eq (D.expectedAgreement_eq_productPatchExpectedAgreement_of_noSelfEdges
      w left right ℓ hneq))

end SmallLocalDistributionalDecoder

/-- The `δ/4, δ/4, δ/4` soundness budget from the compressed route. -/
theorem tau_eta_outerSound_budget_closes
    {τ η s δ : ℝ} {NU NV : ℕ}
    (hτ : τ ≤ δ / 4)
    (hη : η ≤ δ / 4)
    (hs : (NU : ℝ) * (NV : ℝ) * s ≤ δ / 4)
    (hδ0 : 0 ≤ δ)
    (hτ0 : 0 ≤ τ)
    (hη0 : 0 ≤ η) (hs0 : 0 ≤ s) :
    τ + (1 - τ) * (η + (NU : ℝ) * (NV : ℝ) * s) ≤ δ := by
  have hA0 : 0 ≤ (NU : ℝ) * (NV : ℝ) * s := by positivity
  have hx0 : 0 ≤ η + (NU : ℝ) * (NV : ℝ) * s := by nlinarith
  have hcoef_le_one : 1 - τ ≤ 1 := by linarith
  have hmul_le :
      (1 - τ) * (η + (NU : ℝ) * (NV : ℝ) * s) ≤
        η + (NU : ℝ) * (NV : ℝ) * s := by
    exact mul_le_of_le_one_left hx0 hcoef_le_one
  nlinarith

/--
Union-bound completeness for any weighted compressed edge value: if good edges have mass at
least `1 - εout` and every good edge has local value at least `1 - εloc`, the weighted value is at
least `1 - εout - εloc`.
-/
theorem compressedCompleteness_of_outerCompleteness_and_localCompleteness
    {E : Type*} [Fintype E]
    (w : E → NNReal) (Good : E → Prop) [DecidablePred Good]
    (localValue : E → ℝ) {εout εloc : ℝ}
    (hεout0 : 0 ≤ εout) (hεloc0 : 0 ≤ εloc) (hεloc1 : εloc ≤ 1)
    (hgood : 1 - εout ≤ CompatibleEdgeMass.weightedMass w Good)
    (hlocal : ∀ e, Good e → 1 - εloc ≤ localValue e)
    (hnonneg : ∀ e, 0 ≤ localValue e) :
    1 - εout - εloc ≤ CompatibleEdgeMass.weightedValue w localValue := by
  classical
  let lower : E → ℝ := fun e => if Good e then 1 - εloc else 0
  have hlower : ∀ e, lower e ≤ localValue e := by
    intro e
    by_cases he : Good e
    · simp [lower, he, hlocal e he]
    · simp [lower, he, hnonneg e]
  have hweighted :
      CompatibleEdgeMass.weightedValue w lower ≤
        CompatibleEdgeMass.weightedValue w localValue :=
    CompatibleEdgeMass.weightedValue_le_of_pointwise w hlower
  have hlower_eq :
      CompatibleEdgeMass.weightedValue w lower =
        (1 - εloc) * CompatibleEdgeMass.weightedMass w Good := by
    unfold CompatibleEdgeMass.weightedValue CompatibleEdgeMass.weightedMass lower
    calc
      (∑ e : E, (w e : ℝ) * if Good e then 1 - εloc else 0)
          =
        ∑ e : E, (1 - εloc) * ((w e : ℝ) * if Good e then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : Good e <;> simp [he]
          ring
      _ =
        (1 - εloc) * ∑ e : E, (w e : ℝ) * if Good e then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
  have hcoef0 : 0 ≤ 1 - εloc := by linarith
  have hprod :
      (1 - εloc) * (1 - εout) ≤
        (1 - εloc) * CompatibleEdgeMass.weightedMass w Good :=
    mul_le_mul_of_nonneg_left hgood hcoef0
  nlinarith

end

end UniqueGames.ConstantRegime
