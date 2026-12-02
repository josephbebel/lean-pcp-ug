import PCP.DHK.Hadamard.QFSoundness

/-!
# Folded concrete Hadamard verifier randomness

The concrete folded Had-lintest bound is stated over the line-test sample
`LinTestSample`. The DHK verifier randomness also carries independent
quadratic-Hadamard checks: the multiplication-test random vectors `β, γ` and
the initial verifier's quadratic-polynomial randomness. This module
relates those two views without changing the line-test certificate.

The main result is a full-randomness version of
`foldedConcrete_quadraticHadamardError_bound_of_budget`: its `LocalBad` event
may depend on the independent QF verifier randomness. The remaining lemmas
lift the estimates of DHK Lemma 6.12 (soundness of the QF identities against linear
candidates) to that product sampler.
-/

namespace PCP.DHK
namespace Hadamard
open Probability Codes.Hadamard Codes

open scoped BigOperators

noncomputable section

variable {ι F Rand : Type*} {m : ℕ}

/--
Product model for the DHK Hadamard verifier randomness after the folded
linearity test has selected its local point:

* the folded LinTest sample, whose query is the `x₁` consistency point;
* the multiplication-test vectors `β, γ`;
* the initial verifier randomness used to sample the quadratic polynomial `p`.

This is a product, so finite Fubini lemmas lift
component-wise QF soundness bounds directly.
-/
abbrev FoldedConcreteQFVerifierSample (ι F : Type*) (m : ℕ) (Rand : Type*) :=
  HadLintest.LinTestSample F m × (((ι → F) × (ι → F)) × Rand)

namespace FoldedConcreteQFVerifierSample

/-- The folded line-test component of a verifier sample. -/
def lintest (R : FoldedConcreteQFVerifierSample ι F m Rand) :
    HadLintest.LinTestSample F m :=
  R.1

/-- The multiplication-test vectors `(β, γ)` of a verifier sample. -/
def mul (R : FoldedConcreteQFVerifierSample ι F m Rand) : (ι → F) × (ι → F) :=
  R.2.1

/-- The initial-verifier randomness of a verifier sample. -/
def init (R : FoldedConcreteQFVerifierSample ι F m Rand) : Rand :=
  R.2.2

end FoldedConcreteQFVerifierSample

/-- Forgetting an independent nonempty second coordinate preserves event probability. -/
theorem eventProb_prod_fst_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (E : A → Prop) :
    eventProb (fun sample : A × B => E sample.1) = eventProb E := by
  rw [eventProb_prod_eq_avg_right]
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro a
  by_cases ha : E a
  · unfold Probability.avg
    have hcard : (Fintype.card B : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [ha, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [ha, Probability.avg]

/--
The folded bottom event, viewed on the full DHK verifier product randomness by
forgetting the independent QF-check coordinates.
-/
def foldedConcreteVerifierBottomEvent
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ : ℝ}
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  foldedConcreteBottomCandidateEvent (F := F) (m := m) f A Good R.lintest

/--
The multiplication-test zero event for a transported folded concrete candidate
on the full DHK verifier product randomness.
-/
def foldedConcreteCandidateMulZeroEvent
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  i.1 (coord (linearQuery R.mul.1)) * i.1 (coord (linearQuery R.mul.2)) -
      i.1 (coord (productQuery R.mul.1 R.mul.2)) = 0

/--
The initial-verifier zero event for a transported folded concrete candidate on
the full DHK verifier product randomness.
-/
def foldedConcreteCandidateInitialZeroEvent
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  (V.poly inst R.init).constant + i.1 (coord (V.poly inst R.init).qhQuery) = 0

/--
Lift the multiplication-test case of DHK Lemma 6.12 for a folded candidate to the full
verifier product randomness.
-/
theorem foldedConcreteCandidate_mulZero_fullVerifier_eventProb_le_two_div_card_of_ne
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (hneq : foldedConcreteCandidateVector coord i ≠
      quadraticHadamardVector (fun k => foldedConcreteCandidateVector coord i (Sum.inl k))) :
    eventProb
        (foldedConcreteCandidateMulZeroEvent (Rand := Rand) coord i)
      ≤ 2 / (Fintype.card F : ℝ) := by
  have : Nonempty (HadLintest.LinTestSample F m) :=
    ⟨{ z := 0, y := 0, t := 0 }⟩
  have hbase :=
    foldedConcreteCandidate_mulTest_zero_eventProb_le_two_div_card_of_ne_quadraticHadamard
      (F := F) (m := m) (coord := coord) i hneq
  refine eventProb_prod_rightAssoc_le_of_middle_fiber_bound
    (A := HadLintest.LinTestSample F m)
    (B := (ι → F) × (ι → F))
    (C := Rand)
    (E := foldedConcreteCandidateMulZeroEvent (Rand := Rand) coord i) ?_
  intro R ρ
  simpa [foldedConcreteCandidateMulZeroEvent, FoldedConcreteQFVerifierSample.mul] using hbase

/--
Lift the initial-verifier case of DHK Lemma 6.12 to the full verifier product randomness.
-/
theorem foldedConcreteCandidate_initialZero_fullVerifier_eventProb_le_two_div_card
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    {inst : Instance} {π : Proof}
    (hinvalid : ¬ V.validProof inst π)
    (hvec : foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π)) :
    eventProb
        (foldedConcreteCandidateInitialZeroEvent (m := m) coord i V inst)
      ≤ 2 / (Fintype.card F : ℝ) := by
  have : Nonempty (HadLintest.LinTestSample F m) :=
    ⟨{ z := 0, y := 0, t := 0 }⟩
  have : Nonempty ((ι → F) × (ι → F)) := ⟨(0, 0)⟩
  have hbase :=
    foldedConcreteCandidate_initialVerifier_zero_eventProb_le_two_div_card
      (F := F) (m := m) (coord := coord) i V hinvalid hvec
  refine eventProb_prod_rightAssoc_le_of_last_fiber_bound
    (A := HadLintest.LinTestSample F m)
    (B := (ι → F) × (ι → F))
    (C := Rand)
    (E := foldedConcreteCandidateInitialZeroEvent (m := m) coord i V inst) ?_
  intro R p
  simpa [foldedConcreteCandidateInitialZeroEvent, FoldedConcreteQFVerifierSample.init] using hbase

/--
A full-randomness local bad event contained in a candidate's multiplication-test zero
event has probability at most `2 / |F|`. It applies once one shows that an accepting sample
not explained by the selected candidate lies in the candidate's QF zero event.
-/
theorem fullVerifierLocalBad_le_mulZero_of_subset
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hsubset : ∀ R, LocalBad R → foldedConcreteCandidateMulZeroEvent coord i R)
    (hneq : foldedConcreteCandidateVector coord i ≠
      quadraticHadamardVector (fun k => foldedConcreteCandidateVector coord i (Sum.inl k))) :
    eventProb LocalBad ≤ 2 / (Fintype.card F : ℝ) := by
  exact (eventProb_mono hsubset).trans
    (foldedConcreteCandidate_mulZero_fullVerifier_eventProb_le_two_div_card_of_ne
      (F := F) (m := m) (Rand := Rand) coord i hneq)

/--
Initial-verifier analogue of `fullVerifierLocalBad_le_mulZero_of_subset`.
-/
theorem fullVerifierLocalBad_le_initialZero_of_subset
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    {inst : Instance} {π : Proof}
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hsubset : ∀ R, LocalBad R → foldedConcreteCandidateInitialZeroEvent coord i V inst R)
    (hinvalid : ¬ V.validProof inst π)
    (hvec : foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π)) :
    eventProb LocalBad ≤ 2 / (Fintype.card F : ℝ) := by
  exact (eventProb_mono hsubset).trans
    (foldedConcreteCandidate_initialZero_fullVerifier_eventProb_le_two_div_card
      (F := F) (m := m) (coord := coord) i V hinvalid hvec)

/--
Full-verifier local-bad union bound for the two QF checks of the folded
concrete candidate verifier.

If every local-bad full verifier sample forces either the multiplication
zero event or the initial-verifier zero event for the same candidate, then the
bad probability is bounded by the sum of the two QF bounds.
-/
theorem fullVerifierLocalBad_le_mulZero_or_initialZero_of_subset
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    {inst : Instance} {π : Proof}
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hsubset : ∀ R, LocalBad R →
      foldedConcreteCandidateMulZeroEvent coord i R ∨
        foldedConcreteCandidateInitialZeroEvent coord i V inst R)
    (hneq : foldedConcreteCandidateVector coord i ≠
      quadraticHadamardVector (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)))
    (hinvalid : ¬ V.validProof inst π)
    (hvec : foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π)) :
    eventProb LocalBad ≤
      2 / (Fintype.card F : ℝ) + 2 / (Fintype.card F : ℝ) := by
  have hmul :
      eventProb (foldedConcreteCandidateMulZeroEvent (Rand := Rand) coord i) ≤
        2 / (Fintype.card F : ℝ) :=
    foldedConcreteCandidate_mulZero_fullVerifier_eventProb_le_two_div_card_of_ne
      (F := F) (m := m) (Rand := Rand) coord i hneq
  have hinit :
      eventProb (foldedConcreteCandidateInitialZeroEvent (m := m) coord i V inst) ≤
        2 / (Fintype.card F : ℝ) :=
    foldedConcreteCandidate_initialZero_fullVerifier_eventProb_le_two_div_card
      (F := F) (m := m) (coord := coord) i V hinvalid hvec
  exact (eventProb_mono hsubset).trans
    ((eventProb_or_le
      (foldedConcreteCandidateMulZeroEvent (Rand := Rand) coord i)
      (foldedConcreteCandidateInitialZeroEvent (m := m) coord i V inst)).trans
        (add_le_add hmul hinit))

/--
Simplified `4 / |F|` form of
`fullVerifierLocalBad_le_mulZero_or_initialZero_of_subset`.
-/
theorem fullVerifierLocalBad_le_four_div_card_of_mulZero_or_initialZero_subset
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    {inst : Instance} {π : Proof}
    (LocalBad : FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hsubset : ∀ R, LocalBad R →
      foldedConcreteCandidateMulZeroEvent coord i R ∨
        foldedConcreteCandidateInitialZeroEvent coord i V inst R)
    (hneq : foldedConcreteCandidateVector coord i ≠
      quadraticHadamardVector (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)))
    (hinvalid : ¬ V.validProof inst π)
    (hvec : foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π)) :
    eventProb LocalBad ≤ 4 / (Fintype.card F : ℝ) := by
  calc
    eventProb LocalBad ≤
        2 / (Fintype.card F : ℝ) + 2 / (Fintype.card F : ℝ) :=
      fullVerifierLocalBad_le_mulZero_or_initialZero_of_subset
        (F := F) (m := m) (Rand := Rand) (coord := coord) i V LocalBad hsubset
        hneq hinvalid hvec
    _ = 4 / (Fintype.card F : ℝ) := by ring

/--
Full-verifier-randomness version of
`foldedConcrete_quadraticHadamardError_bound_of_budget`.

Unlike that theorem, here `LocalBad` may depend on the
independent QF verifier randomness.  The folded line-test bottom event is
pulled back along the first projection, while the local disagreement term is
bounded directly on the full product sampler.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_budget
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δBad δLocal : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hLocal : ∀ i, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  classical
  let Candidate := FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ
  let L : ℝ := 2 / δ ^ (3 : ℕ)
  have hbottomLine :
      eventProb (fun R : HadLintest.LinTestSample F m =>
          foldedConcreteBottomCandidateEvent (F := F) (m := m) f A Good R)
        ≤ 2 * δ + L * δBad + L ^ (2 : ℕ) * (2 / (Fintype.card F : ℝ)) := by
    have hfalse : ∀ i : Candidate, i ∈ Good →
        eventProb (fun _R : HadLintest.LinTestSample F m => False) ≤ (0 : ℝ) := by
      intro i hi
      simp
    have hmain :=
      foldedConcrete_quadraticHadamardError_bound_of_budget
        (F := F) (m := m) f A hf hm hδ_pos hδ_le_one hfield_power hDir
        Good (fun (_i : Candidate) (_R : HadLintest.LinTestSample F m) => False)
        hBad hfalse
        hδBad_nonneg (by norm_num : (0 : ℝ) ≤ 0)
    have hevent :
        (fun R : HadLintest.LinTestSample F m =>
            foldedConcreteBottomCandidateEvent (F := F) (m := m) f A Good R ∨
              ListSoundness.goodIndexedEvent Good
                (fun (_i : Candidate) (_R : HadLintest.LinTestSample F m) => False) R) =
          (fun R : HadLintest.LinTestSample F m =>
            foldedConcreteBottomCandidateEvent (F := F) (m := m) f A Good R) := by
      funext R
      apply propext
      constructor
      · intro hR
        rcases hR with hbot | hgood
        · exact hbot
        · rcases hgood with ⟨i, hi, hfalse⟩
          exact False.elim hfalse
      · intro hbot
        exact Or.inl hbot
    change
      eventProb (fun R : HadLintest.LinTestSample F m =>
          foldedConcreteBottomCandidateEvent (F := F) (m := m) f A Good R ∨
            ListSoundness.goodIndexedEvent Good
              (fun (_i : Candidate) (_R : HadLintest.LinTestSample F m) => False) R)
        ≤ 2 * δ + L * δBad + L ^ (2 : ℕ) * (2 / (Fintype.card F : ℝ)) +
          L * 0 at hmain
    rw [hevent] at hmain
    nlinarith
  have hbottomFull :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R)
        ≤ 2 * δ + L * δBad + L ^ (2 : ℕ) * (2 / (Fintype.card F : ℝ)) := by
    have hproj := eventProb_prod_fst_eq
      (A := HadLintest.LinTestSample F m)
      (B := ((ι → F) × (ι → F)) × Rand)
      (fun R : HadLintest.LinTestSample F m =>
        foldedConcreteBottomCandidateEvent (F := F) (m := m) f A Good R)
    simpa [foldedConcreteVerifierBottomEvent, FoldedConcreteQFVerifierSample.lintest] using
      hproj.trans_le hbottomLine
  have hlocalFull :
      eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
          ListSoundness.goodIndexedEvent Good LocalBad R) ≤ Good.card * δLocal := by
    exact ListSoundness.goodIndexedEvent_prob_le_card_mul Good LocalBad hLocal
  have hGoodCard : (Good.card : ℝ) ≤ L := by
    have hsub : Good.card ≤ Fintype.card Candidate := Finset.card_le_univ Good
    have hheavy :
        ((HadLintest.heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤ L := by
      dsimp [L]
      exact
        HadLintest.heavyLinearCandidates_card_le_two_div_delta_cube_foldedConcrete_fieldPowerBudget
          (F := F) (m := m) f hδ_pos hδ_le_one hfield_power
    have hL : (Fintype.card Candidate : ℝ) ≤ L := by
      have hcard_eq :
          Fintype.card Candidate =
            (HadLintest.heavyLinearCandidates f (δ ^ (3 : ℕ))).card := by
        dsimp [Candidate, FoldedConcreteQuadraticCandidate]
        exact Fintype.card_coe (HadLintest.heavyLinearCandidates f (δ ^ (3 : ℕ)))
      simpa [hcard_eq] using hheavy
    exact le_trans (by exact_mod_cast hsub) hL
  have hlocalBudget : (Good.card : ℝ) * δLocal ≤ L * δLocal :=
    mul_le_mul_of_nonneg_right hGoodCard hδLocal_nonneg
  have hor := eventProb_or_le
    (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
      foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R)
    (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
      ListSoundness.goodIndexedEvent Good LocalBad R)
  change
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ + L * δBad + L ^ (2 : ℕ) * (2 / (Fintype.card F : ℝ)) +
        L * δLocal
  nlinarith

/--
Full DHK verifier product bound with the QF local-bad term bounded by the
paper's candidate dichotomy.

For each selected folded linear candidate, either the transported word is not
a quadratic-Hadamard encoding of its linear block, so the multiplication-test
zero event has probability at most `2 / |F|`, or it is the quadratic-Hadamard
encoding of an invalid initial proof, so the initial-verifier zero event has
probability at most `2 / |F|`. This is the combined form used in the paper
after DHK Lemmas 6.11 and 6.12.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_qfDichotomy
    {Instance Proof : Type*}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    {δ δBad : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → Prop)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hLocalDichotomy :
      ∀ i, i ∈ Good →
        (foldedConcreteCandidateVector coord i ≠
            quadraticHadamardVector
              (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∧
          ∀ R, LocalBad i R → foldedConcreteCandidateMulZeroEvent coord i R) ∨
        (∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i =
              quadraticHadamardVector (V.proofVector π) ∧
            ∀ R, LocalBad i R →
              foldedConcreteCandidateInitialZeroEvent coord i V inst R))
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  classical
  have hLocal :
      ∀ i, i ∈ Good → eventProb (LocalBad i) ≤
        2 / (Fintype.card F : ℝ) := by
    intro i hi
    rcases hLocalDichotomy i hi with hmul | hinit
    · exact
        fullVerifierLocalBad_le_mulZero_of_subset
          (F := F) (m := m) (Rand := Rand) coord i
          (LocalBad i) hmul.2 hmul.1
    · rcases hinit with ⟨π, hinvalid, hvec, hsubset⟩
      exact
        fullVerifierLocalBad_le_initialZero_of_subset
          (F := F) (m := m) (coord := coord) i V
          (inst := inst) (π := π) (LocalBad i) hsubset hinvalid hvec
  exact
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_budget
      (F := F) (m := m) f A
      (δBad := δBad) (δLocal := 2 / (Fintype.card F : ℝ))
      hf hm hδ_pos hδ_le_one hfield_power hDir
      Good LocalBad hBad hLocal
      hδBad_nonneg (by positivity)

end

end Hadamard
end PCP.DHK
