import PCP.DHK.Hadamard.LocalConsistency
import PCP.DHK.Hadamard.ConstraintQueries

/-!
# The good candidate set `L*` for Hadamard soundness

The set `L*` of the proof of DHK Lemma 6.10 (Dinur–Harsha–Kindler, distributional soundness of the
Hadamard decoder), for the quadratic-constraint initial verifier: a heavy linear candidate is good
when its coefficient vector is the quadratic-Hadamard encoding of a vector satisfying the quadratic
constraints of the instance (`validQHGoodCandidates`). Every candidate outside `L*` is then in one
of the two cases of DHK Lemma 6.12 (`badCandidateBranch_of_not_mem_validQHGoodCandidates`).

With this `L*`, the file proves the bound on the bad event of Lemma 6.10 on the full verifier
randomness, assuming that the relevant local-view disagreements force the plane oracle to differ
from the candidate's restriction to the sampled plane, and in the coarse form `3δ` when
`1 / |F| ≤ δ⁸ / 16`.
-/

namespace PCP.DHK
namespace Hadamard

open scoped BigOperators

noncomputable section

variable {ι F Constraint Instance : Type*} {m : ℕ}

namespace QuadraticConstraintGoodCandidates
open Codes.Hadamard Probability

variable [Fintype ι] [DecidableEq ι]
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Constraint] [DecidableEq Constraint]
variable [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]

/--
If `0 < δ ≤ 1` and `qInv ≤ δ⁸ / 16`, then

`2δ + (2 / δ³)(3 qInv) + (2 / δ³)² (2 qInv) + (2 / δ³) qInv ≤ 3δ`.

With `qInv = 1 / |F|`, this absorbs the bad-candidate, collision and local-consistency terms of
the Hadamard union bound into one extra `δ`.
-/
theorem planeConsistencyErrorBudget_le_three_delta
    {δ qInv : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hq : qInv ≤ δ ^ (8 : ℕ) / 16) :
    2 * δ +
        (2 / δ ^ (3 : ℕ)) * (2 * qInv + qInv) +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) * (2 * qInv) +
            (2 / δ ^ (3 : ℕ)) * qInv
      ≤ 3 * δ := by
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hδ3_pos : 0 < δ ^ (3 : ℕ) := by positivity
  have hδ6_pos : 0 < δ ^ (6 : ℕ) := by positivity
  have hq8 : 8 * qInv ≤ δ ^ (8 : ℕ) / 2 := by nlinarith
  have hlinear :
      (2 / δ ^ (3 : ℕ)) * (2 * qInv + qInv) +
          (2 / δ ^ (3 : ℕ)) * qInv ≤ δ / 2 := by
    calc
      (2 / δ ^ (3 : ℕ)) * (2 * qInv + qInv) +
          (2 / δ ^ (3 : ℕ)) * qInv
          = 8 * qInv / δ ^ (3 : ℕ) := by ring
      _ ≤ (δ ^ (8 : ℕ) / 2) / δ ^ (3 : ℕ) := by
          exact div_le_div_of_nonneg_right hq8 hδ3_pos.le
      _ = δ ^ (5 : ℕ) / 2 := by
          field_simp [ne_of_gt hδ_pos]
      _ ≤ δ / 2 := by
          have hδ4_le_one : δ ^ (4 : ℕ) ≤ 1 :=
            pow_le_one₀ (n := 4) hδ_nonneg hδ_le_one
          have hδ5_le : δ ^ (5 : ℕ) ≤ δ := by
            calc
              δ ^ (5 : ℕ) = δ * δ ^ (4 : ℕ) := by ring
              _ ≤ δ * 1 := by
                  exact mul_le_mul_of_nonneg_left hδ4_le_one hδ_nonneg
              _ = δ := by ring
          nlinarith
  have hquadratic :
      (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) * (2 * qInv) ≤ δ / 2 := by
    calc
      (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) * (2 * qInv)
          = 8 * qInv / δ ^ (6 : ℕ) := by ring
      _ ≤ (δ ^ (8 : ℕ) / 2) / δ ^ (6 : ℕ) := by
          exact div_le_div_of_nonneg_right hq8 hδ6_pos.le
      _ = δ ^ (2 : ℕ) / 2 := by
          field_simp [ne_of_gt hδ_pos]
      _ ≤ δ / 2 := by
          have hδ2_le : δ ^ (2 : ℕ) ≤ δ := by
            calc
              δ ^ (2 : ℕ) = δ * δ := by ring
              _ ≤ δ * 1 := by
                  exact mul_le_mul_of_nonneg_left hδ_le_one hδ_nonneg
              _ = δ := by ring
          nlinarith
  nlinarith

/-- The first-coordinate block of the coefficient vector of a candidate: the proof vector it
would encode. -/
def candidateProofVector
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ) : ι → F :=
  fun k => foldedConcreteCandidateVector coord i (Sum.inl k)

/--
The set `L*`: heavy linear candidates whose coefficient vector is the quadratic-Hadamard encoding
of its first-coordinate block, and that block satisfies the quadratic constraints of `inst`.
-/
def validQHGoodCandidates
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (δ : ℝ) :
    Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ) := by
  classical
  exact
    Finset.univ.filter fun i =>
      (system inst).validVector (candidateProofVector (F := F) (m := m) coord i) ∧
        foldedConcreteCandidateVector coord i =
          quadraticHadamardVector (candidateProofVector (F := F) (m := m) coord i)

omit [Fintype Constraint] [DecidableEq Constraint]
  [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)] in
/--
Membership in `validQHGoodCandidates`: the first-coordinate block is valid and the coefficient
vector is its quadratic-Hadamard encoding.
-/
theorem mem_validQHGoodCandidates_iff
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ) :
    i ∈ validQHGoodCandidates (F := F) (m := m) coord system inst f δ ↔
      (system inst).validVector (candidateProofVector (F := F) (m := m) coord i) ∧
        foldedConcreteCandidateVector coord i =
          quadraticHadamardVector (candidateProofVector (F := F) (m := m) coord i) := by
  classical
  simp [validQHGoodCandidates]

omit [Fintype Constraint] [DecidableEq Constraint]
  [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)] in
/--
A candidate outside `L*` is in one of the two cases of DHK Lemma 6.12: its coefficient vector is not
a quadratic-Hadamard codeword, or it is the encoding of a vector violating some constraint.
-/
theorem badCandidateBranch_of_not_mem_validQHGoodCandidates
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (hi :
      i ∉ validQHGoodCandidates (F := F) (m := m) coord system inst f δ) :
    foldedConcreteCandidateVector coord i ≠
        quadraticHadamardVector (candidateProofVector (F := F) (m := m) coord i) ∨
      ∃ π : ι → F,
        ¬ (system inst).validVector π ∧
          foldedConcreteCandidateVector coord i = quadraticHadamardVector π := by
  classical
  by_cases hqh :
      foldedConcreteCandidateVector coord i =
        quadraticHadamardVector (candidateProofVector (F := F) (m := m) coord i)
  · refine Or.inr ⟨candidateProofVector (F := F) (m := m) coord i, ?_, hqh⟩
    intro hvalid
    exact hi
      ((mem_validQHGoodCandidates_iff
        (F := F) (m := m) coord system inst i).2 ⟨hvalid, hqh⟩)
  · exact Or.inl hqh

/--
The bound on the bad event of DHK Lemma 6.10 with `L* = validQHGoodCandidates`:

`2δ + (2 / δ³)(2 / |F| + 1 / |F|) + (2 / δ³)² · 2 / |F| + (2 / δ³) δLocal`.

Besides the hypotheses of the folded list bound and a bound `δLocal` on the local-bad events of
good candidates, it assumes, for candidates outside `L*` on accepting samples where they explain
the point value, that the local view passes both checks (`hBadCandidateViewAccepts`) and that a
disagreement of the local view with the candidate forces the plane oracle to differ from the
candidate's restriction to the sampled plane (`hBadPlaneMismatch`).
-/
theorem paperBadEvent_prob_le_of_validQHGoodCandidates_planeConsistency
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δLocal : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (FullAccept :
      FoldedConcreteQFVerifierSample ι F m (Constraint → F) → Prop)
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m (Constraint → F) → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m (Constraint → F) →
          HadLintest.HadAmbient F m → F)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hBadCandidateViewAccepts :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteQFViewAccepts coord (localView i R)
              (QuadraticConstraintQueries.initialVerifier (F := F) system) inst R)
    (hBadPlaneMismatch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteCandidateQFViewDisagrees
              (F := F) (m := m) (Rand := Constraint → F) coord i
              (QuadraticConstraintQueries.initialVerifier (F := F) system) inst
              (localView i) R →
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y))
    (hLocal :
      ∀ i,
        i ∈ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          eventProb (LocalBad i) ≤ δLocal)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Constraint → F) f FullAccept
          (validQHGoodCandidates (F := F) (m := m) coord system inst f δ)
          LocalBad)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) *
          (2 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  classical
  have : Nonempty (Constraint → F) := ⟨fun _ => 0⟩
  refine
    foldedConcreteFullVerifierPaperBadEvent_prob_le_of_badCandidatePlaneConsistency
      (F := F) (m := m) (Rand := Constraint → F) coord
      (QuadraticConstraintQueries.initialVerifier (F := F) system) inst f A
      hf hm hδ_pos hδ_le_one hfield_power hDir FullAccept
      (validQHGoodCandidates (F := F) (m := m) coord system inst f δ)
      LocalBad localView hFullAccept_lintest hBadCandidateViewAccepts ?_
      hBadPlaneMismatch hLocal hδLocal_nonneg
  intro i hi
  change
    foldedConcreteCandidateVector coord i ≠
        quadraticHadamardVector (candidateProofVector (F := F) (m := m) coord i) ∨
      ∃ π : ι → F,
        ¬ (system inst).validVector π ∧
          foldedConcreteCandidateVector coord i = quadraticHadamardVector π
  exact badCandidateBranch_of_not_mem_validQHGoodCandidates
    (F := F) (m := m) coord system inst i hi

/--
The bound of `paperBadEvent_prob_le_of_validQHGoodCandidates_planeConsistency` with
`δLocal = 1 / |F|`, when every local-bad sample of a good candidate has the plane oracle agreeing
with the candidate at the queried point but differing from its restriction to the sampled plane
(`hGoodPlaneMismatch`).
-/
theorem paperBadEvent_prob_le_of_validQHGoodCandidates_allPlaneConsistency
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (FullAccept :
      FoldedConcreteQFVerifierSample ι F m (Constraint → F) → Prop)
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m (Constraint → F) → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m (Constraint → F) →
          HadLintest.HadAmbient F m → F)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hBadCandidateViewAccepts :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteQFViewAccepts coord (localView i R)
              (QuadraticConstraintQueries.initialVerifier (F := F) system) inst R)
    (hBadPlaneMismatch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteCandidateQFViewDisagrees
              (F := F) (m := m) (Rand := Constraint → F) coord i
              (QuadraticConstraintQueries.initialVerifier (F := F) system) inst
              (localView i) R →
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y))
    (hGoodPlaneMismatch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∈ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R, LocalBad i R →
            A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
              A R.lintest.view ≠
                i.1.comp
                  (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Constraint → F) f FullAccept
          (validQHGoodCandidates (F := F) (m := m) coord system inst f δ)
          LocalBad)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) *
          (2 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (1 / (Fintype.card F : ℝ)) := by
  classical
  have hLocal :
      ∀ i,
        i ∈ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          eventProb (LocalBad i) ≤ 1 / (Fintype.card F : ℝ) := by
    intro i hi
    exact
      foldedConcreteLocalBad_prob_le_inv_card_of_planeMismatch
        (F := F) (m := m) (Rand := Constraint → F) A i (LocalBad i)
        (hGoodPlaneMismatch i hi)
  exact
    paperBadEvent_prob_le_of_validQHGoodCandidates_planeConsistency
      (F := F) (m := m) coord system inst f A hf hm hδ_pos hδ_le_one
      hfield_power hDir FullAccept LocalBad localView hFullAccept_lintest
      hBadCandidateViewAccepts hBadPlaneMismatch hLocal
      (div_nonneg (by norm_num) (Nat.cast_nonneg _))

/--
Under the hypotheses of
`paperBadEvent_prob_le_of_validQHGoodCandidates_allPlaneConsistency`, the bad event of DHK
Lemma 6.10 has probability at most `3δ`: the condition `1 / |F| ≤ δ⁸ / 16` that gives the folded
list also absorbs the list-size and Hadamard-distance terms.
-/
theorem paperBadEvent_prob_le_three_delta_of_validQHGoodCandidates_allPlaneConsistency
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (system : Instance → ExternalIngredients.QuadraticConstraintSystem Constraint ι F)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (FullAccept :
      FoldedConcreteQFVerifierSample ι F m (Constraint → F) → Prop)
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m (Constraint → F) → Prop)
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m (Constraint → F) →
          HadLintest.HadAmbient F m → F)
    (hFullAccept_lintest :
      ∀ R, FullAccept R → HadLintest.linTestAccepts f A R.lintest)
    (hBadCandidateViewAccepts :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteQFViewAccepts coord (localView i R)
              (QuadraticConstraintQueries.initialVerifier (F := F) system) inst R)
    (hBadPlaneMismatch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∉ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R, FullAccept R →
            foldedConcreteFullVerifierObserved (m := m) f R =
              foldedConcreteFullVerifierCandidateValue (m := m) (f := f) i R →
            foldedConcreteCandidateQFViewDisagrees
              (F := F) (m := m) (Rand := Constraint → F) coord i
              (QuadraticConstraintQueries.initialVerifier (F := F) system) inst
              (localView i) R →
            A R.lintest.view ≠
              i.1.comp
                (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y))
    (hGoodPlaneMismatch :
      ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
        i ∈ validQHGoodCandidates (F := F) (m := m) coord system inst f δ →
          ∀ R, LocalBad i R →
            A R.lintest.view R.lintest.t = i.1 R.lintest.query ∧
              A R.lintest.view ≠
                i.1.comp
                  (HadLintest.LinTestSample.planeLinearMap R.lintest.z R.lintest.y)) :
    eventProb
        (foldedConcreteFullVerifierPaperBadEvent
          (F := F) (m := m) (Rand := Constraint → F) f FullAccept
          (validQHGoodCandidates (F := F) (m := m) coord system inst f δ)
          LocalBad)
      ≤ 3 * δ := by
  have hmain :=
    paperBadEvent_prob_le_of_validQHGoodCandidates_allPlaneConsistency
      (F := F) (m := m) coord system inst f A hf hm hδ_pos hδ_le_one
      hfield_power hDir FullAccept LocalBad localView hFullAccept_lintest
      hBadCandidateViewAccepts hBadPlaneMismatch hGoodPlaneMismatch
  have hbudget :=
    planeConsistencyErrorBudget_le_three_delta
      (δ := δ) (qInv := 1 / (Fintype.card F : ℝ))
      hδ_pos hδ_le_one hfield_power
  refine hmain.trans ?_
  convert hbudget using 1
  · ring

end QuadraticConstraintGoodCandidates

end

end Hadamard
end PCP.DHK
