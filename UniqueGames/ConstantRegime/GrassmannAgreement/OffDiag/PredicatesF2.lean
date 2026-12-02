import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.LiftF2
import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.HighConsistencyF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairFailureF2

/-!
# Split off-diagonal predicates

This file implements the predicate split for the binary off-diagonal sampler.
The lower-face consistency predicate is used for descent, while the
upper-witness predicate is used for lifting explanations back to the upper patch.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section Predicates

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/-- Uniform mass on the explicit off-diagonal sampler. -/
def grassmannOffDiagMass {k : ℕ}
    [Fintype (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k)]
    (P : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k → Prop)
    [DecidablePred P] : ℝ :=
  finitePredicateMass P

/--
The upper-witness predicate: both sampled lower faces are restrictions of the sampled upper
patch label.
-/
def grassmannOffDiagLiftGood {k : ℕ}
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k) : Prop :=
  grassmannGoodFace F2 V (r := k - 1) (k := k) f g s.patch s.faces.left ∧
    grassmannGoodFace F2 V (r := k - 1) (k := k) f g s.patch s.faces.right

/-- The lower-face consistency predicate on an off-diagonal sample. -/
def grassmannOffDiagFaceConsistent {k : ℕ}
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k) : Prop :=
  grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
    s.patch s.faces.left s.faces.right

/-- Upper-witness goodness implies lower-face consistency, never conversely in general. -/
theorem grassmannOffDiagLiftGood_implies_faceConsistent {k : ℕ}
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k) :
    grassmannOffDiagLiftGood f g s →
      grassmannOffDiagFaceConsistent g s := by
  intro h
  exact grassmann_good_faces_consistent F2 V f g s.patch s.faces.left s.faces.right
    h.1 h.2

/-- Off-diagonal face-consistency mass dominates off-diagonal lift-good mass. -/
theorem grassmannOffDiagMass_faceConsistent_ge_liftGood {k : ℕ}
    [Fintype (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k)]
    [Nonempty (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [DecidablePred (grassmannOffDiagLiftGood f g)]
    [DecidablePred (grassmannOffDiagFaceConsistent g)] :
    grassmannOffDiagMass (V := V) (k := k) (grassmannOffDiagLiftGood f g) ≤
      grassmannOffDiagMass (V := V) (k := k) (grassmannOffDiagFaceConsistent g) := by
  exact finitePredicateMass_mono
    (fun s hs => grassmannOffDiagLiftGood_implies_faceConsistent f g s hs)

/-- The failure indicator of an off-diagonal predicate is one minus its success mass. -/
lemma grassmannOffDiagFailureMass_eq_one_sub_mass {k : ℕ}
    [Fintype (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k)]
    [Nonempty (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k)]
    (P : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k → Prop)
    [DecidablePred P] :
    Probability.avg (fun s => if P s then (0 : ℝ) else 1) =
      1 - grassmannOffDiagMass (V := V) (k := k) P := by
  unfold grassmannOffDiagMass finitePredicateMass
  calc
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if P s then (0 : ℝ) else 1)
        =
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        1 - if P s then (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro s
        by_cases hs : P s <;> simp [hs]
    _ =
      1 - Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if P s then (1 : ℝ) else 0) := by
        exact finiteAvg_one_sub _

end Predicates

section Marginals

variable {V : Type*} [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_offDiagPredicates : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_offDiagPredicates : NeZero 2 :=
  ⟨by decide⟩

/-- Cardinality of the binary off-diagonal face fiber over a fixed `k`-patch. -/
theorem offDiagFaces_card_F2 {k : ℕ} (hk : 2 ≤ k)
    (W : GrassmannSubspace F2 V k)
    [Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)] :
    Fintype.card (OffDiagFaces (𝔽 := F2) (V := V) k W) =
      (2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) := by
  classical
  have hface :
      Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) = 2 ^ k - 1 :=
    grassmann_hyperplane_count_F2 V (le_trans (by norm_num : 1 ≤ 2) hk) W
  calc
    Fintype.card (OffDiagFaces (𝔽 := F2) (V := V) k W)
        =
      Fintype.card
        (OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W)) := by
        exact Fintype.card_congr
          (offDiagFacesEquivOrderedDistinctPair (𝔽 := F2) (V := V) W)
    _ =
      Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) *
          Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) -
        Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) := by
        exact orderedDistinctPair_card_eq
          (GrassmannFaceUnder F2 V (r := k - 1) W)
    _ = (2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) := by
        rw [hface]

/-- The left sampled face under the off-diagonal sampler has the ordinary incidence marginal. -/
theorem grassmannOffDiagSampler_leftFace_avg_F2 {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (F : ∀ W : GrassmannSubspace F2 V k,
      GrassmannFaceUnder F2 V (r := k - 1) W → ℝ) :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      F s.patch s.faces.left) =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W => F W S)) := by
  classical
  let n : ℕ := (2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1)
  have :
      ∀ W : GrassmannSubspace F2 V k,
        Nonempty (OffDiagFaces (𝔽 := F2) (V := V) k W) := by
    intro W
    exact offDiagFaces_nonempty_F2 (V := V) hk W
  have hcard :
      ∀ W : GrassmannSubspace F2 V k,
        Fintype.card (OffDiagFaces (𝔽 := F2) (V := V) k W) = n := by
    intro W
    exact offDiagFaces_card_F2 (V := V) hk W
  have hface_card :
      ∀ W : GrassmannSubspace F2 V k,
        1 < Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) := by
    intro W
    rw [grassmann_hyperplane_count_F2 V (le_trans (by norm_num : 1 ≤ 2) hk) W]
    exact two_pow_sub_one_gt_one hk
  calc
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        F s.patch s.faces.left)
        =
      Probability.avg
        (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
          OffDiagFaces (𝔽 := F2) (V := V) k W) =>
            F s.1 s.2.left) := by
        rw [← avg_comp_equiv
          (GrassmannOffDiagSampler.equivSigma (𝔽 := F2) (V := V) k)
          (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W) =>
              F s.1 s.2.left)]
        rfl
    _ =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun faces : OffDiagFaces (𝔽 := F2) (V := V) k W =>
          F W faces.left)) := by
        exact avg_sigma_of_fiber_card_const
          (α := GrassmannSubspace F2 V k)
          (β := fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W)
          n hcard
          (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W) =>
              F s.1 s.2.left)
    _ =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun p :
            OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
          F W p.1.1)) := by
        apply Probability.avg_eq_of_const
        intro W
        rw [← avg_comp_equiv
          (offDiagFacesEquivOrderedDistinctPair (𝔽 := F2) (V := V) W)
          (fun p : OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
            F W p.1.1)]
        rfl
    _ =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W => F W S)) := by
        apply Probability.avg_eq_of_const
        intro W
        have : Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W) := by
          rcases Fintype.exists_pair_of_one_lt_card (hface_card W) with ⟨S, _T, _hST⟩
          exact ⟨S⟩
        exact avg_orderedDistinctPair_fst
          (GrassmannFaceUnder F2 V (r := k - 1) W) (hface_card W) (F W)

/-- The right sampled face under the off-diagonal sampler has the ordinary incidence marginal. -/
theorem grassmannOffDiagSampler_rightFace_avg_F2 {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (F : ∀ W : GrassmannSubspace F2 V k,
      GrassmannFaceUnder F2 V (r := k - 1) W → ℝ) :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      F s.patch s.faces.right) =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W => F W S)) := by
  classical
  let n : ℕ := (2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1)
  have :
      ∀ W : GrassmannSubspace F2 V k,
        Nonempty (OffDiagFaces (𝔽 := F2) (V := V) k W) := by
    intro W
    exact offDiagFaces_nonempty_F2 (V := V) hk W
  have hcard :
      ∀ W : GrassmannSubspace F2 V k,
        Fintype.card (OffDiagFaces (𝔽 := F2) (V := V) k W) = n := by
    intro W
    exact offDiagFaces_card_F2 (V := V) hk W
  have hface_card :
      ∀ W : GrassmannSubspace F2 V k,
        1 < Fintype.card (GrassmannFaceUnder F2 V (r := k - 1) W) := by
    intro W
    rw [grassmann_hyperplane_count_F2 V (le_trans (by norm_num : 1 ≤ 2) hk) W]
    exact two_pow_sub_one_gt_one hk
  calc
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        F s.patch s.faces.right)
        =
      Probability.avg
        (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
          OffDiagFaces (𝔽 := F2) (V := V) k W) =>
            F s.1 s.2.right) := by
        rw [← avg_comp_equiv
          (GrassmannOffDiagSampler.equivSigma (𝔽 := F2) (V := V) k)
          (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W) =>
              F s.1 s.2.right)]
        rfl
    _ =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun faces : OffDiagFaces (𝔽 := F2) (V := V) k W =>
          F W faces.right)) := by
        exact avg_sigma_of_fiber_card_const
          (α := GrassmannSubspace F2 V k)
          (β := fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W)
          n hcard
          (fun s : Sigma (fun W : GrassmannSubspace F2 V k =>
            OffDiagFaces (𝔽 := F2) (V := V) k W) =>
              F s.1 s.2.right)
    _ =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun p :
            OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
          F W p.1.2)) := by
        apply Probability.avg_eq_of_const
        intro W
        rw [← avg_comp_equiv
          (offDiagFacesEquivOrderedDistinctPair (𝔽 := F2) (V := V) W)
          (fun p : OrderedDistinctPair (GrassmannFaceUnder F2 V (r := k - 1) W) =>
            F W p.1.2)]
        rfl
    _ =
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W => F W S)) := by
        apply Probability.avg_eq_of_const
        intro W
        have : Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W) := by
          rcases Fintype.exists_pair_of_one_lt_card (hface_card W) with ⟨S, _T, _hST⟩
          exact ⟨S⟩
        exact avg_orderedDistinctPair_snd
          (GrassmannFaceUnder F2 V (r := k - 1) W) (hface_card W) (F W)

end Marginals

section LiftGoodMass

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/--
Under the explicit off-diagonal sampler, lift-good failure is bounded by the union of the two
ordinary incidence failures.
-/
theorem grassmannOffDiagLiftGood_failureMass_le_two_mul_incidenceFailure_F2 {k : ℕ}
    (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [∀ W S,
      Decidable (grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S)]
    [DecidablePred (grassmannOffDiagLiftGood f g)] :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) ≤
      2 * Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
          if grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S then
            (0 : ℝ)
          else 1)) := by
  classical
  have hpointwise :
      ∀ s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k,
        (if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) ≤
          (if grassmannGoodFace F2 V (r := k - 1) (k := k) f g
              s.patch s.faces.left then (0 : ℝ) else 1) +
            (if grassmannGoodFace F2 V (r := k - 1) (k := k) f g
              s.patch s.faces.right then (0 : ℝ) else 1) := by
    intro s
    by_cases hleft :
        grassmannGoodFace F2 V (r := k - 1) (k := k) f g s.patch s.faces.left
    · by_cases hright :
        grassmannGoodFace F2 V (r := k - 1) (k := k) f g s.patch s.faces.right
      · simp [grassmannOffDiagLiftGood, hleft, hright]
      · simp [grassmannOffDiagLiftGood, hleft, hright]
    · by_cases hright :
        grassmannGoodFace F2 V (r := k - 1) (k := k) f g s.patch s.faces.right
      · simp [grassmannOffDiagLiftGood, hleft, hright]
      · simp [grassmannOffDiagLiftGood, hleft, hright]
  have hle :
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) ≤
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          (if grassmannGoodFace F2 V (r := k - 1) (k := k) f g
              s.patch s.faces.left then (0 : ℝ) else 1) +
            (if grassmannGoodFace F2 V (r := k - 1) (k := k) f g
              s.patch s.faces.right then (0 : ℝ) else 1)) :=
    finiteAvg_le_of_forall_le hpointwise
  rw [finiteAvg_add] at hle
  rw [grassmannOffDiagSampler_leftFace_avg_F2 (V := V) (k := k) hk
      (fun W S =>
        if grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S then
          (0 : ℝ)
        else 1),
    grassmannOffDiagSampler_rightFace_avg_F2 (V := V) (k := k) hk
      (fun W S =>
        if grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S then
          (0 : ℝ)
        else 1)] at hle
  simpa [two_mul] using hle

variable [FiniteDimensional F2 V]

theorem offDiagLiftGoodFailureMass_le_two_mul_of_incidenceAgreement {k : ℕ}
    (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [∀ W S,
      Decidable (grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S)]
    [DecidablePred (grassmannOffDiagLiftGood f g)]
    {ε : ℝ}
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := k - 1) f g) :
    Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
      if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) ≤ 2 * ε := by
  have hsampler :=
    grassmannOffDiagLiftGood_failureMass_le_two_mul_incidenceFailure_F2
      (V := V) (k := k) hk f g
  have hinc_fail :=
    grassmannIncidenceFailureMass_le_of_incidenceAgreement_ge
      (V := V) (j := k) f g hinc
  nlinarith

/-- Stronger unconditional-marginal form of the off-diagonal lift-good lower bound. -/
theorem offDiagLiftGoodMass_ge_one_sub_two_mul_of_incidenceAgreement {k : ℕ}
    (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [∀ W S,
      Decidable (grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S)]
    [DecidablePred (grassmannOffDiagLiftGood f g)]
    {ε : ℝ}
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := k - 1) f g) :
    1 - 2 * ε ≤
      grassmannOffDiagMass (V := V) (k := k) (grassmannOffDiagLiftGood f g) := by
  classical
  have : Nonempty (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k) := by
    rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W⟩
    rcases offDiagFaces_nonempty_F2 (V := V) hk W with ⟨faces⟩
    exact ⟨⟨W, faces⟩⟩
  have hfail :=
    offDiagLiftGoodFailureMass_le_two_mul_of_incidenceAgreement
      (V := V) (k := k) hk f g hinc
  rw [grassmannOffDiagFailureMass_eq_one_sub_mass
    (V := V) (k := k) (grassmannOffDiagLiftGood f g)] at hfail
  linarith

/--
Paper-shaped conditional off-diagonal lift-good mass.  This keeps Rao's displayed
`1 - 2ε/(1-Δ_k)` form, although the explicit sampler marginal proof above is stronger.
-/
theorem offDiagLiftGoodMass_ge_of_incidenceAgreement {k : ℕ}
    (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [∀ W S,
      Decidable (grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S)]
    [DecidablePred (grassmannOffDiagLiftGood f g)]
    {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := k - 1) f g) :
    1 - (2 * ε / (1 - grassmannDiagonalMass 2 k)) ≤
      grassmannOffDiagMass (V := V) (k := k) (grassmannOffDiagLiftGood f g) := by
  have hstrong :=
    offDiagLiftGoodMass_ge_one_sub_two_mul_of_incidenceAgreement
      (V := V) (k := k) hk f g hinc
  have hdiag_nonneg :
      0 ≤ grassmannDiagonalMass 2 k :=
    grassmannDiagonalMass_nonneg (q := 2) (k := k) (by norm_num)
      (le_trans (by norm_num : 1 ≤ 2) hk)
  have hdiag_lt_one :
      grassmannDiagonalMass 2 k < 1 :=
    grassmannDiagonalMass_lt_one (q := 2) (k := k) (by norm_num) hk
  have hden_pos : 0 < 1 - grassmannDiagonalMass 2 k := by
    linarith
  have hfrac :
      2 * ε ≤ 2 * ε / (1 - grassmannDiagonalMass 2 k) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hleft :
      1 - (2 * ε / (1 - grassmannDiagonalMass 2 k)) ≤ 1 - 2 * ε := by
    linarith
  exact le_trans hleft hstrong

theorem offDiagFaceConsistentMass_ge_of_incidenceAgreement {k : ℕ}
    (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [∀ W S,
      Decidable (grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S)]
    [DecidablePred (grassmannOffDiagLiftGood f g)]
    [∀ W S T,
      Decidable (grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T)]
    [DecidablePred (grassmannOffDiagFaceConsistent g)]
    {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := k - 1) f g) :
    1 - (2 * ε / (1 - grassmannDiagonalMass 2 k)) ≤
      grassmannOffDiagMass (V := V) (k := k) (grassmannOffDiagFaceConsistent g) := by
  classical
  have : Nonempty (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k) := by
    rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W⟩
    rcases offDiagFaces_nonempty_F2 (V := V) hk W with ⟨faces⟩
    exact ⟨⟨W, faces⟩⟩
  exact le_trans
    (offDiagLiftGoodMass_ge_of_incidenceAgreement
      (V := V) (k := k) hk f g hε0 hinc)
    (grassmannOffDiagMass_faceConsistent_ge_liftGood
      (V := V) (k := k) f g)

/--
Off-diagonal lift-good is the right predicate for the upward lift: if most off-diagonal
samples have both lower faces witnessed by the upper label, and most lower faces are explained
by `ell`, then most upper patches are explained by `ell`.
-/
theorem lift_explainedMass_one_dimension_of_offDiagLiftGood {k : ℕ}
    (hk : 2 ≤ k)
    [DecidableEq (V →ₗ[F2] F2)]
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (ell : V →ₗ[F2] F2)
    [DecidablePred
      (grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2)))]
    [DecidablePred
      (grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)))]
    [∀ W S,
      Decidable (grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S)]
    [DecidablePred (grassmannOffDiagLiftGood f g)]
    {δ μ : ℝ}
    (hlift :
      1 - δ ≤ grassmannOffDiagMass (V := V) (k := k) (grassmannOffDiagLiftGood f g))
    (hlower :
      1 - μ ≤ grassmannPatchExplainedMass g ({ell} : Finset (V →ₗ[F2] F2))) :
    1 - (δ + 2 * μ) ≤
      grassmannPatchExplainedMass f ({ell} : Finset (V →ₗ[F2] F2)) := by
  classical
  have : Nonempty (GrassmannOffDiagSampler (𝔽 := F2) (V := V) k) := by
    rcases (inferInstance : Nonempty (GrassmannSubspace F2 V k)) with ⟨W⟩
    rcases offDiagFaces_nonempty_F2 (V := V) hk W with ⟨faces⟩
    exact ⟨⟨W, faces⟩⟩
  have hupper_of_sample :
      ∀ s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k,
        grassmannOffDiagLiftGood f g s →
        grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
          s.faces.left.1 →
        grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
          s.faces.right.1 →
        grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)) s.patch := by
    intro s hliftGood hleft hright
    rcases hliftGood with ⟨hleftGood, hrightGood⟩
    rcases hleft with ⟨ellLeft, hellLeft_mem, hellLeft⟩
    rcases hright with ⟨ellRight, hellRight_mem, hellRight⟩
    rw [Finset.mem_singleton] at hellLeft_mem
    rw [Finset.mem_singleton] at hellRight_mem
    subst ellLeft
    subst ellRight
    exact ⟨ell, Finset.mem_singleton_self ell,
      grassmannPatchExplained_of_good_distinct_hyperplaneFaces
        f g ell s.patch s.faces.left s.faces.right s.faces.distinct
        hleftGood hrightGood hellLeft hellRight⟩
  have hlift_fail :
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) ≤ δ := by
    rw [grassmannOffDiagFailureMass_eq_one_sub_mass
      (V := V) (k := k) (grassmannOffDiagLiftGood f g)]
    linarith
  have hlower_fail :
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
          if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2)) S.1 then
            (0 : ℝ)
          else 1)) ≤ μ := by
    exact grassmannLowerExplainedFailureMass_underHyperplanes_le_of_patchMass_ge
      (V := V) (j := k) g ({ell} : Finset (V →ₗ[F2] F2)) hlower
  have hleft_lower_fail :
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
            s.faces.left.1 then
          (0 : ℝ)
        else 1) ≤ μ := by
    rw [grassmannOffDiagSampler_leftFace_avg_F2 (V := V) (k := k) hk
      (fun _W S =>
        if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2)) S.1 then
          (0 : ℝ)
        else 1)]
    exact hlower_fail
  have hright_lower_fail :
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
            s.faces.right.1 then
          (0 : ℝ)
        else 1) ≤ μ := by
    rw [grassmannOffDiagSampler_rightFace_avg_F2 (V := V) (k := k) hk
      (fun _W S =>
        if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2)) S.1 then
          (0 : ℝ)
        else 1)]
    exact hlower_fail
  have hpointwise :
      ∀ s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k,
        (if grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2))
            s.patch then (0 : ℝ) else 1) ≤
          (if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) +
            (if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                s.faces.left.1 then (0 : ℝ) else 1) +
              (if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                s.faces.right.1 then (0 : ℝ) else 1) := by
    intro s
    by_cases hupper :
        grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)) s.patch
    · by_cases hliftGood : grassmannOffDiagLiftGood f g s <;>
        by_cases hleft :
          grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
            s.faces.left.1 <;>
        by_cases hright :
          grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
            s.faces.right.1 <;>
        norm_num [hupper, hliftGood, hleft, hright]
    · by_cases hliftGood : grassmannOffDiagLiftGood f g s
      · by_cases hleft :
          grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
            s.faces.left.1
        · by_cases hright :
            grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
              s.faces.right.1
          · exact False.elim (hupper (hupper_of_sample s hliftGood hleft hright))
          · simp [hupper, hliftGood, hleft, hright]
        · by_cases hright :
            grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
              s.faces.right.1 <;>
            simp [hupper, hliftGood, hleft, hright]
      · by_cases hleft :
          grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
            s.faces.left.1 <;>
        by_cases hright :
          grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
            s.faces.right.1 <;>
        simp [hupper, hliftGood, hleft, hright]
  have hupper_fail_le :
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2))
            s.patch then (0 : ℝ) else 1) ≤
        δ + 2 * μ := by
    have hle :
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2))
              s.patch then (0 : ℝ) else 1) ≤
          Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
            (if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) +
              (if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                  s.faces.left.1 then (0 : ℝ) else 1) +
                (if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                  s.faces.right.1 then (0 : ℝ) else 1)) :=
      finiteAvg_le_of_forall_le hpointwise
    have hsum :
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          (if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) +
            (if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                s.faces.left.1 then (0 : ℝ) else 1) +
              (if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                s.faces.right.1 then (0 : ℝ) else 1)) =
          Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
            if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) +
            Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
              if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                  s.faces.left.1 then (0 : ℝ) else 1) +
              Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
                if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                    s.faces.right.1 then (0 : ℝ) else 1) := by
      rw [finiteAvg_add, finiteAvg_add]
    calc
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2))
              s.patch then (0 : ℝ) else 1)
          ≤
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          (if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) +
            (if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                s.faces.left.1 then (0 : ℝ) else 1) +
              (if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                s.faces.right.1 then (0 : ℝ) else 1)) := hle
      _ =
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannOffDiagLiftGood f g s then (0 : ℝ) else 1) +
          Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
            if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                s.faces.left.1 then (0 : ℝ) else 1) +
            Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
              if grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2))
                  s.faces.right.1 then (0 : ℝ) else 1) := hsum
      _ ≤ δ + 2 * μ := by
        nlinarith
  have hpatch_mass :
      grassmannOffDiagMass (V := V) (k := k)
        (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)) s.patch) =
        grassmannPatchExplainedMass f ({ell} : Finset (V →ₗ[F2] F2)) := by
    unfold grassmannOffDiagMass grassmannPatchExplainedMass finitePredicateMass
    calc
      Probability.avg (fun x : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)) x.patch then
            (1 : ℝ)
          else 0)
          =
        Probability.avg (fun x : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)) x.patch then
            (1 : ℝ)
          else 0) := rfl
      _ =
        Probability.avg (fun W : GrassmannSubspace F2 V k =>
          if grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)) W then
            (1 : ℝ)
          else 0) := by
          simpa [finitePredicateMass] using
            grassmannOffDiagSampler_patch_uniform_F2 (V := V) (k := k) hk
              (fun W : GrassmannSubspace F2 V k =>
                grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)) W)
  have hupper_fail_eq :
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        if grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2))
            s.patch then (0 : ℝ) else 1) =
        1 - grassmannPatchExplainedMass f ({ell} : Finset (V →ₗ[F2] F2)) := by
    rw [grassmannOffDiagFailureMass_eq_one_sub_mass (V := V) (k := k)
      (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
        grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)) s.patch)]
    rw [hpatch_mass]
  rw [hupper_fail_eq] at hupper_fail_le
  linarith

/--
Paper-shaped one-step lift using incidence agreement for the lift-good mass and lower explained
mass for the two sampled lower faces.
-/
theorem lift_explainedMass_one_dimension_of_incidenceAgreement {k : ℕ}
    (hk : 2 ≤ k)
    [DecidableEq (V →ₗ[F2] F2)]
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k,
      Fintype (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ W : GrassmannSubspace F2 V k,
      DecidableEq (GrassmannFaceUnder F2 V (r := k - 1) W)]
    [∀ S : GrassmannSubspace F2 V (k - 1),
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (ell : V →ₗ[F2] F2)
    [DecidablePred
      (grassmannPatchExplainedByList g ({ell} : Finset (V →ₗ[F2] F2)))]
    [DecidablePred
      (grassmannPatchExplainedByList f ({ell} : Finset (V →ₗ[F2] F2)))]
    [∀ W S,
      Decidable (grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S)]
    [DecidablePred (grassmannOffDiagLiftGood f g)]
    {ε μ : ℝ}
    (hε0 : 0 ≤ ε)
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := k - 1) f g)
    (hlower :
      1 - μ ≤ grassmannPatchExplainedMass g ({ell} : Finset (V →ₗ[F2] F2))) :
    1 - (2 * ε / (1 - grassmannDiagonalMass 2 k) + 2 * μ) ≤
      grassmannPatchExplainedMass f ({ell} : Finset (V →ₗ[F2] F2)) := by
  exact lift_explainedMass_one_dimension_of_offDiagLiftGood
    (V := V) (k := k) hk f g ell
    (δ := 2 * ε / (1 - grassmannDiagonalMass 2 k)) (μ := μ)
    (offDiagLiftGoodMass_ge_of_incidenceAgreement
      (V := V) (k := k) hk f g hε0 hinc)
    hlower

/-- The split lift error is no worse than the older bundled lift error when `diag ≥ 0`. -/
lemma splitLiftError_le_highConsistencyLiftError
    {diag ε μ : ℝ} (hdiag_nonneg : 0 ≤ diag) (hdiag_lt_one : diag < 1)
    (hμ0 : 0 ≤ μ) :
    2 * ε / (1 - diag) + 2 * μ ≤ highConsistencyLiftError diag ε μ := by
  unfold highConsistencyLiftError
  have hden_pos : 0 < 1 - diag := by
    linarith
  have hμ :
      2 * μ ≤ 2 * μ / (1 - diag) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hsplit :
      2 * (ε + μ) / (1 - diag) =
        2 * ε / (1 - diag) + 2 * μ / (1 - diag) := by
    ring
  rw [hsplit]
  nlinarith

end LiftGoodMass

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
