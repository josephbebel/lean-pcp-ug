import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.LowerF2
import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.AgreementF2
import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.ExactSplitF2

/-!
# Pair agreement versus standard off-diagonal agreement

The repo's `grassmannPairAgreement` samples a common lower face and then two independent
patches over it, so it includes the diagonal pair.  The standard Grassmann agreement test samples
distinct adjacent patches.  This file records the exact finite bridge between the two samplers.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section FiberSize

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Cardinality of the patch-over fiber above a reference face. -/
def grassmannPatchOverFiberCard {r k : ℕ}
    (S : GrassmannSubspace 𝔽 V r)
    [Fintype (GrassmannPatchOver 𝔽 V (k := k) S)] : ℕ :=
  Fintype.card (GrassmannPatchOver 𝔽 V (k := k) S)

/-- The diagonal probability for two independent patches over a reference face. -/
def grassmannPatchOverDiagonalMass {r k : ℕ}
    (S : GrassmannSubspace 𝔽 V r)
    [Fintype (GrassmannPatchOver 𝔽 V (k := k) S)] : ℝ :=
  1 / (grassmannPatchOverFiberCard (𝔽 := 𝔽) (V := V) (k := k) S : ℝ)

end FiberSize

section FixedBase

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

local instance instFactNatPrimeTwo_pairOffDiagBridge : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_pairOffDiagBridge : NeZero 2 :=
  ⟨by decide⟩

/--
For a fixed `(k-2)` base face, the all-pairs agreement over `(k-1)` patches is the diagonal
mass plus the conditional lower off-diagonal mass.
-/
theorem lowerPairAgreementBaseAvg_eq_diag_add_lowerOffDiagBaseAvg
    {k : ℕ} (hk : 2 ≤ k)
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    (S : GrassmannSubspace F2 V (k - 2))
    [Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
    [DecidableEq (GrassmannFunctional F2 V S)]
    [DecidablePred (fun p : OffDiagPatchesOver (V := V) k S =>
      grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler)]
    (hcard : 1 < Fintype.card
      (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) :
    Probability.avg (fun A : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
      Probability.avg (fun B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
        if grassmannPatchRestriction F2 V g S A =
            grassmannPatchRestriction F2 V g S B then (1 : ℝ) else 0)) =
      1 /
          (Fintype.card
            (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) : ℝ) +
        (1 -
            1 /
              (Fintype.card
                (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) : ℝ)) *
          Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
            if grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler then
              (1 : ℝ) else 0) := by
  classical
  let PatchOverS := GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S
  let C : PatchOverS → PatchOverS → Prop :=
    fun A B =>
      grassmannPatchRestriction F2 V g S A =
        grassmannPatchRestriction F2 V g S B
  have : Nonempty PatchOverS := by
    rcases Fintype.exists_pair_of_one_lt_card hcard with ⟨A, _B, _hAB⟩
    exact ⟨A⟩
  have hsplit :=
    allPairsIndicatorAvg_eq_inv_card_add_offDiag
      (α := PatchOverS) hcard C (by intro A; rfl)
  have hoff :
      Probability.avg (fun p : OrderedDistinctPair PatchOverS =>
        if C p.1.1 p.1.2 then (1 : ℝ) else 0) =
        Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
          if grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler then
            (1 : ℝ) else 0) := by
    rw [← avg_comp_equiv
      (offDiagPatchesOverEquivOrderedDistinctPair (V := V) (k := k) S)
      (fun p : OrderedDistinctPair PatchOverS =>
        if C p.1.1 p.1.2 then (1 : ℝ) else 0)]
    apply Probability.avg_eq_of_const
    intro p
    have hpiff :=
      grassmannLowerOffDiagFaceConsistent_iff_patchRestriction_eq
        (V := V) hk g p
    by_cases hp : grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler
    · have hpC : C p.left p.right := hpiff.1 hp
      simp [C, offDiagPatchesOverEquivOrderedDistinctPair, hp, hpC]
    · have hpC : ¬ C p.left p.right := by
        intro hC
        exact hp (hpiff.2 hC)
      simp [C, offDiagPatchesOverEquivOrderedDistinctPair, hp, hpC]
  simpa [PatchOverS, C, hoff] using hsplit

/--
The lower off-diagonal sampler average is exactly the standard adjacent-pair off-diagonal
agreement value.
-/
theorem grassmannLowerOffDiagFaceConsistent_avg_eq_offDiagAgreement
    {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannLowerOffDiagSampler (V := V) k)]
    [Fintype (GrassmannAdjacentPair F2 V (k - 1) k)]
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [DecidablePred (grassmannLowerOffDiagFaceConsistent (V := V) g)]
    [DecidablePred (grassmannAdjacentPatchConsistent g)] :
    Probability.avg (fun s : GrassmannLowerOffDiagSampler (V := V) k =>
      if grassmannLowerOffDiagFaceConsistent (V := V) g s then (1 : ℝ) else 0) =
        grassmannOffDiagAgreement (𝔽 := F2) (V := V) (j := k) g := by
  classical
  let e := grassmannLowerOffDiagSamplerEquivAdjacentPair (V := V) hk
  let F : GrassmannAdjacentPair F2 V (k - 1) k → ℝ :=
    fun a => if grassmannAdjacentPatchConsistent g a then (1 : ℝ) else 0
  unfold grassmannOffDiagAgreement finitePredicateMass
  rw [← avg_comp_equiv e F]
  apply Probability.avg_eq_of_const
  intro s
  simp [F, e, grassmannLowerOffDiagFaceConsistent, grassmannAdjacentPatchConsistent,
    grassmannLowerOffDiagSamplerEquivAdjacentPair, GrassmannLowerOffDiagSampler.toAdjacentPair]
  congr 1

end FixedBase

section Global

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

local instance instFactNatPrimeTwo_pairOffDiagGlobal : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_pairOffDiagGlobal : NeZero 2 :=
  ⟨by decide⟩

/--
Exact bridge from the repo's diagonal-inclusive pair agreement to the standard off-diagonal
adjacent-patch agreement.
-/
theorem grassmannPairAgreement_eq_diag_add_offDiagAgreement_F2
    {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 2))]
    [Nonempty (GrassmannSubspace F2 V (k - 2))]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      DecidableEq (GrassmannFunctional F2 V S)]
    [Fintype (GrassmannAdjacentPair F2 V (k - 1) k)]
    (S₀ : GrassmannSubspace F2 V (k - 2))
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [DecidablePred (grassmannLowerOffDiagFaceConsistent (V := V) g)]
    [DecidablePred (grassmannAdjacentPatchConsistent g)]
    (hcard_gt : ∀ S : GrassmannSubspace F2 V (k - 2),
      1 < Fintype.card
        (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) :
    grassmannPairAgreement F2 V (r := k - 2) (k := k - 1) g =
      grassmannPatchOverDiagonalMass
          (𝔽 := F2) (V := V) (k := k - 1) S₀ +
        (1 - grassmannPatchOverDiagonalMass
          (𝔽 := F2) (V := V) (k := k - 1) S₀) *
          grassmannOffDiagAgreement (𝔽 := F2) (V := V) (j := k) g := by
  classical
  have : ∀ S : GrassmannSubspace F2 V (k - 2),
      Nonempty (OffDiagPatchesOver (V := V) k S) := by
    intro S
    rcases Fintype.exists_pair_of_one_lt_card (hcard_gt S) with ⟨A, B, hAB⟩
    exact ⟨{ left := A, right := B, distinct := hAB }⟩
  let diag : ℝ :=
    grassmannPatchOverDiagonalMass (𝔽 := F2) (V := V) (k := k - 1) S₀
  let offLocal : GrassmannSubspace F2 V (k - 2) → ℝ :=
    fun S =>
      Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
        if grassmannLowerOffDiagFaceConsistent (V := V) g p.toLowerOffDiagSampler then
          (1 : ℝ) else 0)
  have hlocal :
      ∀ S : GrassmannSubspace F2 V (k - 2),
        Probability.avg (fun A : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
          Probability.avg (fun B : GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S =>
            if grassmannPatchRestriction F2 V g S A =
                grassmannPatchRestriction F2 V g S B then (1 : ℝ) else 0)) =
          diag + (1 - diag) * offLocal S := by
    intro S
    have hs :=
      lowerPairAgreementBaseAvg_eq_diag_add_lowerOffDiagBaseAvg
        (V := V) hk g S (hcard_gt S)
    have hcard_const :
        Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) =
          grassmannPatchOverFiberCard
            (𝔽 := F2) (V := V) (k := k - 1) S₀ := by
      exact grassmannPatchOver_card_constant_of_finiteDimensional
        (𝔽 := F2) (V := V) (r := k - 2) (k := k - 1) (by omega) S₀ S
    rw [hcard_const] at hs
    simpa [diag, offLocal, grassmannPatchOverDiagonalMass,
      grassmannPatchOverFiberCard] using hs
  let F : GrassmannLowerOffDiagSampler (V := V) k → ℝ :=
    fun s => if grassmannLowerOffDiagFaceConsistent (V := V) g s then (1 : ℝ) else 0
  have hsample :
      Probability.avg F =
        Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) => offLocal S) := by
    let n : ℕ := Fintype.card (OffDiagPatchesOver (V := V) k S₀)
    have hfiber_card : ∀ S : GrassmannSubspace F2 V (k - 2),
        Fintype.card (OffDiagPatchesOver (V := V) k S) = n := by
      intro S
      exact offDiagPatchesOver_card_constant_of_finiteDimensional
        (V := V) (k := k) (by omega) S₀ S
    have hsigma :
        Probability.avg F =
          Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) =>
            Probability.avg (fun p : OffDiagPatchesOver (V := V) k S =>
              F p.toLowerOffDiagSampler)) := by
      rw [← avg_comp_equiv (GrassmannLowerOffDiagSampler.equivSigma (V := V) k).symm F]
      rw [avg_sigma_of_fiber_card_const n hfiber_card]
      rfl
    simpa [offLocal, F] using hsigma
  have hoff :
      Probability.avg F =
        grassmannOffDiagAgreement (𝔽 := F2) (V := V) (j := k) g :=
    grassmannLowerOffDiagFaceConsistent_avg_eq_offDiagAgreement
      (V := V) hk g
  unfold grassmannPairAgreement dependentPairAgreement
  calc
    Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) =>
        Probability.avg (fun W₁ : GrassmannPatchOver F2 V (k := k - 1) S =>
          Probability.avg (fun W₂ : GrassmannPatchOver F2 V (k := k - 1) S =>
            if grassmannPatchRestriction F2 V g S W₁ =
                grassmannPatchRestriction F2 V g S W₂ then (1 : ℝ) else 0)))
        =
      Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) =>
        diag + (1 - diag) * offLocal S) := by
        apply Probability.avg_eq_of_const
        intro S
        exact hlocal S
    _ =
      diag + (1 - diag) *
        Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) => offLocal S) := by
        calc
          Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) =>
              diag + (1 - diag) * offLocal S)
              =
            Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) =>
              diag + offLocal S * (1 - diag)) := by
              apply Probability.avg_eq_of_const
              intro S
              ring
          _ =
            Probability.avg (fun _S : GrassmannSubspace F2 V (k - 2) => diag) +
              Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) =>
                offLocal S * (1 - diag)) := by
              rw [finiteAvg_add]
          _ = diag + Probability.avg offLocal * (1 - diag) := by
              rw [finiteAvg_const, finiteAvg_mul_const]
          _ = diag + (1 - diag) *
              Probability.avg (fun S : GrassmannSubspace F2 V (k - 2) => offLocal S) := by
              ring
    _ =
      diag + (1 - diag) * Probability.avg F := by
        rw [hsample]
    _ =
      diag + (1 - diag) *
        grassmannOffDiagAgreement (𝔽 := F2) (V := V) (j := k) g := by
        rw [hoff]
    _ =
      grassmannPatchOverDiagonalMass
          (𝔽 := F2) (V := V) (k := k - 1) S₀ +
        (1 - grassmannPatchOverDiagonalMass
          (𝔽 := F2) (V := V) (k := k - 1) S₀) *
          grassmannOffDiagAgreement (𝔽 := F2) (V := V) (j := k) g := by
        rfl

/--
Rearranged bridge: a lower bound on the repo pair agreement gives the corresponding lower
bound on the standard off-diagonal adjacent-patch agreement.
-/
theorem offDiagAgreement_ge_of_pairAgreement_ge_F2
    {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 2))]
    [Nonempty (GrassmannSubspace F2 V (k - 2))]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      DecidableEq (GrassmannFunctional F2 V S)]
    [Fintype (GrassmannAdjacentPair F2 V (k - 1) k)]
    (S₀ : GrassmannSubspace F2 V (k - 2))
    (g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S)
    [DecidablePred (grassmannLowerOffDiagFaceConsistent (V := V) g)]
    [DecidablePred (grassmannAdjacentPatchConsistent g)]
    (hcard_gt : ∀ S : GrassmannSubspace F2 V (k - 2),
      1 < Fintype.card
        (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S))
    {θ : ℝ}
    (hpair : θ ≤ grassmannPairAgreement F2 V (r := k - 2) (k := k - 1) g) :
    (θ - grassmannPatchOverDiagonalMass
        (𝔽 := F2) (V := V) (k := k - 1) S₀) /
      (1 - grassmannPatchOverDiagonalMass
        (𝔽 := F2) (V := V) (k := k - 1) S₀) ≤
        grassmannOffDiagAgreement (𝔽 := F2) (V := V) (j := k) g := by
  classical
  let diag : ℝ :=
    grassmannPatchOverDiagonalMass (𝔽 := F2) (V := V) (k := k - 1) S₀
  let off : ℝ := grassmannOffDiagAgreement (𝔽 := F2) (V := V) (j := k) g
  have hsplit :=
    grassmannPairAgreement_eq_diag_add_offDiagAgreement_F2
      (V := V) hk S₀ g hcard_gt
  have hdiag_pos : 0 < 1 - diag := by
    have hcard_real :
        (1 : ℝ) <
          grassmannPatchOverFiberCard
            (𝔽 := F2) (V := V) (k := k - 1) S₀ := by
      exact_mod_cast hcard_gt S₀
    have hcard_pos :
        (0 : ℝ) <
          grassmannPatchOverFiberCard
            (𝔽 := F2) (V := V) (k := k - 1) S₀ := by
      positivity
    have hinv_lt :
        1 /
            (grassmannPatchOverFiberCard
              (𝔽 := F2) (V := V) (k := k - 1) S₀ : ℝ) < 1 := by
      rw [div_lt_iff₀ hcard_pos]
      linarith
    dsimp [diag, grassmannPatchOverDiagonalMass]
    exact sub_pos.mpr hinv_lt
  have hmain : θ - diag ≤ (1 - diag) * off := by
    dsimp [diag, off] at hsplit ⊢
    rw [hsplit] at hpair
    linarith
  change (θ - diag) / (1 - diag) ≤ off
  rw [div_le_iff₀ hdiag_pos]
  rw [mul_comm]
  exact hmain

end Global

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
