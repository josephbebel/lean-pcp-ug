import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.LowerF2
import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.LiftGoodF2

/-!
# Concrete one-step binary Grassmann descent to ordinary lower pair agreement

The off-diagonal descent theorem gives high lower-face consistency on the conditional
off-diagonal hyperplane sampler.  `ConcreteLowerOffDiagF2` proves that this sampled consistency
mass is bounded by ordinary pair agreement for the descended plurality family.  This file
composes the two facts into the one-step theorem needed by the iterated descent chain.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

local instance instFactNatPrimeTwo_oneStepDescent : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_oneStepDescent : NeZero 2 :=
  ⟨by decide⟩

/--
In a feasible finite-dimensional binary ambient space, every `(k-2)` face has at least two
`(k-1)` patches above it.  This is the concrete lower off-diagonal nonemptiness/counting input
for one-step descent: patches over `S` are quotient lines in `V/S`, and
`finrank (V/S) ≥ 2`.
-/
theorem grassmannPatchOver_hyperplane_card_gt_one_F2
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (hkdim : k ≤ Module.finrank F2 V)
    (S : GrassmannSubspace F2 V (k - 2)) :
    1 < Fintype.card
      (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) := by
  classical
  have : Fintype (V ⧸ (S : Submodule F2 V)) := by infer_instance
  have : Fintype (GrassmannSubspace F2 (V ⧸ (S : Submodule F2 V)) 1) := by
    infer_instance
  have hsub : (k - 1) - (k - 2) = 1 := by omega
  have hcard_eq :
      Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) =
        Fintype.card (GrassmannSubspace F2 (V ⧸ (S : Submodule F2 V)) 1) := by
    calc
      Fintype.card (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)
          = Fintype.card
              (GrassmannSubspace F2 (V ⧸ (S : Submodule F2 V)) ((k - 1) - (k - 2))) := by
          exact Fintype.card_congr
            (grassmannPatchOverEquivQuotient
              (𝔽 := F2) (V := V) (r := k - 2) (k := k - 1) (by omega) S)
      _ = Fintype.card (GrassmannSubspace F2 (V ⧸ (S : Submodule F2 V)) 1) := by
          simp [hsub]
  have hqrank_add := Submodule.finrank_quotient_add_finrank (S : Submodule F2 V)
  have hqrank_ge : 2 ≤ Module.finrank F2 (V ⧸ (S : Submodule F2 V)) := by
    rw [S.finrank_eq] at hqrank_add
    omega
  have hline :
      Fintype.card (GrassmannSubspace F2 (V ⧸ (S : Submodule F2 V)) 1) =
        2 ^ Module.finrank F2 (V ⧸ (S : Submodule F2 V)) - 1 := by
    exact grassmann_line_count_F2 (V ⧸ (S : Submodule F2 V)) rfl
  rw [hcard_eq, hline]
  exact two_pow_sub_one_gt_one hqrank_ge

/--
One-step high-agreement descent for the binary concrete Grassmann plurality decoder, with the
exact `highConsistencyDescentError` update and the conclusion stated as ordinary lower pair
agreement for the descended `(k-1)` family.

The only explicit extra sampler-size input is that every `(k-2)` lower face has at least two
`(k-1)` patches above it, so the lower off-diagonal conditional sampler is nonempty.
-/
theorem pairAgreement_descend_high_F2_to_lowerPairAgreement
    (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 2))]
    [Nonempty (GrassmannSubspace F2 V (k - 2))]
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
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
    [∀ S : GrassmannSubspace F2 V (k - 2),
      DecidableEq (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Fintype (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Nonempty (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), DecidableEq (GrassmannFunctional F2 V S)]
    (S₁ : GrassmannSubspace F2 V (k - 1))
    (W₀ : GrassmannSubspace F2 V k)
    (S₀ : GrassmannSubspace F2 V (k - 2))
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    {ε : ℝ}
    (hpair : 1 - ε ≤ grassmannPairAgreement F2 V (r := k - 1) f)
    (hcard_gt : ∀ S : GrassmannSubspace F2 V (k - 2),
      1 < Fintype.card
        (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) :
    1 - highConsistencyDescentError (grassmannDiagonalMass 2 k) ε ≤
      grassmannPairAgreement F2 V (r := k - 2) (k := k - 1)
        (grassmannPlurality F2 V f) := by
  classical
  let g : ∀ S : GrassmannSubspace F2 V (k - 1), GrassmannFunctional F2 V S :=
    grassmannPlurality F2 V f
  let lowerPairAgreement : ℝ :=
    grassmannPairAgreement F2 V (r := k - 2) (k := k - 1) g
  have : ∀ S : GrassmannSubspace F2 V (k - 2),
      Nonempty (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) := by
    intro S
    rcases Fintype.exists_pair_of_one_lt_card (hcard_gt S) with ⟨A, _B, _hAB⟩
    exact ⟨A⟩
  have : ∀ W S,
      Decidable
        (grassmannGoodFace F2 V (r := k - 1) (k := k) f g W S) := by
    intro W S
    infer_instance
  have : ∀ W S T,
      Decidable
        (grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T) := by
    intro W S T
    infer_instance
  have : DecidablePred (grassmannOffDiagFaceConsistent (V := V) (k := k) g) := by
    infer_instance
  have : DecidablePred (grassmannLowerOffDiagFaceConsistent (V := V) g) := by
    infer_instance
  have hlower_nonneg : 0 ≤ lowerPairAgreement := by
    dsimp [lowerPairAgreement]
    unfold grassmannPairAgreement dependentPairAgreement
    apply Probability.avg_nonneg
    intro S
    apply Probability.avg_nonneg
    intro A
    apply Probability.avg_nonneg
    intro B
    by_cases h :
        grassmannPatchRestriction F2 V g S A =
          grassmannPatchRestriction F2 V g S B <;>
      simp [h]
  have hoffdiag_lower :
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
              s.patch s.faces.left s.faces.right then (1 : ℝ) else 0) ≤
        lowerPairAgreement := by
    have hbridge := grassmannOffDiagFaceConsistent_avg_le_pairAgreement
      (V := V) hk g S₀ hcard_gt
    have hraw_eq_split :
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                s.patch s.faces.left s.faces.right then (1 : ℝ) else 0) =
          Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
            if grassmannOffDiagFaceConsistent (V := V) (k := k) g s then
              (1 : ℝ) else 0) := by
      apply Probability.avg_eq_of_const
      intro s
      by_cases hs :
          grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
            s.patch s.faces.left s.faces.right <;>
        simp [grassmannOffDiagFaceConsistent, hs]
    rw [hraw_eq_split]
    exact hbridge
  have hdecomp_off :=
    grassmann_faceConsistencyMass_le_diagonalMass_add_offDiagSampler_F2
      (V := V) (k := k) hk g
  have hdiag_nonneg : 0 ≤ grassmannDiagonalMass 2 k :=
    grassmannDiagonalMass_nonneg (q := 2) (k := k) (by norm_num)
      (le_trans (by norm_num : 1 ≤ 2) hk)
  have hdiag_lt_one : grassmannDiagonalMass 2 k < 1 :=
    grassmannDiagonalMass_lt_one (q := 2) (k := k) (by norm_num) hk
  have hdecomp :
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := k - 1) W =>
          Probability.avg (fun T : GrassmannFaceUnder F2 V (r := k - 1) W =>
            if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g W S T then
              (1 : ℝ)
            else 0))) ≤
        grassmannDiagonalMass 2 k + (1 - grassmannDiagonalMass 2 k) *
          lowerPairAgreement := by
    have hmono :
        grassmannDiagonalMass 2 k + (1 - grassmannDiagonalMass 2 k) *
            Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
              if grassmannFaceConsistent F2 V (r := k - 1) (k := k) g
                  s.patch s.faces.left s.faces.right then (1 : ℝ) else 0) ≤
          grassmannDiagonalMass 2 k + (1 - grassmannDiagonalMass 2 k) *
            lowerPairAgreement := by
      have hcoef : 0 ≤ 1 - grassmannDiagonalMass 2 k := by
        linarith
      nlinarith
    exact le_trans hdecomp_off hmono
  simpa [g, lowerPairAgreement] using
    pairAgreement_descend_high_of_finiteDimensional_geometry
      (𝔽 := F2) (V := V) (r := k - 1) (k := k)
      (Nat.sub_le k 1) S₁ W₀ f hdiag_nonneg hdiag_lt_one
      hlower_nonneg hpair hdecomp

/--
Crude `3ε` corollary of `pairAgreement_descend_high_F2_to_lowerPairAgreement`.
-/
theorem pairAgreement_descend_high_crude_F2_to_lowerPairAgreement
    (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {k : ℕ} (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V (k - 2))]
    [Nonempty (GrassmannSubspace F2 V (k - 2))]
    [Fintype (GrassmannSubspace F2 V (k - 1))]
    [Nonempty (GrassmannSubspace F2 V (k - 1))]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V (k - 2),
      Fintype (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)]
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
    [∀ S : GrassmannSubspace F2 V (k - 2),
      DecidableEq (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Fintype (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Nonempty (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), DecidableEq (GrassmannFunctional F2 V S)]
    (S₁ : GrassmannSubspace F2 V (k - 1))
    (W₀ : GrassmannSubspace F2 V k)
    (S₀ : GrassmannSubspace F2 V (k - 2))
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hpair : 1 - ε ≤ grassmannPairAgreement F2 V (r := k - 1) f)
    (hcard_gt : ∀ S : GrassmannSubspace F2 V (k - 2),
      1 < Fintype.card
        (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S)) :
    1 - 3 * ε ≤
      grassmannPairAgreement F2 V (r := k - 2) (k := k - 1)
        (grassmannPlurality F2 V f) := by
  have hexact :=
    pairAgreement_descend_high_F2_to_lowerPairAgreement
      V (k := k) hk S₁ W₀ S₀ f hpair hcard_gt
  have herr :
      highConsistencyDescentError (grassmannDiagonalMass 2 k) ε ≤ 3 * ε :=
    highConsistencyDescentError_F2_le_three_mul hk hε0
  have hleft :
      1 - 3 * ε ≤ 1 - highConsistencyDescentError (grassmannDiagonalMass 2 k) ε := by
    linarith
  exact le_trans hleft hexact

/--
Finite-dimensional version of
`pairAgreement_descend_high_F2_to_lowerPairAgreement`: feasible binary ambient dimension supplies
the nonempty Grassmannians, extension/restriction fibers, and the lower off-diagonal cardinality
input automatically.
-/
theorem pairAgreement_descend_high_F2_to_lowerPairAgreement_of_finiteDimensional
    (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (hkdim : k ≤ Module.finrank F2 V)
    [∀ S : GrassmannSubspace F2 V (k - 2),
      DecidableEq (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Fintype (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Nonempty (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    {ε : ℝ}
    (hpair : 1 - ε ≤ grassmannPairAgreement F2 V (r := k - 1) f) :
    1 - highConsistencyDescentError (grassmannDiagonalMass 2 k) ε ≤
      grassmannPairAgreement F2 V (r := k - 2) (k := k - 1)
        (grassmannPlurality F2 V f) := by
  classical
  have : Nonempty (GrassmannSubspace F2 V (k - 2)) :=
    nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := V)
      (le_trans (Nat.sub_le k 2) hkdim)
  have : Nonempty (GrassmannSubspace F2 V (k - 1)) :=
    nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := V)
      (le_trans (Nat.sub_le k 1) hkdim)
  have : Nonempty (GrassmannSubspace F2 V k) :=
    nonempty_grassmannSubspace_of_le_finrank (𝔽 := F2) (V := V) hkdim
  have : ∀ S : GrassmannSubspace F2 V (k - 1),
      Nonempty (GrassmannPatchOver F2 V (k := k) S) := by
    intro S
    exact grassmannPatchOver_nonempty_of_le (𝔽 := F2) (V := V) S
      (Nat.sub_le k 1) hkdim
  have : ∀ W : GrassmannSubspace F2 V k,
      Nonempty (GrassmannFaceUnder F2 V (r := k - 1) W) := by
    intro W
    exact grassmannFaceUnder_nonempty_of_le (𝔽 := F2) (V := V) W (Nat.sub_le k 1)
  have hcard_gt : ∀ S : GrassmannSubspace F2 V (k - 2),
      1 < Fintype.card
        (GrassmannPatchOver F2 V (r := k - 2) (k := k - 1) S) := by
    intro S
    exact grassmannPatchOver_hyperplane_card_gt_one_F2 (V := V) hk hkdim S
  exact pairAgreement_descend_high_F2_to_lowerPairAgreement
    V (k := k) hk
    (Classical.choice (inferInstance : Nonempty (GrassmannSubspace F2 V (k - 1))))
    (Classical.choice (inferInstance : Nonempty (GrassmannSubspace F2 V k)))
    (Classical.choice (inferInstance : Nonempty (GrassmannSubspace F2 V (k - 2))))
    f hpair hcard_gt

/--
Finite-dimensional crude `3ε` corollary of
`pairAgreement_descend_high_F2_to_lowerPairAgreement_of_finiteDimensional`.
-/
theorem pairAgreement_descend_high_crude_F2_to_lowerPairAgreement_of_finiteDimensional
    (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (hkdim : k ≤ Module.finrank F2 V)
    [∀ S : GrassmannSubspace F2 V (k - 2),
      DecidableEq (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Fintype (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Nonempty (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hpair : 1 - ε ≤ grassmannPairAgreement F2 V (r := k - 1) f) :
    1 - 3 * ε ≤
      grassmannPairAgreement F2 V (r := k - 2) (k := k - 1)
        (grassmannPlurality F2 V f) := by
  have hexact :=
    pairAgreement_descend_high_F2_to_lowerPairAgreement_of_finiteDimensional
      V (k := k) hk hkdim f hpair
  have herr :
      highConsistencyDescentError (grassmannDiagonalMass 2 k) ε ≤ 3 * ε :=
    highConsistencyDescentError_F2_le_three_mul hk hε0
  have hleft :
      1 - 3 * ε ≤ 1 - highConsistencyDescentError (grassmannDiagonalMass 2 k) ε := by
    linarith
  exact le_trans hleft hexact

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
