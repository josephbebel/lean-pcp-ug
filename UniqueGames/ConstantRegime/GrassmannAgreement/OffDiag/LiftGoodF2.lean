import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.PredicatesF2

/-!
# Off-diagonal lift-good API

This file finishes the off-diagonal lift-good interface layer without reopening
the heavier predicate file.  It exposes the face-consistency descent endpoint
through `grassmannOffDiagMass`, and
records the exact scalar comparison that lets the new split lift error feed the older bundled
lift recurrence.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section DescentEndpoint

/--
Binary one-step high-consistency descent stated with the split lower-face
consistency predicate.  This is the descent-facing half of the predicate split.
-/
theorem pairAgreement_descend_high_crude_F2_of_offDiagFaceConsistency
    (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {k : ℕ} (hk : 2 ≤ k)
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
    [∀ S : GrassmannSubspace F2 V (k - 1), Fintype (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), Nonempty (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V (k - 1), DecidableEq (GrassmannFunctional F2 V S)]
    (S₀ : GrassmannSubspace F2 V (k - 1)) (W₀ : GrassmannSubspace F2 V k)
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace F2 V (r := k - 1) (k := k) f
          (grassmannPlurality F2 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent F2 V (r := k - 1) (k := k)
          (grassmannPlurality F2 V f) W S T)]
    [DecidablePred
      (grassmannOffDiagFaceConsistent (V := V) (k := k) (grassmannPlurality F2 V f))]
    {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hpair : 1 - ε ≤ grassmannPairAgreement F2 V (r := k - 1) f) :
    1 - 3 * ε ≤
      grassmannOffDiagMass (V := V) (k := k)
        (grassmannOffDiagFaceConsistent (V := V) (k := k)
          (grassmannPlurality F2 V f)) := by
  classical
  have h :=
    pairAgreement_descend_high_crude_F2_of_offDiagSamplerConsistency
      V (k := k) hk S₀ W₀ f hε0 hpair
  have hsplit :
      1 - 3 * ε ≤
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannOffDiagFaceConsistent (V := V) (k := k)
              (grassmannPlurality F2 V f) s then
            (1 : ℝ)
          else 0) := by
    calc
      1 - 3 * ε
          ≤
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannFaceConsistent F2 V (r := k - 1) (k := k)
              (grassmannPlurality F2 V f) s.patch s.faces.left s.faces.right then
            (1 : ℝ)
          else 0) := h
      _ =
        Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) k =>
          if grassmannOffDiagFaceConsistent (V := V) (k := k)
              (grassmannPlurality F2 V f) s then
            (1 : ℝ)
          else 0) := by
          apply Probability.avg_eq_of_const
          intro s
          by_cases hs :
              grassmannFaceConsistent F2 V (r := k - 1) (k := k)
                (grassmannPlurality F2 V f) s.patch s.faces.left s.faces.right <;>
            simp [grassmannOffDiagFaceConsistent, hs]
  simpa [grassmannOffDiagMass, finitePredicateMass] using hsplit

end DescentEndpoint

section LiftError

/-- The split lift error is bounded by the older bundled lift error. -/
theorem newLiftError_le_oldLiftError
    {ε μ Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1) (hμ0 : 0 ≤ μ) :
    2 * ε / (1 - Δ) + 2 * μ ≤ 2 * (ε + μ) / (1 - Δ) := by
  have hden_pos : 0 < 1 - Δ := by
    linarith
  have hμ :
      2 * μ ≤ 2 * μ / (1 - Δ) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hsplit :
      2 * (ε + μ) / (1 - Δ) =
        2 * ε / (1 - Δ) + 2 * μ / (1 - Δ) := by
    ring
  rw [hsplit]
  nlinarith

/--
The new lift theorem can be consumed by the pre-existing `highConsistencyLiftError` recurrence.
This keeps downstream robust-error files stable while using the correct `LiftGood` predicate.
-/
theorem lift_explainedMass_one_dimension_of_incidenceAgreement_oldError {V : Type*}
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {k : ℕ} (hk : 2 ≤ k)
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
    (hμ0 : 0 ≤ μ)
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := k - 1) f g)
    (hlower :
      1 - μ ≤ grassmannPatchExplainedMass g ({ell} : Finset (V →ₗ[F2] F2))) :
    1 - highConsistencyLiftError (grassmannDiagonalMass 2 k) ε μ ≤
      grassmannPatchExplainedMass f ({ell} : Finset (V →ₗ[F2] F2)) := by
  have hnew :=
    lift_explainedMass_one_dimension_of_incidenceAgreement
      (V := V) (k := k) hk f g ell hε0 hinc hlower
  have hdiag_nonneg :
      0 ≤ grassmannDiagonalMass 2 k :=
    grassmannDiagonalMass_nonneg (q := 2) (k := k) (by norm_num)
      (le_trans (by norm_num : 1 ≤ 2) hk)
  have hdiag_lt_one :
      grassmannDiagonalMass 2 k < 1 :=
    grassmannDiagonalMass_lt_one (q := 2) (k := k) (by norm_num) hk
  have herr :
      2 * ε / (1 - grassmannDiagonalMass 2 k) + 2 * μ ≤
        highConsistencyLiftError (grassmannDiagonalMass 2 k) ε μ := by
    simpa [highConsistencyLiftError] using
      newLiftError_le_oldLiftError
        (ε := ε) (μ := μ) (Δ := grassmannDiagonalMass 2 k)
        hdiag_nonneg hdiag_lt_one hμ0
  have hleft :
      1 - highConsistencyLiftError (grassmannDiagonalMass 2 k) ε μ ≤
        1 - (2 * ε / (1 - grassmannDiagonalMass 2 k) + 2 * μ) := by
    linarith
  exact le_trans hleft hnew

end LiftError

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
