import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.Nonempty
import UniqueGames.ConstantRegime.GrassmannAgreement.HighConsistencyDecodeF2

/-!
# Concrete high-consistency one-step descent

This file plugs the finite-dimensional Grassmann regularity facts into the high-consistency
descent API.  The resulting theorems still keep the true remaining geometric input explicit:
the diagonal/off-diagonal decomposition `hdecomp`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

local instance instFactNatPrimeTwo_concreteHighConsistency : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_concreteHighConsistency : NeZero 2 :=
  ⟨by decide⟩

section IncidenceAgreement

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/--
Finite-dimensional concrete incidence-agreement sampler swap.  This is the `hswap` equation for
`grassmann_pairAgreement_descend_*`, with both constant-fiber hypotheses instantiated by the
regularity layer.
-/
theorem grassmann_incidenceAgreement_eq_avg_incidenceDensity_of_finiteDimensional {r k : ℕ}
    [FiniteDimensional 𝔽 V] (hrk : r ≤ k)
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (S₀ : GrassmannSubspace 𝔽 V r) (W₀ : GrassmannSubspace 𝔽 V k)
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [∀ W S, Decidable (grassmannGoodFace 𝔽 V (r := r) (k := k) f g W S)] :
    grassmannIncidenceAgreement 𝔽 V (r := r) f g =
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        incidenceDensity
          (GrassmannFaceUnder 𝔽 V (r := r))
          (grassmannGoodFace 𝔽 V f g) W) := by
  exact grassmann_incidenceAgreement_eq_avg_incidenceDensity_of_regular
    𝔽 V f g
    (Fintype.card (GrassmannPatchOver 𝔽 V (k := k) S₀))
    (Fintype.card (GrassmannFaceUnder 𝔽 V (r := r) W₀))
    (grassmannPatchOver_card_constant_of_finiteDimensional hrk S₀)
    (grassmannFaceUnder_card_constant_of_finiteDimensional W₀)

end IncidenceAgreement

section OneStep

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/--
One-step high-consistency descent with the finite-dimensional incidence swap already
instantiated.  The only remaining paper-geometric input is `hdecomp`.
-/
theorem pairAgreement_descend_high_of_finiteDimensional_geometry
    [FiniteDimensional 𝔽 V] {r k : ℕ} (hrk : r ≤ k)
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (S₀ : GrassmannSubspace 𝔽 V r) (W₀ : GrassmannSubspace 𝔽 V k)
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace 𝔽 V (r := r) (k := k) f (grassmannPlurality 𝔽 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent 𝔽 V (r := r) (k := k) (grassmannPlurality 𝔽 V f) W S T)]
    {ε diag lowerPairAgreement : ℝ}
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hlower_nonneg : 0 ≤ lowerPairAgreement)
    (hpair : 1 - ε ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k)
                (grassmannPlurality 𝔽 V f) W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    1 - highConsistencyDescentError diag ε ≤ lowerPairAgreement := by
  have hswap :
      grassmannIncidenceAgreement 𝔽 V (r := r) f (grassmannPlurality 𝔽 V f) =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f (grassmannPlurality 𝔽 V f)) W) :=
    grassmann_incidenceAgreement_eq_avg_incidenceDensity_of_finiteDimensional
      𝔽 V hrk S₀ W₀ f (grassmannPlurality 𝔽 V f)
  exact pairAgreement_descend_high_of_concrete_plurality_geometry
    𝔽 V f hdiag_nonneg hdiag_lt_one hlower_nonneg hpair hswap hdecomp

/--
Crude binary-style one-step descent with the concrete incidence swap instantiated.  The diagonal
bound can later be supplied by the exact binary hyperplane count.
-/
theorem pairAgreement_descend_high_crude_of_finiteDimensional_geometry
    [FiniteDimensional 𝔽 V] {r k : ℕ} (hrk : r ≤ k)
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannFunctional 𝔽 V S)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (S₀ : GrassmannSubspace 𝔽 V r) (W₀ : GrassmannSubspace 𝔽 V k)
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace 𝔽 V (r := r) (k := k) f (grassmannPlurality 𝔽 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent 𝔽 V (r := r) (k := k) (grassmannPlurality 𝔽 V f) W S T)]
    {ε diag lowerPairAgreement : ℝ}
    (hε0 : 0 ≤ ε)
    (hdiag_nonneg : 0 ≤ diag)
    (hdiag_lt_one : diag < 1)
    (hdiag_le : diag ≤ (1 : ℝ) / 3)
    (hlower_nonneg : 0 ≤ lowerPairAgreement)
    (hpair : 1 - ε ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k)
                (grassmannPlurality 𝔽 V f) W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) * lowerPairAgreement) :
    1 - 3 * ε ≤ lowerPairAgreement := by
  have hstep :
      1 - highConsistencyDescentError diag ε ≤ lowerPairAgreement :=
    pairAgreement_descend_high_of_finiteDimensional_geometry
      𝔽 V hrk S₀ W₀ f hdiag_nonneg hdiag_lt_one hlower_nonneg hpair hdecomp
  have herr : highConsistencyDescentError diag ε ≤ 3 * ε :=
    highConsistencyDescentError_le_three_mul_of_diag_le_one_third hε0 hdiag_le
  have hleft : 1 - 3 * ε ≤ 1 - highConsistencyDescentError diag ε := by
    linarith
  exact le_trans hleft hstep

/--
Binary one-step high-consistency descent with the diagonal scalar fixed to the paper's
`grassmannDiagonalMass 2 k`.  This removes the auxiliary diagonal side-conditions from the
generic crude theorem.
-/
theorem pairAgreement_descend_high_crude_F2_of_finiteDimensional_geometry
    (V : Type*) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {r k : ℕ} (hrk : r ≤ k) (hk : 2 ≤ k)
    [Fintype (GrassmannSubspace F2 V r)] [Nonempty (GrassmannSubspace F2 V r)]
    [Fintype (GrassmannSubspace F2 V k)] [Nonempty (GrassmannSubspace F2 V k)]
    [∀ S : GrassmannSubspace F2 V r, Fintype (GrassmannPatchOver F2 V (k := k) S)]
    [∀ S : GrassmannSubspace F2 V r, Nonempty (GrassmannPatchOver F2 V (k := k) S)]
    [∀ W : GrassmannSubspace F2 V k, Fintype (GrassmannFaceUnder F2 V (r := r) W)]
    [∀ W : GrassmannSubspace F2 V k, Nonempty (GrassmannFaceUnder F2 V (r := r) W)]
    [∀ S : GrassmannSubspace F2 V r, Fintype (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V r, Nonempty (GrassmannFunctional F2 V S)]
    [∀ S : GrassmannSubspace F2 V r, DecidableEq (GrassmannFunctional F2 V S)]
    (S₀ : GrassmannSubspace F2 V r) (W₀ : GrassmannSubspace F2 V k)
    (f : ∀ W : GrassmannSubspace F2 V k, GrassmannFunctional F2 V W)
    [∀ W S,
      Decidable
        (grassmannGoodFace F2 V (r := r) (k := k) f (grassmannPlurality F2 V f) W S)]
    [∀ W S T,
      Decidable
        (grassmannFaceConsistent F2 V (r := r) (k := k) (grassmannPlurality F2 V f) W S T)]
    {ε lowerPairAgreement : ℝ}
    (hε0 : 0 ≤ ε)
    (hlower_nonneg : 0 ≤ lowerPairAgreement)
    (hpair : 1 - ε ≤ grassmannPairAgreement F2 V (r := r) f)
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace F2 V k =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder F2 V (r := r) W =>
            if grassmannFaceConsistent F2 V (r := r) (k := k)
                (grassmannPlurality F2 V f) W S T then (1 : ℝ)
            else 0))) ≤
        grassmannDiagonalMass 2 k + (1 - grassmannDiagonalMass 2 k) * lowerPairAgreement) :
    1 - 3 * ε ≤ lowerPairAgreement := by
  exact pairAgreement_descend_high_crude_of_finiteDimensional_geometry
    F2 V hrk S₀ W₀ f hε0
    (grassmannDiagonalMass_nonneg (q := 2) (k := k)
      (by norm_num) (le_trans (by norm_num : 1 ≤ 2) hk))
    (grassmannDiagonalMass_lt_one (q := 2) (k := k) (by norm_num) hk)
    (grassmannDiagonalMass_two_le_one_third hk)
    hlower_nonneg hpair hdecomp

end OneStep

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
