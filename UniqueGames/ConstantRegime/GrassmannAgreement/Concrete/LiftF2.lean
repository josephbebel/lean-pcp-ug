import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.AdjacentPairGeometry
import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.HighConsistency
import UniqueGames.ConstantRegime.GrassmannAgreement.LiftDecodeF2

/-!
# Concrete binary one-step lift

This file instantiates the abstract one-step lifting estimate for concrete binary Grassmann
subspaces.  The key geometric input is that two distinct hyperplanes of a `j`-patch span the
patch, so agreement with one global functional on both hyperplanes forces agreement on the
whole patch.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section PatchExplainedMass

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- A patch is explained by one of the listed global linear functionals. -/
def grassmannPatchExplainedByList {k : ℕ}
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (Λ : Finset (V →ₗ[𝔽] 𝔽))
    (W : GrassmannSubspace 𝔽 V k) : Prop :=
  ∃ ell ∈ Λ, f W = GrassmannFunctional.globalRestrict ell W

/-- Uniform mass of patches explained by a list of global linear functionals. -/
def grassmannPatchExplainedMass {k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (Λ : Finset (V →ₗ[𝔽] 𝔽))
    [DecidablePred (grassmannPatchExplainedByList f Λ)] : ℝ :=
  finitePredicateMass (grassmannPatchExplainedByList f Λ)

lemma grassmannPatchExplainedFailureMass_le_of_mass_ge {k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (Λ : Finset (V →ₗ[𝔽] 𝔽)) {μ : ℝ}
    [DecidablePred (grassmannPatchExplainedByList f Λ)]
    (hmass : 1 - μ ≤ grassmannPatchExplainedMass f Λ) :
    Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
      if grassmannPatchExplainedByList f Λ W then (0 : ℝ) else 1) ≤ μ := by
  classical
  have hfail_eq :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        if grassmannPatchExplainedByList f Λ W then (0 : ℝ) else 1) =
        1 - grassmannPatchExplainedMass f Λ := by
    unfold grassmannPatchExplainedMass finitePredicateMass
    calc
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          if grassmannPatchExplainedByList f Λ W then (0 : ℝ) else 1)
          =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          1 - if grassmannPatchExplainedByList f Λ W then (1 : ℝ) else 0) := by
          apply Probability.avg_eq_of_const
          intro W
          by_cases hW : grassmannPatchExplainedByList f Λ W <;> simp [hW]
      _ =
        1 - Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          if grassmannPatchExplainedByList f Λ W then (1 : ℝ) else 0) :=
          finiteAvg_one_sub _
  rw [hfail_eq]
  linarith

/--
The direct patch-explained mass agrees with the older adjacent-pair cover model's patch mass.
This lets later files use the cleaner direct API without losing compatibility with the existing
cover theorems.
-/
theorem grassmannPatchExplainedMass_eq_adjacentPairCoverModel_patchExplainedMass {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)]
    [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [DecidableEq (V →ₗ[𝔽] 𝔽)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    (Λ : Finset (V →ₗ[𝔽] 𝔽))
    [DecidablePred (grassmannPatchExplainedByList f Λ)] :
    grassmannPatchExplainedMass f Λ =
      (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ := by
  classical
  unfold grassmannPatchExplainedMass AdjacentPairCoverModel.patchExplainedMass
    finitePredicateMass
  apply Probability.avg_eq_of_const
  intro W
  by_cases hW : grassmannPatchExplainedByList f Λ W
  · have hM :
        (grassmannAdjacentPairCoverModel 𝔽 V f g).PatchExplainedByList Λ W := by
      rcases hW with ⟨ell, hell_mem, hell⟩
      exact ⟨ell, hell_mem, hell⟩
    simp [hW, hM]
  · have hM :
        ¬ (grassmannAdjacentPairCoverModel 𝔽 V f g).PatchExplainedByList Λ W := by
      intro h
      rcases h with ⟨ell, hell_mem, hell⟩
      exact hW ⟨ell, hell_mem, hell⟩
    simp [hW, hM]

end PatchExplainedMass

section ConcreteLift

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

local instance instFactNatPrimeTwo_concreteLift : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_concreteLift : NeZero 2 :=
  ⟨by decide⟩

/--
Two distinct good explained hyperplane faces force the ambient patch to be explained by the same
global functional.
-/
theorem grassmannPatchExplained_of_good_distinct_hyperplaneFaces
    {j : ℕ}
    (fj : ∀ W : GrassmannSubspace F2 V j, GrassmannFunctional F2 V W)
    (fj1 : ∀ S : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V S)
    (ell : V →ₗ[F2] F2)
    (W : GrassmannSubspace F2 V j)
    (S T : GrassmannFaceUnder F2 V (r := j - 1) W)
    (hST : S ≠ T)
    (hSgood : grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S)
    (hTgood : grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W T)
    (hSexpl : fj1 S.1 = GrassmannFunctional.globalRestrict ell S.1)
    (hTexpl : fj1 T.1 = GrassmannFunctional.globalRestrict ell T.1) :
    fj W = GrassmannFunctional.globalRestrict ell W := by
  exact GrassmannFunctional.eq_globalRestrict_of_eq_on_sup
    S.2 T.2
    (grassmannFaceUnder_sup_eq_patch_of_ne W S T hST)
    (fj W) ell
    (hSgood.symm.trans hSexpl)
    (hTgood.symm.trans hTexpl)

lemma grassmannIncidenceFailureMass_le_of_incidenceAgreement_ge {j : ℕ}
    [Fintype (GrassmannSubspace F2 V (j - 1))]
    [Nonempty (GrassmannSubspace F2 V (j - 1))]
    [Fintype (GrassmannSubspace F2 V j)]
    [Nonempty (GrassmannSubspace F2 V j)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      Fintype (GrassmannPatchOver F2 V (k := j) S)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      Nonempty (GrassmannPatchOver F2 V (k := j) S)]
    [∀ W : GrassmannSubspace F2 V j,
      Fintype (GrassmannFaceUnder F2 V (r := j - 1) W)]
    [∀ W : GrassmannSubspace F2 V j,
      Nonempty (GrassmannFaceUnder F2 V (r := j - 1) W)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      DecidableEq (GrassmannFunctional F2 V S)]
    (fj : ∀ W : GrassmannSubspace F2 V j, GrassmannFunctional F2 V W)
    (fj1 : ∀ S : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V S)
    [∀ W S, Decidable (grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S)]
    {ε : ℝ}
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := j - 1) fj fj1) :
    Probability.avg (fun W : GrassmannSubspace F2 V j =>
      Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
        if grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S then (0 : ℝ)
        else 1)) ≤ ε := by
  classical
  let S₀ : GrassmannSubspace F2 V (j - 1) := Classical.choice inferInstance
  let W₀ : GrassmannSubspace F2 V j := Classical.choice inferInstance
  have hswap :
      grassmannIncidenceAgreement F2 V (r := j - 1) fj fj1 =
        Probability.avg (fun W : GrassmannSubspace F2 V j =>
          incidenceDensity
            (GrassmannFaceUnder F2 V (r := j - 1))
            (grassmannGoodFace F2 V fj fj1) W) :=
    grassmann_incidenceAgreement_eq_avg_incidenceDensity_of_finiteDimensional
      F2 V (Nat.sub_le j 1) S₀ W₀ fj fj1
  have hsuccess :
      1 - ε ≤
        Probability.avg (fun W : GrassmannSubspace F2 V j =>
          incidenceDensity
            (GrassmannFaceUnder F2 V (r := j - 1))
            (grassmannGoodFace F2 V fj fj1) W) := by
    rw [hswap] at hinc
    exact hinc
  have hfail_eq :
      Probability.avg (fun W : GrassmannSubspace F2 V j =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
          if grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S then (0 : ℝ)
          else 1)) =
        1 -
          Probability.avg (fun W : GrassmannSubspace F2 V j =>
            incidenceDensity
              (GrassmannFaceUnder F2 V (r := j - 1))
              (grassmannGoodFace F2 V fj fj1) W) := by
    calc
      Probability.avg (fun W : GrassmannSubspace F2 V j =>
          Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
            if grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S then
              (0 : ℝ)
            else 1))
          =
        Probability.avg (fun W : GrassmannSubspace F2 V j =>
          Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
            1 -
              if grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S then
                (1 : ℝ)
              else 0)) := by
          apply Probability.avg_eq_of_const
          intro W
          apply Probability.avg_eq_of_const
          intro S
          by_cases hgood :
              grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S <;>
            simp [hgood]
      _ =
        Probability.avg (fun W : GrassmannSubspace F2 V j =>
          1 -
            incidenceDensity
              (GrassmannFaceUnder F2 V (r := j - 1))
              (grassmannGoodFace F2 V fj fj1) W) := by
          apply Probability.avg_eq_of_const
          intro W
          unfold incidenceDensity
          exact finiteAvg_one_sub _
      _ =
        1 -
          Probability.avg (fun W : GrassmannSubspace F2 V j =>
            incidenceDensity
              (GrassmannFaceUnder F2 V (r := j - 1))
              (grassmannGoodFace F2 V fj fj1) W) := by
          exact finiteAvg_one_sub _
  rw [hfail_eq]
  linarith

lemma grassmannLowerExplainedFailureMass_underHyperplanes_le_of_patchMass_ge {j : ℕ}
    [Fintype (GrassmannSubspace F2 V (j - 1))]
    [Nonempty (GrassmannSubspace F2 V (j - 1))]
    [Fintype (GrassmannSubspace F2 V j)]
    [Nonempty (GrassmannSubspace F2 V j)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      Fintype (GrassmannPatchOver F2 V (k := j) S)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      Nonempty (GrassmannPatchOver F2 V (k := j) S)]
    [∀ W : GrassmannSubspace F2 V j,
      Fintype (GrassmannFaceUnder F2 V (r := j - 1) W)]
    (fj1 : ∀ S : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V S)
    (Λ : Finset (V →ₗ[F2] F2)) {μ : ℝ}
    [DecidablePred (grassmannPatchExplainedByList fj1 Λ)]
    (hlower : 1 - μ ≤ grassmannPatchExplainedMass fj1 Λ) :
    Probability.avg (fun W : GrassmannSubspace F2 V j =>
      Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
        if grassmannPatchExplainedByList fj1 Λ S.1 then (0 : ℝ) else 1)) ≤ μ := by
  classical
  let S₀ : GrassmannSubspace F2 V (j - 1) := Classical.choice inferInstance
  let W₀ : GrassmannSubspace F2 V j := Classical.choice inferInstance
  have hglobal :
      Probability.avg (fun S : GrassmannSubspace F2 V (j - 1) =>
        if grassmannPatchExplainedByList fj1 Λ S then (0 : ℝ) else 1) ≤ μ :=
    grassmannPatchExplainedFailureMass_le_of_mass_ge fj1 Λ hlower
  have hswap :
      Probability.avg (fun S : GrassmannSubspace F2 V (j - 1) =>
        Probability.avg (fun W : GrassmannPatchOver F2 V (k := j) S =>
          if grassmannPatchExplainedByList fj1 Λ S then (0 : ℝ) else 1)) =
        Probability.avg (fun W : GrassmannSubspace F2 V j =>
          Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
            if grassmannPatchExplainedByList fj1 Λ S.1 then (0 : ℝ) else 1)) :=
    grassmann_incidence_swap_of_finiteDimensional
      F2 V (Nat.sub_le j 1) S₀ W₀
      (fun S _W => if grassmannPatchExplainedByList fj1 Λ S then (0 : ℝ) else 1)
  have hleft :
      Probability.avg (fun S : GrassmannSubspace F2 V (j - 1) =>
        Probability.avg (fun W : GrassmannPatchOver F2 V (k := j) S =>
          if grassmannPatchExplainedByList fj1 Λ S then (0 : ℝ) else 1)) =
        Probability.avg (fun S : GrassmannSubspace F2 V (j - 1) =>
          if grassmannPatchExplainedByList fj1 Λ S then (0 : ℝ) else 1) := by
    apply Probability.avg_eq_of_const
    intro S
    exact finiteAvg_const _
  rw [← hswap, hleft]
  exact hglobal

/--
Concrete binary one-step lift for a singleton global functional list.

If `fj1` explains all but `μ` of the `(j-1)`-patches by one global functional and its incidence
agreement with `fj` is at least `1 - ε`, then `fj` explains all but
`2(ε + μ)/(1 - Δ_j)` of the `j`-patches by the same global functional.
-/
theorem lift_explainedMass_one_dimension_concrete {j : ℕ}
    (hj : 2 ≤ j)
    [DecidableEq (V →ₗ[F2] F2)]
    [Fintype (GrassmannSubspace F2 V (j - 1))]
    [Nonempty (GrassmannSubspace F2 V (j - 1))]
    [Fintype (GrassmannSubspace F2 V j)]
    [Nonempty (GrassmannSubspace F2 V j)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      Fintype (GrassmannPatchOver F2 V (k := j) S)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      Nonempty (GrassmannPatchOver F2 V (k := j) S)]
    [∀ W : GrassmannSubspace F2 V j,
      Fintype (GrassmannFaceUnder F2 V (r := j - 1) W)]
    [∀ W : GrassmannSubspace F2 V j,
      Nonempty (GrassmannFaceUnder F2 V (r := j - 1) W)]
    [∀ W : GrassmannSubspace F2 V j,
      DecidableEq (GrassmannFaceUnder F2 V (r := j - 1) W)]
    [∀ S : GrassmannSubspace F2 V (j - 1),
      DecidableEq (GrassmannFunctional F2 V S)]
    (fj : ∀ W : GrassmannSubspace F2 V j, GrassmannFunctional F2 V W)
    (fj1 : ∀ S : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V S)
    (ell : V →ₗ[F2] F2)
    [DecidablePred
      (grassmannPatchExplainedByList fj1 ({ell} : Finset (V →ₗ[F2] F2)))]
    [DecidablePred
      (grassmannPatchExplainedByList fj ({ell} : Finset (V →ₗ[F2] F2)))]
    [∀ W S, Decidable (grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S)]
    {ε μ : ℝ}
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := j - 1) fj fj1)
    (hlower :
      1 - μ ≤ grassmannPatchExplainedMass fj1 ({ell} : Finset (V →ₗ[F2] F2))) :
    1 - highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤
      grassmannPatchExplainedMass fj ({ell} : Finset (V →ₗ[F2] F2)) := by
  classical
  let Explained : GrassmannSubspace F2 V j → Prop :=
    fun W => grassmannPatchExplainedByList fj ({ell} : Finset (V →ₗ[F2] F2)) W
  let IncidenceGood :
      (W : GrassmannSubspace F2 V j) →
        GrassmannFaceUnder F2 V (r := j - 1) W → Prop :=
    fun W S => grassmannGoodFace F2 V (r := j - 1) (k := j) fj fj1 W S
  let LowerExplained :
      (W : GrassmannSubspace F2 V j) →
        GrassmannFaceUnder F2 V (r := j - 1) W → Prop :=
    fun _W S => grassmannPatchExplainedByList fj1
      ({ell} : Finset (V →ₗ[F2] F2)) S.1
  have hdiag_lt_one : grassmannDiagonalMass 2 j < 1 :=
    grassmannDiagonalMass_lt_one (q := 2) (k := j) (by norm_num) hj
  have hdiag :
      ∀ W : GrassmannSubspace F2 V j,
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
          Probability.avg (fun T : GrassmannFaceUnder F2 V (r := j - 1) W =>
            if S = T then (1 : ℝ) else 0)) ≤ grassmannDiagonalMass 2 j := by
    intro W
    have h :=
      grassmann_diagonal_mass_F2 V
        (le_trans (by norm_num : 1 ≤ 2) hj) W
    rw [h]
    norm_num [grassmannDiagonalMass]
  have hpoint :
      ∀ W (S T : GrassmannFaceUnder F2 V (r := j - 1) W), S ≠ T →
        IncidenceGood W S → LowerExplained W S →
        IncidenceGood W T → LowerExplained W T → Explained W := by
    intro W S T hST hSgood hSexpl hTgood hTexpl
    rcases hSexpl with ⟨ellS, hellS_mem, hellS⟩
    rcases hTexpl with ⟨ellT, hellT_mem, hellT⟩
    rw [Finset.mem_singleton] at hellS_mem
    rw [Finset.mem_singleton] at hellT_mem
    subst ellS
    subst ellT
    exact ⟨ell, Finset.mem_singleton_self ell,
      grassmannPatchExplained_of_good_distinct_hyperplaneFaces
        fj fj1 ell W S T hST hSgood hTgood hellS hellT⟩
  have hIncFail :
      Probability.avg (fun W : GrassmannSubspace F2 V j =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
          if IncidenceGood W S then (0 : ℝ) else 1)) ≤ ε := by
    exact grassmannIncidenceFailureMass_le_of_incidenceAgreement_ge
      fj fj1 hinc
  have hLowerFail :
      Probability.avg (fun W : GrassmannSubspace F2 V j =>
        Probability.avg (fun S : GrassmannFaceUnder F2 V (r := j - 1) W =>
          if LowerExplained W S then (0 : ℝ) else 1)) ≤ μ := by
    exact grassmannLowerExplainedFailureMass_underHyperplanes_le_of_patchMass_ge
      fj1 ({ell} : Finset (V →ₗ[F2] F2)) hlower
  have hmain :
      1 - highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤
        Probability.avg (fun W : GrassmannSubspace F2 V j =>
          if Explained W then (1 : ℝ) else 0) :=
    liftExplainedMass_ge_one_sub_of_incidence_and_lowerFailure
      Explained IncidenceGood LowerExplained
      hdiag_lt_one hdiag hpoint hIncFail hLowerFail
  simpa [grassmannPatchExplainedMass, finitePredicateMass, Explained] using hmain

end ConcreteLift

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
