import UniqueGames.ConstantRegime.GrassmannAgreement.OffDiag.UniformF2

/-!
# Standard off-diagonal Grassmann agreement

This file names the value used by the standard adjacent Grassmann test: sample two distinct
rank-`j - 1` patches spanning a rank-`j` space, and check that their local functionals agree on
their intersection.  It also identifies this adjacent-pair formulation with the explicit
off-diagonal sampler already used in the descent files.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section Agreement

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- The standard adjacent-patch consistency predicate. -/
def grassmannAdjacentPatchConsistent {j : ℕ}
    (f : ∀ P : GrassmannSubspace 𝔽 V (j - 1), GrassmannFunctional 𝔽 V P)
    (a : GrassmannAdjacentPair 𝔽 V (j - 1) j) : Prop :=
  GrassmannFunctional.AgreeOnInf (f a.left) (f a.right)

/--
Off-diagonal Grassmann agreement for rank-`j - 1` patch labels, sampled as adjacent pairs
spanning rank `j`.
-/
def grassmannOffDiagAgreement {j : ℕ}
    [Fintype (GrassmannAdjacentPair 𝔽 V (j - 1) j)]
    (f : ∀ P : GrassmannSubspace 𝔽 V (j - 1), GrassmannFunctional 𝔽 V P)
    [DecidablePred (grassmannAdjacentPatchConsistent f)] : ℝ :=
  finitePredicateMass (grassmannAdjacentPatchConsistent f)

theorem grassmannOffDiagAgreement_nonneg {j : ℕ}
    [Fintype (GrassmannAdjacentPair 𝔽 V (j - 1) j)]
    [Nonempty (GrassmannAdjacentPair 𝔽 V (j - 1) j)]
    (f : ∀ P : GrassmannSubspace 𝔽 V (j - 1), GrassmannFunctional 𝔽 V P)
    [DecidablePred (grassmannAdjacentPatchConsistent f)] :
    0 ≤ grassmannOffDiagAgreement f := by
  unfold grassmannOffDiagAgreement
  exact finitePredicateMass_nonneg (grassmannAdjacentPatchConsistent f)

theorem grassmannOffDiagAgreement_le_one {j : ℕ}
    [Fintype (GrassmannAdjacentPair 𝔽 V (j - 1) j)]
    [Nonempty (GrassmannAdjacentPair 𝔽 V (j - 1) j)]
    (f : ∀ P : GrassmannSubspace 𝔽 V (j - 1), GrassmannFunctional 𝔽 V P)
    [DecidablePred (grassmannAdjacentPatchConsistent f)] :
    grassmannOffDiagAgreement f ≤ 1 := by
  unfold grassmannOffDiagAgreement
  exact finitePredicateMass_le_one (grassmannAdjacentPatchConsistent f)

end Agreement

section ExplicitSampler

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

local instance instFactNatPrimeTwo_offDiagAgreement : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_offDiagAgreement : NeZero 2 :=
  ⟨by decide⟩

/-- The same consistency predicate, expressed on the explicit off-diagonal sampler. -/
def grassmannOffDiagSamplerPatchConsistent {j : ℕ}
    (f : ∀ P : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V P)
    (s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) j) : Prop :=
  GrassmannFunctional.AgreeOnInf (f s.faces.left.1) (f s.faces.right.1)

/--
The adjacent-pair definition of off-diagonal agreement agrees with the explicit sampler
definition used by the descent layer.
-/
theorem grassmannOffDiagAgreement_eq_sampler_F2 {j : ℕ} (hj : 1 ≤ j)
    [Fintype (GrassmannAdjacentPair F2 V (j - 1) j)]
    [Fintype (GrassmannOffDiagSampler (𝔽 := F2) (V := V) j)]
    (f : ∀ P : GrassmannSubspace F2 V (j - 1), GrassmannFunctional F2 V P)
    [DecidablePred (grassmannAdjacentPatchConsistent f)]
    [DecidablePred (grassmannOffDiagSamplerPatchConsistent f)] :
    grassmannOffDiagAgreement f =
      finitePredicateMass (grassmannOffDiagSamplerPatchConsistent f) := by
  classical
  let e := grassmannAdjacentPairEquivOffDiagSampler
    (𝔽 := F2) (V := V) (k := j) hj
  let H : GrassmannOffDiagSampler (𝔽 := F2) (V := V) j → ℝ :=
    fun s => if grassmannOffDiagSamplerPatchConsistent f s then (1 : ℝ) else 0
  unfold grassmannOffDiagAgreement finitePredicateMass
  calc
    Probability.avg (fun a : GrassmannAdjacentPair F2 V (j - 1) j =>
        if grassmannAdjacentPatchConsistent f a then (1 : ℝ) else 0)
        =
      Probability.avg (fun a : GrassmannAdjacentPair F2 V (j - 1) j => H (e a)) := by
        apply Probability.avg_eq_of_const
        intro a
        simp [H, e, grassmannAdjacentPatchConsistent, grassmannAdjacentPairEquivOffDiagSampler,
          grassmannOffDiagSamplerPatchConsistent]
        by_cases ha : (f a.left).AgreeOnInf (f a.right) <;> simp [ha]
    _ = Probability.avg H := by
        exact avg_comp_equiv e H
    _ =
      Probability.avg (fun s : GrassmannOffDiagSampler (𝔽 := F2) (V := V) j =>
        if grassmannOffDiagSamplerPatchConsistent f s then (1 : ℝ) else 0) := rfl

end ExplicitSampler

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
