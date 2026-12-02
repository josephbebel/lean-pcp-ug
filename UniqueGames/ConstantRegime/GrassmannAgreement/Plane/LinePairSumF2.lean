import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairCloseF2

/-!
# The third line in a binary plane-line pair

The concrete point-pair BLR checks use the lines spanned by `x`, `y`, and `x + y`.  For the
`PlaneLinePair` sampler the first two lines are already available as `line₁` and `line₂`; this
file records the basic geometry of the third line `sumLineFace`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section PlaneLinePairSum

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_planeLinePairSum : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLinePairSum : NeZero 2 :=
  ⟨by decide⟩

namespace PlaneLinePair

variable {V}

/-- The sum line in a binary plane-line pair is not the first sampled line. -/
theorem sumLineFace_ne_line₁ (p : PlaneLinePair V) :
    p.sumLineFace ≠ p.line₁ := by
  intro hsum_eq
  have hsum_mem_line₁ :
      p.point₁ + p.point₂ ∈ (p.line₁.1 : Submodule F2 V) := by
    have hcarrier :
        (p.sumLineFace.1 : Submodule F2 V) = (p.line₁.1 : Submodule F2 V) := by
      exact congrArg (fun S : GrassmannFaceUnder F2 V (r := 1) p.plane =>
        (S.1 : Submodule F2 V)) hsum_eq
    rw [← hcarrier]
    exact mem_grassmannLineOfNonzero V (p.point₁ + p.point₂)
      p.point₁_add_point₂_ne_zero
  have hpoint₂_mem_line₁ :
      p.point₂ ∈ (p.line₁.1 : Submodule F2 V) := by
    have hcalc : p.point₂ = (p.point₁ + p.point₂) + p.point₁ := by
      calc
        p.point₂ = 0 + p.point₂ := by simp
        _ = (p.point₁ + p.point₁) + p.point₂ := by
          rw [f2_add_self_eq_zero V p.point₁]
        _ = (p.point₁ + p.point₂) + p.point₁ := by abel
    rw [hcalc]
    exact (p.line₁.1 : Submodule F2 V).add_mem hsum_mem_line₁ p.point₁_mem_line
  have hline₂_eq_line₁ :
      p.line₂.1 = p.line₁.1 :=
    grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₂.1
      p.point₂_ne_zero p.point₂_mem_line |>.trans
      (grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₁.1
        p.point₂_ne_zero hpoint₂_mem_line₁).symm
  exact p.distinct (Subtype.ext hline₂_eq_line₁.symm)

/-- The sum line in a binary plane-line pair is not the second sampled line. -/
theorem sumLineFace_ne_line₂ (p : PlaneLinePair V) :
    p.sumLineFace ≠ p.line₂ := by
  intro hsum_eq
  have hsum_mem_line₂ :
      p.point₁ + p.point₂ ∈ (p.line₂.1 : Submodule F2 V) := by
    have hcarrier :
        (p.sumLineFace.1 : Submodule F2 V) = (p.line₂.1 : Submodule F2 V) := by
      exact congrArg (fun S : GrassmannFaceUnder F2 V (r := 1) p.plane =>
        (S.1 : Submodule F2 V)) hsum_eq
    rw [← hcarrier]
    exact mem_grassmannLineOfNonzero V (p.point₁ + p.point₂)
      p.point₁_add_point₂_ne_zero
  have hpoint₁_mem_line₂ :
      p.point₁ ∈ (p.line₂.1 : Submodule F2 V) := by
    have hcalc : p.point₁ = (p.point₁ + p.point₂) + p.point₂ := by
      calc
        p.point₁ = p.point₁ + 0 := by simp
        _ = p.point₁ + (p.point₂ + p.point₂) := by
          rw [f2_add_self_eq_zero V p.point₂]
        _ = (p.point₁ + p.point₂) + p.point₂ := by abel
    rw [hcalc]
    exact (p.line₂.1 : Submodule F2 V).add_mem hsum_mem_line₂ p.point₂_mem_line
  have hline₁_eq_line₂ :
      p.line₁.1 = p.line₂.1 :=
    grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₁.1
      p.point₁_ne_zero p.point₁_mem_line |>.trans
      (grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₂.1
        p.point₁_ne_zero hpoint₁_mem_line₂).symm
  exact p.distinct (Subtype.ext hline₁_eq_line₂)

/-- Rotate `(line₁, line₂)` to `(line₁ + line₂, line₂)`. -/
noncomputable def rotateSumLine₁ (p : PlaneLinePair V) : PlaneLinePair V where
  plane := p.plane
  line₁ := p.sumLineFace
  line₂ := p.line₂
  distinct := p.sumLineFace_ne_line₂

theorem rotateSumLine₁_point₁ (p : PlaneLinePair V) :
    p.rotateSumLine₁.point₁ = p.point₁ + p.point₂ := by
  unfold rotateSumLine₁ PlaneLinePair.point₁
  exact grassmannLinePoint_eq_of_mem V p.sumLineFace.1
    p.point₁_add_point₂_ne_zero
    (by
      exact mem_grassmannLineOfNonzero V (p.point₁ + p.point₂)
        p.point₁_add_point₂_ne_zero)

theorem rotateSumLine₁_point₂ (p : PlaneLinePair V) :
    p.rotateSumLine₁.point₂ = p.point₂ := by
  rfl

theorem rotateSumLine₁_sumLineFace_eq_line₁ (p : PlaneLinePair V) :
    p.rotateSumLine₁.sumLineFace = p.line₁ := by
  apply Subtype.ext
  have hrot_sum : p.rotateSumLine₁.point₁ + p.rotateSumLine₁.point₂ = p.point₁ := by
    rw [rotateSumLine₁_point₁, rotateSumLine₁_point₂]
    calc
      (p.point₁ + p.point₂) + p.point₂
          = p.point₁ + (p.point₂ + p.point₂) := by abel
      _ = p.point₁ + 0 := by rw [f2_add_self_eq_zero V p.point₂]
      _ = p.point₁ := by simp
  have hmem :
      p.point₁ ∈ (p.rotateSumLine₁.sumLineFace.1 : Submodule F2 V) := by
    rw [← hrot_sum]
    exact mem_grassmannLineOfNonzero V
      (p.rotateSumLine₁.point₁ + p.rotateSumLine₁.point₂)
      p.rotateSumLine₁.point₁_add_point₂_ne_zero
  exact
    (grassmannSubspace_one_eq_lineOfNonzero_of_mem V
      p.rotateSumLine₁.sumLineFace.1 p.point₁_ne_zero hmem).trans
      (grassmannSubspace_one_eq_lineOfNonzero_of_mem V p.line₁.1
        p.point₁_ne_zero p.point₁_mem_line).symm

theorem rotateSumLine₁_involutive (p : PlaneLinePair V) :
    p.rotateSumLine₁.rotateSumLine₁ = p := by
  apply (PlaneLinePair.equivSigma (V := V)).injective
  have hsum : p.rotateSumLine₁.sumLineFace = p.line₁ :=
    rotateSumLine₁_sumLineFace_eq_line₁ (V := V) p
  dsimp [rotateSumLine₁] at hsum
  simp [PlaneLinePair.equivSigma, hsum, rotateSumLine₁]

/-- Reindexing equivalence that sends the first sampled line to the third line. -/
noncomputable def rotateSumLine₁Equiv : PlaneLinePair V ≃ PlaneLinePair V where
  toFun := rotateSumLine₁
  invFun := rotateSumLine₁
  left_inv := rotateSumLine₁_involutive
  right_inv := rotateSumLine₁_involutive

/-- The third line of a uniform binary `PlaneLinePair` has the uniform plane-line marginal. -/
theorem sumLineFace_uniform
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    (F : ∀ P : GrassmannSubspace F2 V 2,
      GrassmannFaceUnder F2 V (r := 1) P → ℝ) :
    Probability.avg (fun p : PlaneLinePair V => F p.plane p.sumLineFace) =
      Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
        Probability.avg (fun L : GrassmannFaceUnder F2 V (r := 1) P => F P L)) := by
  calc
    Probability.avg (fun p : PlaneLinePair V => F p.plane p.sumLineFace)
        =
      Probability.avg (fun p : PlaneLinePair V => F p.plane p.line₁) := by
        rw [← avg_comp_equiv (rotateSumLine₁Equiv (V := V))
          (fun p : PlaneLinePair V => F p.plane p.line₁)]
        rfl
    _ =
      Probability.avg (fun P : GrassmannSubspace F2 V 2 =>
        Probability.avg (fun L : GrassmannFaceUnder F2 V (r := 1) P => F P L)) :=
        planeLinePair_line₁_uniform V F

end PlaneLinePair

end PlaneLinePairSum

section PlaneLinePairSumFailure

variable {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

local instance instFactNatPrimeTwo_planeLinePairSumFailure : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLinePairSumFailure : NeZero 2 :=
  ⟨by decide⟩

/--
If plane-line incidence succeeds with probability at least `1 - ε`, then the third sampled line
`line₁ + line₂` in a uniform binary plane-line pair fails with probability at most `ε`.
-/
theorem planeLinePair_sumLineFace_failure_le_of_incidenceAgreement
    [Fintype (GrassmannSubspace F2 V 1)] [Nonempty (GrassmannSubspace F2 V 1)]
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ S : GrassmannSubspace F2 V 1,
      Fintype (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ S : GrassmannSubspace F2 V 1,
      Nonempty (GrassmannPatchOver F2 V (k := 2) S)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ S : GrassmannSubspace F2 V 1,
      DecidableEq (GrassmannFunctional F2 V S)]
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (g : ∀ S : GrassmannSubspace F2 V 1, GrassmannFunctional F2 V S)
    [∀ P S, Decidable (grassmannGoodFace F2 V (r := 1) (k := 2) f g P S)]
    {ε : ℝ}
    (hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 V (r := 1) f g) :
    Probability.avg (fun p : PlaneLinePair V =>
      if grassmannGoodFace F2 V (r := 1) (k := 2) f g p.plane p.sumLineFace then
        (0 : ℝ)
      else 1) ≤ ε := by
  classical
  rw [PlaneLinePair.sumLineFace_uniform (V := V)
    (fun P S =>
      if grassmannGoodFace F2 V (r := 1) (k := 2) f g P S then (0 : ℝ)
      else 1)]
  simpa using
    (grassmannIncidenceFailureMass_le_of_incidenceAgreement_ge
      (V := V) (j := 2) f g hinc)

end PlaneLinePairSumFailure

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
