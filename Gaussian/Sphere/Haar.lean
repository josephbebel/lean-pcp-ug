import Gaussian.Sphere.OrthogonalGroup
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The Haar probability measure on `O(n)`, the law of a uniformly random rotation

`Gaussian.Sphere.OrthogonalGroup` proves that the real orthogonal group is compact. This file uses
that to build the Haar probability measure on `O(n)` and proves it is invariant under *right*
translation as well as left translation (compact groups are unimodular; Mathlib has no lemma for
this, so it is derived here from `MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace`).

Right invariance is the property used in §6 of Eldan–Moshkovitz, *Reduction From Non-Unique
Games To Boolean Unique Games* (ECCC TR20-093), which integrates over a uniformly random
hyperplane `Θ^⊥`: the predicate `UniqueGames.EldanMoshkovitz.IsUniformFrameLaw` asks for a
probability measure that is a.e. a co-isometry and invariant under `A ↦ A Q` for orthogonal `Q`.

## Implementation notes

This file declares `MeasurableSpace` and `BorelSpace` instances for `Matrix (Fin m) (Fin n) ℝ`
(Mathlib declares neither, because `Matrix` is a `def` rather than an abbreviation, so the `Pi`
instances are not found). Every file importing this one sees them.

## Main declarations

* `Matrix.orthogonalHaar n`: the Haar probability measure on `O(n)`
* `Matrix.isProbabilityMeasure_orthogonalHaar`
* `Matrix.orthogonalHaar_map_mul_left`: left invariance (from Mathlib)
* `Matrix.orthogonalHaar_map_mul_right`: right invariance
-/

open MeasureTheory MeasureTheory.Measure TopologicalSpace

/-- The product σ-algebra on real matrices.  Mathlib has no `MeasurableSpace` instance for
`Matrix`, which is a `def` rather than an abbreviation, so we supply the canonical one. -/
instance _root_.Gaussian.instMeasurableSpaceMatrixReal (m n : ℕ) :
    MeasurableSpace (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin m → Fin n → ℝ))

/-- The product σ-algebra on real matrices is the Borel σ-algebra of the product topology. -/
instance _root_.Gaussian.instBorelSpaceMatrixReal (m n : ℕ) :
    BorelSpace (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (BorelSpace (Fin m → Fin n → ℝ))

namespace Matrix

variable {n : ℕ}

/-- `O(n)` is nonempty (it contains the identity). -/
instance instNonemptyOrthogonalGroup (n : ℕ) :
    Nonempty (Matrix.orthogonalGroup (Fin n) ℝ) := ⟨1⟩

/-- **The Haar probability measure on `O(n)`** — the law of a uniformly random rotation.  It is
the (unique) left-invariant Borel probability measure on the compact group `O(n)`. -/
noncomputable def orthogonalHaar (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Measure.haarMeasure ⊤

instance instIsHaarMeasureOrthogonalHaar (n : ℕ) : IsHaarMeasure (orthogonalHaar n) := by
  unfold orthogonalHaar
  infer_instance

instance instIsMulLeftInvariantOrthogonalHaar (n : ℕ) :
    IsMulLeftInvariant (orthogonalHaar n) := by
  unfold orthogonalHaar
  infer_instance

/-- The total mass is `1`: `haarMeasure K₀ K₀ = 1` with `K₀ = ⊤`. -/
@[simp] theorem orthogonalHaar_univ (n : ℕ) : orthogonalHaar n Set.univ = 1 := by
  have h := Measure.haarMeasure_self
    (K₀ := (⊤ : PositiveCompacts (Matrix.orthogonalGroup (Fin n) ℝ)))
  rwa [PositiveCompacts.coe_top] at h

instance isProbabilityMeasure_orthogonalHaar (n : ℕ) :
    IsProbabilityMeasure (orthogonalHaar n) :=
  ⟨orthogonalHaar_univ n⟩

/-- Left invariance: `A ↦ Q * A` preserves `orthogonalHaar n`. -/
theorem orthogonalHaar_map_mul_left (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthogonalHaar n).map (fun A => Q * A) = orthogonalHaar n :=
  map_mul_left_eq_self (orthogonalHaar n) Q

/-- **Right invariance of the Haar probability measure on `O(n)`.**  Compact groups are
unimodular; Mathlib does not state this, so it is derived here: `map (· * Q) μ` is again a
left-invariant finite measure, hence a scalar multiple of `μ` by
`isMulInvariant_eq_smul_of_compactSpace`, and comparing total masses forces the scalar to be
`1`. -/
theorem orthogonalHaar_map_mul_right (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (orthogonalHaar n).map (fun A => A * Q) = orthogonalHaar n := by
  set μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ) := orthogonalHaar n with hμ
  set μ' : Measure (Matrix.orthogonalGroup (Fin n) ℝ) := μ.map (fun A => A * Q) with hμ'
  -- `μ'` is a probability measure: right translation is measurable.
  have hmeas : Measurable (fun A : Matrix.orthogonalGroup (Fin n) ℝ => A * Q) :=
    measurable_mul_const Q
  have hprob : IsProbabilityMeasure μ' := by
    rw [hμ']
    infer_instance
  -- `μ'` is still left invariant, and finite, hence a scalar multiple of `μ`.
  have hleft : IsMulLeftInvariant μ' := by
    rw [hμ']
    infer_instance
  have hsmul : μ' = Measure.haarScalarFactor μ' μ • μ :=
    Measure.isMulInvariant_eq_smul_of_compactSpace μ' μ
  -- Compare total masses: both sides give `1`, forcing the scalar factor to be `1`.
  have huniv : μ' Set.univ = 1 := hprob.measure_univ
  have huniv' : (Measure.haarScalarFactor μ' μ • μ) Set.univ
      = (Measure.haarScalarFactor μ' μ : ENNReal) := by
    simp [hμ]
  have hone : (Measure.haarScalarFactor μ' μ : ENNReal) = 1 := by
    rw [← huniv', ← hsmul, huniv]
  have hfac : Measure.haarScalarFactor μ' μ = 1 := by exact_mod_cast hone
  rw [hsmul, hfac, one_smul]

end Matrix
