import UniqueGames.LongCodeMOO.GaussianLastBlock.Mean
import UniqueGames.LongCodeMOO.Gaussian.Witness

/-!
# Regularity of the Gaussian last-support block

The Gaussian last-support block `longCodeCanonicalGaussianLastCoordBlock d i h` is a finite
Hermite sum, hence measurable, integrable and square-integrable under the standard Gaussian
product measure.
-/

namespace UniqueGames
section

open MeasureTheory

noncomputable section

lemma measurable_longCodeCanonicalGaussianLastCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Measurable (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h) := by
  classical
  let s : Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
    Finset.univ.filter
      (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
        longCodeLastCoordBlockPred (q := q) d i v.1.1)
  let α :
      longCodeCanonicalGaussianIndex (q := q) (R := R) d →
        Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℕ :=
    fun v => longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)
  let c : longCodeCanonicalGaussianIndex (q := q) (R := R) d → ℝ :=
    fun v => longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
  have hsum :
      longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
        =
      mooFiniteHermiteSum
        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d) s α c := by
    funext z
    simpa [mooFiniteHermiteSum, s, α, c, longCodeCanonicalGaussianMultiIndex] using
      (longCodeCanonicalGaussianLastCoordBlock_eq_sum (q := q) (R := R) d i h z)
  simpa [hsum] using
    (measurable_mooFiniteHermiteSum
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d) s α c)

lemma integrable_longCodeCanonicalGaussianLastCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Integrable
      (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h)
      (Measure.pi
        (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)) := by
  classical
  let s : Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
    Finset.univ.filter
      (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
        longCodeLastCoordBlockPred (q := q) d i v.1.1)
  let α :
      longCodeCanonicalGaussianIndex (q := q) (R := R) d →
        Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℕ :=
    fun v => longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)
  let c : longCodeCanonicalGaussianIndex (q := q) (R := R) d → ℝ :=
    fun v => longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
  have hsum :
      longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
        =
      mooFiniteHermiteSum
        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d) s α c := by
    funext z
    simpa [mooFiniteHermiteSum, s, α, c, longCodeCanonicalGaussianMultiIndex] using
      (longCodeCanonicalGaussianLastCoordBlock_eq_sum (q := q) (R := R) d i h z)
  simpa [hsum] using
    (integrable_mooFiniteHermiteSum
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d) s α c)

lemma integrable_sq_longCodeCanonicalGaussianLastCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Integrable
      (fun z => (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h z) ^ 2)
      (Measure.pi
        (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
          ProbabilityTheory.gaussianReal 0 1)) := by
  classical
  let s : Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
    Finset.univ.filter
      (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
        longCodeLastCoordBlockPred (q := q) d i v.1.1)
  let α :
      longCodeCanonicalGaussianIndex (q := q) (R := R) d →
        Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℕ :=
    fun v => longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)
  let c : longCodeCanonicalGaussianIndex (q := q) (R := R) d → ℝ :=
    fun v => longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)
  have hsum :
      longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
        =
      mooFiniteHermiteSum
        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d) s α c := by
    funext z
    simpa [mooFiniteHermiteSum, s, α, c, longCodeCanonicalGaussianMultiIndex] using
      (longCodeCanonicalGaussianLastCoordBlock_eq_sum (q := q) (R := R) d i h z)
  simpa [hsum] using
    (integrable_sq_mooFiniteHermiteSum
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d) s α c)

end

end
end UniqueGames
