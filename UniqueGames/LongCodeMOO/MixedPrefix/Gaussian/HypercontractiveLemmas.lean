import UniqueGames.LongCodeMOO.GaussianLastBlock.CoeffMass
import UniqueGames.LongCodeMOO.GaussianLastBlock.Mean

/-!
# The Gaussian last-support block as a finite Hermite sum

Helper lemmas for hypercontractive bounds on the Gaussian last-support block: the block is a
finite Hermite sum (`longCodeCanonicalGaussianLastCoordFiniteHermiteSum`) whose multi-indices are
injective on the block and of degree at most `d`, and whose squared coefficients sum to the
last-support Fourier mass `longCodeCanonicalGaussianLastCoordBlockMass`. They are stated
separately so that larger proofs can use them without re-elaborating the index-set bookkeeping.
-/

namespace UniqueGames
section
open Gaussian

noncomputable section

/-- The Gaussian coordinates (frequency, real or imaginary part) of the frequencies in the
last-support block at `i`. -/
def longCodeCanonicalGaussianLastCoordBlockSupport
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) :
    Finset (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
  Finset.univ.filter
    (fun v : longCodeCanonicalGaussianIndex (q := q) (R := R) d =>
      longCodeLastCoordBlockPred (q := q) d i v.1.1)

/-- The Hermite multi-index of each Gaussian coordinate of the canonical witness (a single
Hermite polynomial of the frequency's degree in that coordinate). -/
def longCodeCanonicalGaussianLastCoordBlockMultiIndex
    {q R : ℕ} [NeZero q] (d : ℕ) :
    longCodeCanonicalGaussianIndex (q := q) (R := R) d →
      Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℕ :=
  fun v => longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)

/-- The canonical Gaussian coefficient attached to each Gaussian coordinate. -/
def longCodeCanonicalGaussianLastCoordBlockCoeff
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    longCodeCanonicalGaussianIndex (q := q) (R := R) d → ℝ :=
  fun v => longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)

/-- The Gaussian last-support block at `i`, written as the finite Hermite sum over
`longCodeCanonicalGaussianLastCoordBlockSupport d i`. It is marked irreducible below, so it is
unfolded only through
`longCodeCanonicalGaussianLastCoordFiniteHermiteSum_eq_mooFiniteHermiteSum`. -/
def longCodeCanonicalGaussianLastCoordFiniteHermiteSum
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ :=
  mooFiniteHermiteSum
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i)
    (longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d)
    (longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h)

/-- The last-support Fourier mass `∑ |ĥ(α)|²` over the frequencies `α` with
`longCodeLastCoordBlockPred d i α`. It is marked irreducible below. -/
def longCodeCanonicalGaussianLastCoordBlockMass
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) : ℝ :=
  Finset.sum
    (Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
    (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

attribute [irreducible] longCodeCanonicalGaussianLastCoordFiniteHermiteSum
attribute [irreducible] longCodeCanonicalGaussianLastCoordBlockMass

lemma longCodeCanonicalGaussianLastCoordFiniteHermiteSum_eq_mooFiniteHermiteSum
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h
      =
    mooFiniteHermiteSum
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i)
      (longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d)
      (longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h) := by
  unfold longCodeCanonicalGaussianLastCoordFiniteHermiteSum
  rfl

lemma longCodeCanonicalGaussianMultiIndex_injective_on_lastCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) :
    Set.InjOn
      (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d ∘ some)
      {v : longCodeCanonicalGaussianIndex (q := q) (R := R) d |
        v ∈ longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i} := by
  let α :
      longCodeCanonicalGaussianIndex (q := q) (R := R) d →
        Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℕ :=
    fun u => longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some u)
  intro u hu v hv huv
  have hui : longCodeLastCoordBlockPred (q := q) d i u.1.1 := (Finset.mem_filter.mp hu).2
  have hvi : longCodeLastCoordBlockPred (q := q) d i v.1.1 := (Finset.mem_filter.mp hv).2
  let eu := longCodeCanonicalGaussianEquiv (q := q) (R := R) d u
  let ev := longCodeCanonicalGaussianEquiv (q := q) (R := R) d v
  have hdeg_u : 0 < longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R) := by
    have hune : (u.1.1.1 : LongCodePoint q R) ≠ 0 := by
      intro huzero
      exact hui.1 (by simp [huzero])
    exact longCodeDegree_pos_of_ne_zero' (q := q) (R := R) hune
  have hcoord : eu = ev := by
    by_contra hne
    have hleft : α u eu = α v eu := by
      simpa [α, eu] using congrArg (fun f => f eu) huv
    have hright_zero : α v eu = 0 := by
      dsimp [α]
      exact mooSingleCoordMultiIndex_apply_of_ne
        (m := longCodeDegree (q := q) (R := R) (v.1.1.1 : LongCodePoint q R))
        hne
    have hleft_val :
        α u eu = longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R) := by
      dsimp [α]
      simpa [α, longCodeCanonicalGaussianMultiIndex] using
        mooSingleCoordMultiIndex_apply_self
          (k := eu)
          (m := longCodeDegree (q := q) (R := R) (u.1.1.1 : LongCodePoint q R))
    rw [hleft_val, hright_zero] at hleft
    exact Nat.ne_of_gt hdeg_u hleft
  exact (longCodeCanonicalGaussianEquiv (q := q) (R := R) d).injective hcoord

lemma multiDegree_longCodeCanonicalGaussianMultiIndex_some_le_of_lastCoordBlock
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (v : longCodeCanonicalGaussianIndex (q := q) (R := R) d)
    (hv : v ∈ longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i) :
    multiDegree
        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v))
      ≤ d := by
  have hpred : longCodeLastCoordBlockPred (q := q) d i v.1.1 := (Finset.mem_filter.mp hv).2
  simpa [longCodeCanonicalGaussianMultiIndex, multiDegree_mooSingleCoordMultiIndex] using
    hpred.2.1

lemma sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq_filter_normSq
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Finset.sum
        (longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i)
        (fun v =>
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ (2 : ℕ))
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  simpa [longCodeCanonicalGaussianLastCoordBlockSupport] using
    sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq
    (q := q) (R := R) d i h

lemma longCodeCanonicalGaussianLastCoordBlock_degreeBound
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) :
    ∀ v ∈ longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i,
      multiDegree
        (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d v)
      ≤ d := by
  intro v hv
  simpa [longCodeCanonicalGaussianLastCoordBlockMultiIndex] using
    multiDegree_longCodeCanonicalGaussianMultiIndex_some_le_of_lastCoordBlock
      (q := q) (R := R) d i v hv

lemma longCodeCanonicalGaussianLastCoordBlock_multiIndex_injOn
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) :
    Set.InjOn
      (longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d)
      (↑(longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i) :
        Set (longCodeCanonicalGaussianIndex (q := q) (R := R) d)) := by
  change Set.InjOn
    (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d ∘ some)
    (↑(longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i) :
      Set (longCodeCanonicalGaussianIndex (q := q) (R := R) d))
  exact longCodeCanonicalGaussianMultiIndex_injective_on_lastCoordBlock
    (q := q) (R := R) d i

lemma sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Finset.sum
        (longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i)
        (fun v =>
          (longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h v) ^ (2 : ℕ))
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  simpa [longCodeCanonicalGaussianLastCoordBlockCoeff] using
    sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq_filter_normSq
      (q := q) (R := R) d i h

lemma longCodeCanonicalGaussianLastCoordBlock_eq_finiteHermiteSum
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    let n := longCodeCanonicalGaussianDim (q := q) (R := R) d
    let s := longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i
    let α := longCodeCanonicalGaussianLastCoordBlockMultiIndex (q := q) (R := R) d
    let c := longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h
    longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
      =
    mooFiniteHermiteSum (n := n) s α c := by
  classical
  funext z
  simp [mooFiniteHermiteSum, longCodeCanonicalGaussianLastCoordBlock_eq_sum,
    longCodeCanonicalGaussianMultiIndex, longCodeCanonicalGaussianLastCoordBlockSupport,
    longCodeCanonicalGaussianLastCoordBlockMultiIndex, longCodeCanonicalGaussianLastCoordBlockCoeff]

lemma longCodeCanonicalGaussianLastCoordBlock_eq_namedFiniteHermiteSum
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h
      =
    longCodeCanonicalGaussianLastCoordFiniteHermiteSum (q := q) (R := R) d i h := by
  simpa [longCodeCanonicalGaussianLastCoordFiniteHermiteSum] using
    longCodeCanonicalGaussianLastCoordBlock_eq_finiteHermiteSum
      (q := q) (R := R) d i h

lemma sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff_eq_mass
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Finset.sum
        (longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i)
        (fun v =>
          (longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h v) ^ (2 : ℕ))
      =
    longCodeCanonicalGaussianLastCoordBlockMass (q := q) (R := R) d i h := by
  simpa [longCodeCanonicalGaussianLastCoordBlockMass] using
    sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d i h

end

end
end UniqueGames
