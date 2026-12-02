import UniqueGames.LongCodeMOO.Coordinates.LowDegreeProjection
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Gaussian.NoiseStability.CauchySchwarz
import Gaussian.Hypercontractivity.Contractions
import Gaussian.Hermite.Multi.Mean
import Gaussian.Hermite.Multi.CorrelatedExpectation

/-!
# Canonical Gaussian polynomial of a long-code function

This file provides:

* finite sums of normalized multivariate Hermite polynomials, with their exact Gaussian mean and
  Gaussian noise stability;
* the canonical low-degree Gaussian polynomial `longCodeCanonicalGaussianPoly d h` of a long-code
  function `h`, built from its Fourier coefficients of degree at most `d` with separate
  real/imaginary channels;
* the identity between its Gaussian noise stability and the low-degree weighted Fourier mass
  `∑_{|α| ≤ d} ρ^{|α|} |ĥ(α)|²`
  (`longCodeLowDegreeWeightedFourierMass_eq_gaussianNoiseStability_canonical`).

These identities concern the Gaussian side only; the invariance theorem also needs the comparison
with the discrete function.
-/

namespace UniqueGames
section

open scoped BigOperators
open Gaussian

noncomputable section

/-- The multi-index on `Fin n` with value `m` at coordinate `k` and `0` elsewhere. -/
def mooSingleCoordMultiIndex
    (n : ℕ) (k : Fin n) (m : ℕ) : Fin n → ℕ :=
  fun j => if j = k then m else 0

lemma mooSingleCoordMultiIndex_apply_self
    {n : ℕ} (k : Fin n) (m : ℕ) :
    mooSingleCoordMultiIndex n k m k = m := by
  simp [mooSingleCoordMultiIndex]

lemma mooSingleCoordMultiIndex_apply_of_ne
    {n : ℕ} {k j : Fin n} (m : ℕ) (hjk : j ≠ k) :
    mooSingleCoordMultiIndex n k m j = 0 := by
  simp [mooSingleCoordMultiIndex, hjk]

lemma multiDegree_mooSingleCoordMultiIndex
    {n : ℕ} (k : Fin n) (m : ℕ) :
    multiDegree (n := n) (mooSingleCoordMultiIndex n k m) = m := by
  classical
  unfold multiDegree
  rw [Finset.sum_eq_single k]
  · simp [mooSingleCoordMultiIndex]
  · intro j _ hj
    simp [mooSingleCoordMultiIndex, hj]
  · intro hk
    exfalso
    exact hk (Finset.mem_univ k)

lemma gaussianMean_hermiteNormalizedMulti
    {n : ℕ} (α : Fin n → ℕ) :
    _root_.gaussianMean n (hermiteNormalizedMulti (n := n) α) =
      if α = 0 then 1 else 0 := by
  by_cases hα : α = 0
  · subst hα
    have hmean :=
      gaussianMean_hermiteMulti (n := n) (0 : Fin n → ℕ)
    simpa [_root_.gaussianMean, hermiteNormalizedMulti] using hmean
  · have hmean :=
      gaussianMean_hermiteMulti (n := n) α
    have hmean0 : _root_.gaussianMean n (hermiteMulti (n := n) α) = 0 := by
      simpa [hα] using hmean
    have hmean0' :
        (∫ (a : Fin n → ℝ), hermiteMulti (n := n) α a
          ∂MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1) = 0 := by
      simpa [_root_.gaussianMean] using hmean0
    have hrewrite :
        (fun x : Fin n → ℝ => hermiteNormalizedMulti (n := n) α x) =
          fun x =>
            (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
              hermiteMulti (n := n) α x := by
      funext x
      simp [hermiteNormalizedMulti, div_eq_mul_inv, mul_comm]
    rw [_root_.gaussianMean, hrewrite, MeasureTheory.integral_const_mul]
    rw [hmean0']
    simp [hα]

/-- The finite Hermite sum `∑_{i ∈ s} c_i H_{α_i}`, where `H_α` is the normalized multivariate
Hermite polynomial `hermiteNormalizedMulti α`. -/
def mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun x => Finset.sum s (fun i => c i * hermiteNormalizedMulti (n := n) (α i) x)

lemma gaussianMean_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ)
    (hzero : ∀ i ∈ s, α i ≠ 0) :
    _root_.gaussianMean n (mooFiniteHermiteSum (n := n) s α c) = 0 := by
  unfold _root_.gaussianMean mooFiniteHermiteSum
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero ?_
    intro i hi
    rw [MeasureTheory.integral_const_mul]
    have hmean := gaussianMean_hermiteNormalizedMulti (n := n) (α i)
    simp [_root_.gaussianMean] at hmean
    rw [hmean]
    simp [hzero i hi]
  · intro i hi
    exact (hermiteNormalizedMulti_integrable_gaussianPi (n := n) (α i)).const_mul (c i)

lemma gaussianNoiseStability_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ)
    (hinj : Set.InjOn α ↑s) :
    gaussianNoiseStability n ρ (mooFiniteHermiteSum (n := n) s α c) =
      Finset.sum s (fun i => ρ ^ multiDegree (n := n) (α i) * (c i) ^ 2) := by
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  have hterm_int :
      ∀ i ∈ s, ∀ j ∈ s,
        MeasureTheory.Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            (c i * c j) *
              (hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).1) *
                hermiteNormalizedMulti (n := n) (α j) (fun k => (xy k).2)))
          (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    intro i hi j hj
    have hXi :
        MeasureTheory.MemLp
          (fun xy : Fin n → ℝ × ℝ =>
            hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).1))
          2
          (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
      change MeasureTheory.MemLp
        (hermiteNormalizedMulti (n := n) (α i) ∘ Gaussian.Hermite.X (n := n)) 2
        (Gaussian.Hermite.μbiv (n := n) ρ)
      exact (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) (α i)).comp_measurePreserving
        (Gaussian.Hermite.measurePreserving_X (n := n) ρ)
    have hYj :
        MeasureTheory.MemLp
          (fun xy : Fin n → ℝ × ℝ =>
            hermiteNormalizedMulti (n := n) (α j) (fun k => (xy k).2))
          2
          (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
      change MeasureTheory.MemLp
        (hermiteNormalizedMulti (n := n) (α j) ∘ Gaussian.Hermite.Y (n := n)) 2
        (Gaussian.Hermite.μbiv (n := n) ρ)
      exact (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) (α j)).comp_measurePreserving
        (Gaussian.measurePreserving_Y_of_sq_le_one (n := n) ρ hρsq)
    exact (MeasureTheory.MemLp.integrable_mul (p := 2) (q := 2) hXi hYj).const_mul (c i * c j)
  have hsum_int :
      ∀ i ∈ s,
        MeasureTheory.Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            Finset.sum s (fun j =>
              (c i * c j) *
                (hermiteNormalizedMulti (n := n) (α i) (fun k => (xy k).1) *
                  hermiteNormalizedMulti (n := n) (α j) (fun k => (xy k).2))))
          (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    intro i hi
    exact MeasureTheory.integrable_finsetSum s (fun j hj => hterm_int i hi j hj)
  rw [Gaussian.gaussianNoiseStability_eq_gaussianExpectation]
  unfold mooFiniteHermiteSum
  have hexpand :
      Gaussian.gaussianExpectation (n := n) ρ
      (fun x y =>
        (Finset.sum s (fun i => c i * hermiteNormalizedMulti (n := n) (α i) x)) *
          (Finset.sum s (fun i => c i * hermiteNormalizedMulti (n := n) (α i) y))) =
      Gaussian.gaussianExpectation (n := n) ρ
        (fun x y =>
          Finset.sum s (fun i =>
            Finset.sum s (fun j =>
              (c i * c j) *
                (hermiteNormalizedMulti (n := n) (α i) x *
                  hermiteNormalizedMulti (n := n) (α j) y)))) := by
    congr 1
    funext x y
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    ring
  rw [hexpand]
  unfold Gaussian.gaussianExpectation
  rw [MeasureTheory.integral_finsetSum]
  · calc
      Finset.sum s (fun i =>
        ∫ (a : Fin n → ℝ × ℝ),
          Finset.sum s (fun j =>
            (c i * c j) *
              (hermiteNormalizedMulti (n := n) (α i) (fun k => (a k).1) *
                hermiteNormalizedMulti (n := n) (α j) (fun k => (a k).2)))
          ∂MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ))
        =
      Finset.sum s (fun i =>
        Finset.sum s (fun j =>
          (c i * c j) * (if α i = α j then ρ ^ multiDegree (n := n) (α i) else 0))) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [MeasureTheory.integral_finsetSum]
          · refine Finset.sum_congr rfl ?_
            intro j hj
            have hcorr :=
              correlatedExpectation_hermiteNormalizedMulti
                (n := n) (α i) (α j) ρ hρ
            simpa [Gaussian.gaussianExpectation, MeasureTheory.integral_const_mul,
              mul_assoc, mul_left_comm, mul_comm] using
              congrArg (fun x => (c i * c j) * x) hcorr
          · intro j hj
            exact hterm_int i hi j hj
    _ =
      Finset.sum s (fun i => (c i * c i) * (ρ ^ multiDegree (n := n) (α i))) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hdiag :
            Finset.sum s (fun j =>
              (c i * c j) * (if α i = α j then ρ ^ multiDegree (n := n) (α i) else 0))
              =
            (c i * c i) * (ρ ^ multiDegree (n := n) (α i)) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j hj hji
            have hneq : α i ≠ α j := by
              intro hij
              exact hji (hinj (by simpa using hj) (by simpa using hi) hij.symm)
            simp [hneq]
          · intro his
            exact (his hi).elim
        exact hdiag
    _ = Finset.sum s (fun i => ρ ^ multiDegree (n := n) (α i) * (c i) ^ 2) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
  · intro i hi
    exact hsum_int i hi

/-- The nonzero characters `β` of degree at most `d`. -/
def longCodeLowDegreeNonzeroFinset
    {q R : ℕ} [NeZero q] (d : ℕ) : Finset (LongCodePoint q R) :=
  Finset.univ.filter
    (fun β : LongCodePoint q R => β ≠ 0 ∧ longCodeDegree (q := q) β ≤ d)

/-- Index set of the canonical Gaussian variables: one pair (real channel, imaginary channel) for
each nonzero character of degree at most `d`. -/
def longCodeCanonicalGaussianIndex
    {q R : ℕ} [NeZero q] (d : ℕ) :=
  (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d).attach × Fin 2

instance instFintypeLongCodeCanonicalGaussianIndex
    {q R : ℕ} [NeZero q] (d : ℕ) :
    Fintype (longCodeCanonicalGaussianIndex (q := q) (R := R) d) :=
  by
    classical
    dsimp [longCodeCanonicalGaussianIndex]
    infer_instance

instance instFintypeOptionLongCodeCanonicalGaussianIndex
    {q R : ℕ} [NeZero q] (d : ℕ) :
    Fintype (Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d)) :=
  by
    classical
    infer_instance

/-- The number of canonical Gaussian variables. -/
def longCodeCanonicalGaussianDim
    {q R : ℕ} [NeZero q] (d : ℕ) : ℕ :=
  Fintype.card (longCodeCanonicalGaussianIndex (q := q) (R := R) d)

/-- An enumeration of the canonical Gaussian index set by `Fin (longCodeCanonicalGaussianDim d)`. -/
def longCodeCanonicalGaussianEquiv
    {q R : ℕ} [NeZero q] (d : ℕ) :
    longCodeCanonicalGaussianIndex (q := q) (R := R) d ≃
      Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) :=
  Fintype.equivFin (longCodeCanonicalGaussianIndex (q := q) (R := R) d)

/-- The coefficient of a canonical Gaussian variable: `Re ĥ(β)` on the real channel and `Im ĥ(β)`
on the imaginary channel. -/
def longCodeCanonicalGaussianCoeff
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R)
    (u : longCodeCanonicalGaussianIndex (q := q) (R := R) d) : ℝ :=
  if u.2 = 0 then
    Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h u.1.1)
  else
    Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h u.1.1)

/-- The multi-index of each term of the canonical polynomial: `0` for the constant term, and for
the variable attached to `β` the single-coordinate index of order `|β|` at that variable. -/
def longCodeCanonicalGaussianMultiIndex
    {q R : ℕ} [NeZero q] (d : ℕ)
    (u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d)) :
    Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℕ :=
  match u with
  | none => 0
  | some v =>
      mooSingleCoordMultiIndex
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (longCodeCanonicalGaussianEquiv (q := q) (R := R) d v)
        (longCodeDegree (q := q) (R := R) v.1.1)

/-- The coefficient of each term of the canonical polynomial: the mean of `h` for the constant term,
otherwise `longCodeCanonicalGaussianCoeff`. -/
def longCodeCanonicalGaussianCoeffWithConst
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R)
    (u : Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d)) : ℝ :=
  match u with
  | none => longCodeMean h
  | some v => longCodeCanonicalGaussianCoeff (q := q) (R := R) d h v

/-- The canonical Gaussian polynomial of `h` at degree `d`:
`E h + ∑_{β ≠ 0, |β| ≤ d} (Re ĥ(β) H_{|β|}(z_{β,re}) + Im ĥ(β) H_{|β|}(z_{β,im}))`, with `H_m` the
normalized one-variable Hermite polynomial of degree `m`. -/
def longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    (Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) → ℝ :=
  mooFiniteHermiteSum
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (s := Finset.univ)
    (α := longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
    (c := longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h)

lemma longCodeDegree_pos_of_ne_zero'
    {q R : ℕ} [NeZero q] {α : LongCodePoint q R} (hα : α ≠ 0) :
    0 < longCodeDegree (q := q) (R := R) α := by
  classical
  have hne : (longCodeSupport (q := q) α).Nonempty := by
    by_contra hEmpty
    apply hα
    funext i
    by_cases hi : α i = 0
    · exact hi
    · exfalso
      exact hEmpty ⟨i, by simp [longCodeSupport, hi]⟩
  unfold longCodeDegree
  exact Finset.card_pos.mpr hne

lemma longCodeCanonicalGaussianMultiIndex_ne_zero
    {q R : ℕ} [NeZero q] (d : ℕ)
    (u : longCodeCanonicalGaussianIndex (q := q) (R := R) d) :
    longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some u) ≠ 0 := by
  have hβ : u.1.1.1 ∈ longCodeLowDegreeNonzeroFinset (q := q) (R := R) d := u.1.1.2
  intro hzero
  have hdeg0 : longCodeDegree (q := q) (R := R) u.1.1.1 = 0 := by
    have := congrArg
      (fun f =>
        f (longCodeCanonicalGaussianEquiv (q := q) (R := R) d u)) hzero
    simp [longCodeCanonicalGaussianMultiIndex, mooSingleCoordMultiIndex] at this
    exact this
  have hne : u.1.1.1 ≠ 0 := by
    simpa [longCodeLowDegreeNonzeroFinset] using (Finset.mem_filter.mp hβ).2.1
  have hsupp0 : longCodeSupport (q := q) u.1.1.1 = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa [longCodeDegree] using hdeg0
  have : u.1.1.1 = 0 := by
    funext i
    by_cases hi : u.1.1.1 i = 0
    · simp [hi]
    · have : i ∈ longCodeSupport (q := q) u.1.1.1 := by
        simp [longCodeSupport, hi]
      have : False := by
        simp [hsupp0] at this
      exact False.elim this
  exact hne this

lemma longCodeCanonicalGaussianMultiIndex_injective
    {q R : ℕ} [NeZero q] (d : ℕ) :
    Set.InjOn
      (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
      (Set.univ : Set (Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d))) := by
  intro u hu v hv huv
  cases u with
  | none =>
      cases v with
      | none => rfl
      | some v =>
          exfalso
          exact longCodeCanonicalGaussianMultiIndex_ne_zero (q := q) (R := R) d v
            (by simpa [longCodeCanonicalGaussianMultiIndex] using huv.symm)
  | some u =>
      cases v with
      | none =>
          exfalso
          exact longCodeCanonicalGaussianMultiIndex_ne_zero (q := q) (R := R) d u
            (by simpa [longCodeCanonicalGaussianMultiIndex] using huv)
      | some v =>
          have hcoord :
              longCodeCanonicalGaussianEquiv (q := q) (R := R) d u =
                longCodeCanonicalGaussianEquiv (q := q) (R := R) d v := by
            have hu_mem : u.1.1.1 ∈ longCodeLowDegreeNonzeroFinset (q := q) (R := R) d := u.1.1.2
            have hu_ne : u.1.1.1 ≠ 0 := by
              simpa [longCodeLowDegreeNonzeroFinset] using
                (Finset.mem_filter.mp hu_mem).2.1
            have hdeg_pos :
                0 < longCodeDegree (q := q) (R := R) u.1.1.1 :=
              longCodeDegree_pos_of_ne_zero' (q := q) (R := R) hu_ne
            have := congrArg
              (fun f =>
                f (longCodeCanonicalGaussianEquiv (q := q) (R := R) d u)) huv
            by_cases hEq :
                longCodeCanonicalGaussianEquiv (q := q) (R := R) d u =
                  longCodeCanonicalGaussianEquiv (q := q) (R := R) d v
            · exact hEq
            · exfalso
              simp [longCodeCanonicalGaussianMultiIndex, mooSingleCoordMultiIndex, hEq] at this
              exact (Nat.ne_of_gt hdeg_pos) this
          exact congrArg some ((longCodeCanonicalGaussianEquiv (q := q) (R := R) d).injective hcoord)

lemma gaussianMean_longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    _root_.gaussianMean (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (longCodeCanonicalGaussianPoly (q := q) (R := R) d h) =
      longCodeMean h := by
  unfold longCodeCanonicalGaussianPoly
  unfold mooFiniteHermiteSum _root_.gaussianMean
  rw [MeasureTheory.integral_finsetSum]
  · rw [Finset.sum_eq_single none]
    · rw [MeasureTheory.integral_const_mul]
      have hmean :=
        gaussianMean_hermiteNormalizedMulti
          (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d none)
      simp [_root_.gaussianMean] at hmean
      rw [hmean]
      simp [longCodeCanonicalGaussianCoeffWithConst, longCodeCanonicalGaussianMultiIndex]
    · intro u hu hune
      have hnonzero :
          longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u ≠ 0 := by
        cases u with
        | none => exact (hune rfl).elim
        | some v => exact longCodeCanonicalGaussianMultiIndex_ne_zero (q := q) (R := R) d v
      rw [MeasureTheory.integral_const_mul]
      have hmean :=
        gaussianMean_hermiteNormalizedMulti
          (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d u)
      simp [_root_.gaussianMean] at hmean
      rw [hmean]
      simp [longCodeCanonicalGaussianCoeffWithConst, hnonzero]
    · simp
  · intro u hu
    cases u with
    | none =>
        simpa [_root_.gaussianPi, longCodeCanonicalGaussianCoeffWithConst] using
          (hermiteNormalizedMulti_integrable_gaussianPi
            (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d none)).const_mul
            (longCodeMean h)
    | some v =>
        simpa [_root_.gaussianPi, longCodeCanonicalGaussianCoeffWithConst] using
          (hermiteNormalizedMulti_integrable_gaussianPi
            (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v))).const_mul
            (longCodeCanonicalGaussianCoeff (q := q) (R := R) d h v)

/-- For `0 ≤ ρ ≤ 1`, the Gaussian noise stability of the canonical polynomial is
`(E h)² + ∑_{β ≠ 0, |β| ≤ d} ρ^{|β|} ((Re ĥ(β))² + (Im ĥ(β))²)`. -/
theorem gaussianNoiseStability_longCodeCanonicalGaussianPoly
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) :
    gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ρ
        (longCodeCanonicalGaussianPoly (q := q) (R := R) d h)
      =
    (longCodeMean h) ^ 2 +
      Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun β =>
        ρ ^ longCodeDegree (q := q) β *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h β)) := by
  have hstab :=
    gaussianNoiseStability_mooFiniteHermiteSum
      (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (ι := Option (longCodeCanonicalGaussianIndex (q := q) (R := R) d))
      ρ hρ Finset.univ
      (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d)
      (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h)
      (by
        intro u hu v hv huv
        exact longCodeCanonicalGaussianMultiIndex_injective
          (q := q) (R := R) d (by simp) (by simp) huv)
  have hstab' :
      gaussianNoiseStability
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          ρ
          (longCodeCanonicalGaussianPoly (q := q) (R := R) d h)
        =
      Finset.sum Finset.univ (fun i =>
        ρ ^ multiDegree (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d i) *
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h i) ^ 2) := by
    simpa [longCodeCanonicalGaussianPoly] using hstab
  let idx := longCodeCanonicalGaussianIndex (q := q) (R := R) d
  let f : Option idx → ℝ := fun i =>
    ρ ^ multiDegree (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d i) *
      (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h i) ^ 2
  have hsplit :
      Finset.sum (Finset.univ : Finset (Option idx)) f =
        f none + Finset.sum (Finset.univ : Finset idx) (fun v => f (some v)) := by
    rw [univ_option idx, Finset.sum_insertNone]
  rw [hstab', hsplit]
  have hnone :
      f none = (longCodeMean h) ^ 2 := by
    simp [f, longCodeCanonicalGaussianCoeffWithConst, longCodeCanonicalGaussianMultiIndex,
      multiDegree, longCodeDegree, longCodeSupport]
  rw [hnone]
  have hnonconst :
      Finset.sum (Finset.univ : Finset idx) (fun v => f (some v)) =
        Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun β =>
          (ρ ^ longCodeDegree (q := q) β) *
            ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2 +
              (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2)) := by
    classical
    let e : idx ≃ (↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) × Fin 2) :=
      { toFun := fun v => (v.1.1, v.2)
        invFun := fun ub => ⟨⟨ub.1, by simp⟩, ub.2⟩
        left_inv := by
          intro v
          cases v
          rfl
        right_inv := by
          intro ub
          cases ub
          rfl }
    calc
      ∑ v : idx, f (some v)
          = ∑ ub : (↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) × Fin 2),
              f (some (e.symm ub)) := by
                exact Fintype.sum_equiv e (fun v => f (some v))
                  (fun ub => f (some (e.symm ub))) (by intro v; simp [e])
      _ = ∑ ub : (↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) × Fin 2),
            let β : LongCodePoint q R := ub.1
            let b : Fin 2 := ub.2
            (ρ ^ longCodeDegree (q := q) β) *
              (if b = 0 then
                (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2
              else
                (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2) := by
          refine Fintype.sum_congr
            (fun ub => f (some (e.symm ub)))
            (fun ub =>
              let β : LongCodePoint q R := ub.1
              let b : Fin 2 := ub.2
              (ρ ^ longCodeDegree (q := q) β) *
                (if b = 0 then
                  (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2
                else
                  (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2))
            (fun ub => ?_)
          rcases ub with ⟨β, b⟩
          have he := e.apply_symm_apply (β, b)
          change (↑(e.symm (β, b)).1, (e.symm (β, b)).2) = (β, b) at he
          have hβ := congrArg Prod.fst he
          have hb := congrArg Prod.snd he
          have hβval := congrArg Subtype.val hβ
          simp only [f, longCodeCanonicalGaussianCoeffWithConst,
            longCodeCanonicalGaussianCoeff, longCodeCanonicalGaussianMultiIndex,
            multiDegree_mooSingleCoordMultiIndex]
          rw [hβval, hb]
          by_cases hb0 : b = 0 <;> simp [hb0]
      _ = ∑ β : ↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d),
            (ρ ^ longCodeDegree (q := q) (β : LongCodePoint q R)) *
              ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2 +
                (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2) := by
          rw [Fintype.sum_prod_type]
          refine Fintype.sum_congr
            (fun β : ↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) =>
              ∑ b : Fin 2,
                (ρ ^ longCodeDegree (q := q) (β : LongCodePoint q R)) *
                  (if b = 0 then
                    (Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2
                  else
                    (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2))
            (fun β : ↥(longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) =>
              (ρ ^ longCodeDegree (q := q) (β : LongCodePoint q R)) *
                ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2 +
                  (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2))
            (fun β => ?_)
          simp [Fin.sum_univ_two]
          ring
      _ = Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun β =>
            (ρ ^ longCodeDegree (q := q) β) *
              ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2 +
                (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2)) := by
          simpa using
            (Finset.sum_attach
              (s := longCodeLowDegreeNonzeroFinset (q := q) (R := R) d)
              (f := fun β : LongCodePoint q R =>
                (ρ ^ longCodeDegree (q := q) β) *
                  ((Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2 +
                    (Complex.im (longCodeFourierCoeffReal (q := q) (R := R) h β)) ^ 2)))
  have hsome :
      Finset.sum (Finset.univ : Finset idx) (fun v =>
        ρ ^
            multiDegree (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (longCodeCanonicalGaussianMultiIndex (q := q) (R := R) d (some v)) *
          (longCodeCanonicalGaussianCoeffWithConst (q := q) (R := R) d h (some v)) ^ 2) =
        Finset.sum (Finset.univ : Finset idx) (fun v => f (some v)) := by
    simp [f]
  rw [hsome, hnonconst]
  refine congrArg (fun t =>
    (longCodeMean h) ^ 2 + t) ?_
  refine Finset.sum_congr rfl ?_
  intro x hx
  simp [Complex.normSq, sq]

/-- For `0 ≤ ρ ≤ 1`, the low-degree weighted Fourier mass `∑_{|α| ≤ d} ρ^{|α|} |ĥ(α)|²` equals
the Gaussian noise stability of the canonical polynomial `longCodeCanonicalGaussianPoly d h`. -/
theorem longCodeLowDegreeWeightedFourierMass_eq_gaussianNoiseStability_canonical
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) :
    longCodeLowDegreeWeightedFourierMass (q := q) (R := R) ρ d h =
      gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ρ
        (longCodeCanonicalGaussianPoly (q := q) (R := R) d h) := by
  have hstab :=
    gaussianNoiseStability_longCodeCanonicalGaussianPoly
      (q := q) (R := R) ρ hρ d h
  unfold longCodeLowDegreeWeightedFourierMass
  have hsplit :
      Finset.sum (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)) (fun α =>
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
      =
      (longCodeMean h) ^ 2 +
        Finset.sum (longCodeLowDegreeNonzeroFinset (q := q) (R := R) d) (fun β =>
          ρ ^ longCodeDegree (q := q) β *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h β)) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
      (p := fun α : LongCodePoint q R => α ≠ 0)]
    have hfilter_ne :
        Finset.filter (fun α : LongCodePoint q R => α ≠ 0)
            (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
          =
        longCodeLowDegreeNonzeroFinset (q := q) (R := R) d := by
      ext α
      simp [longCodeLowDegreeNonzeroFinset, and_comm]
    have hfilter_eq :
        Finset.filter (fun α : LongCodePoint q R => ¬ α ≠ 0)
            (Finset.univ.filter fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d)
          =
        ({0} : Finset (LongCodePoint q R)) := by
      ext α
      constructor
      · intro hα
        simp at hα
        rcases hα with ⟨hdeg, hzero⟩
        simpa using hzero
      · intro hα
        simp at hα
        subst α
        simp [longCodeDegree, longCodeSupport]
    rw [hfilter_ne, hfilter_eq]
    simp [longCodeFourierCoeffReal_zero_eq_mean, Complex.normSq, longCodeDegree, longCodeSupport]
    ring
  rw [hsplit, hstab]

end

end
end UniqueGames
