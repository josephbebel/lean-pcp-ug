import UniqueGames.LongCodeMOO.Coordinates.Block.Basic
import UniqueGames.LongCodeMOO.Invariance.PrimitiveBasic
import UniqueGames.LongCodeMOO.Analytic.TaylorRemainder

/-!
# From a single-witness Lindeberg bound to primitive invariance

The algebraic step after the analytic single-swap bound of the Mossel–O'Donnell–Oleszkiewicz
(MOO) invariance proof:

* if all degree-`d` influences are at most `τ` and `h` is `[0, 1]`-valued, then
  `∑_i Inf_i^{3/2} ≤ d τ^{1/2}`
  (`sum_longCodeLowDegreeInfluence_rpow_threeHalves_le_d_mul_tauHalf`);
* hence a witness with the single-witness Lindeberg bound satisfies the primitive invariance
  comparison (`mooUniformQaryThirdDerivInvariancePrimitive_of_singleWitnessLindeberg`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

lemma longCodeVariance_le_one_of_unitInterval_reduction
    {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    longCodeVariance h ≤ 1 := by
  have hsquare_le :
      Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)
        ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
    exact Slice.avg_le_avg_of_mono (fun x _ => by
      have hx0 := hh0 x
      have hx1 := hh1 x
      nlinarith)
  have hmean_sq_nonneg : 0 ≤ (longCodeMean h) ^ 2 := sq_nonneg _
  calc
    longCodeVariance h
      = Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) - (longCodeMean h) ^ 2 := by
          rfl
    _ ≤ Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) := by
          nlinarith
    _ ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := hsquare_le
    _ = 1 := by simp [Probability.avg]

lemma longCodeInfluence_rpow_threeHalves_le
    {x τ : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ τ) :
    x ^ (3 / 2 : ℝ) ≤ τ ^ (1 / 2 : ℝ) * x := by
  have hhalf :
      x ^ (1 / 2 : ℝ) ≤ τ ^ (1 / 2 : ℝ) := by
    exact Real.rpow_le_rpow hx0 hxt (by positivity)
  by_cases hx : x = 0
  · subst hx
    simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (by simpa [eq_comm] using hx)
    calc
      x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x := by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hxpos, Real.rpow_one]
      _ ≤ τ ^ (1 / 2 : ℝ) * x := by
        exact mul_le_mul_of_nonneg_right hhalf hx0

/-- If every degree-`d` influence is at most `τ`, then `∑_i Inf_i^{3/2} ≤ τ^{1/2} ∑_i Inf_i`. -/
theorem sum_longCodeLowDegreeInfluence_rpow_threeHalves_le
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) (τ : ℝ)
    (hinf : ∀ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) :
    ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
      ≤
    τ ^ (1 / 2 : ℝ) * ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  calc
    ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
      ≤
    ∑ i : Fin R,
      τ ^ (1 / 2 : ℝ) * longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
          refine Finset.sum_le_sum ?_
          intro i hi
          refine longCodeInfluence_rpow_threeHalves_le ?_ (hinf i)
          exact Finset.sum_nonneg (fun α hα => Complex.normSq_nonneg _)
    _ = τ ^ (1 / 2 : ℝ) * ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
          rw [← Finset.mul_sum]

/-- For a `[0, 1]`-valued `h` whose degree-`d` influences are all at most `τ ≥ 0`,
`∑_i Inf_i^{3/2} ≤ τ^{1/2} d`, using `∑_i Inf_i^{≤d} ≤ d · Var h ≤ d`. -/
theorem sum_longCodeLowDegreeInfluence_rpow_threeHalves_le_d_mul_tauHalf
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) (τ : ℝ)
    (hτ0 : 0 ≤ τ)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1)
    (hinf : ∀ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) :
    ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
      ≤
    τ ^ (1 / 2 : ℝ) * d := by
  have hτhalf_nonneg : 0 ≤ τ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hτ0 _
  calc
    ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
      ≤
    τ ^ (1 / 2 : ℝ) * ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
          exact sum_longCodeLowDegreeInfluence_rpow_threeHalves_le (q := q) (R := R) d h τ hinf
    _ ≤ τ ^ (1 / 2 : ℝ) * ((d : ℝ) * longCodeVariance h) := by
          gcongr
          exact sum_longCodeLowDegreeInfluence_le (q := q) (R := R) d h
    _ ≤ τ ^ (1 / 2 : ℝ) * d := by
          have hvar : longCodeVariance h ≤ 1 := by
            exact longCodeVariance_le_one_of_unitInterval_reduction (q := q) (R := R) h hh0 hh1
          have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
          calc
            τ ^ (1 / 2 : ℝ) * ((d : ℝ) * longCodeVariance h)
              ≤ τ ^ (1 / 2 : ℝ) * ((d : ℝ) * 1) := by
                  gcongr
            _ = τ ^ (1 / 2 : ℝ) * d := by ring

/-- The proposition that, under the hypotheses of the invariance theorem, some Gaussian witness
`W` satisfies, for every test function `Ψ` with `|Ψ'''| ≤ M`,
`|E[Ψ(smoothed low-degree part of h)] - E[Ψ(W.s)]| ≤ M (1/3) (8 √q)^d ∑_i Inf_i^{≤d}(h)^{3/2}`. -/
def MooUniformQarySingleWitnessLindebergBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∃ W : MooGaussianWitness,
        ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
          MooUniformThirdDerivBound Ψ M →
          |Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
              gaussianMean W.n (fun z => Ψ (W.s z))|
            ≤
          M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d *
            (∑ i : Fin R,
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ))

/-- The single-witness Lindeberg bound implies the primitive uniform-`q` invariance theorem. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_singleWitnessLindeberg
    {q : ℕ} [NeZero q]
    (hswap : MooUniformQarySingleWitnessLindebergBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hswap γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW⟩
  refine ⟨W, ?_⟩
  intro Ψ M hC3
  have hsum :
      ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
        ≤ τ ^ (1 / 2 : ℝ) * d := by
    exact sum_longCodeLowDegreeInfluence_rpow_threeHalves_le_d_mul_tauHalf
      (q := q) (R := R) d h τ (le_of_lt hτ0) hh0 hh1 hinf
  have hMnonneg : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean W.n (fun z => Ψ (W.s z))|
      ≤
    M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d *
      (∑ i : Fin R,
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) := hW Ψ M hC3
    _ ≤ M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d * (τ ^ (1 / 2 : ℝ) * d) := by
          gcongr
    _ = mooUniformQaryPaperTestError q d τ M := by
          unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError
          ring

end

end
end UniqueGames
