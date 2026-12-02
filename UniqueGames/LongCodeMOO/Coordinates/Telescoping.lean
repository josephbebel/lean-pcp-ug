import UniqueGames.LongCodeMOO.Invariance.Lindeberg

/-!
# Telescoping form of the Lindeberg step

The Lindeberg proof of the uniform `q`-ary invariance theorem produces, for each test function,
nonnegative coordinate increments whose sum bounds the discrete-to-Gaussian error. This file
states that form as `MooUniformQaryCoordinateTelescopingBound` and shows that it implies the
coordinate-summed bound `MooUniformQaryCoordinateLindebergBound` of
`UniqueGames.LongCodeMOO.Invariance.Lindeberg`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The telescoping bound: under the hypotheses of the invariance theorem there is a Gaussian
witness `W` such that for every `Ψ` with `|Ψ'''| ≤ M` the error
`|E[Ψ(smoothed low-degree part of h)] - E[Ψ(W.s)]|` is at most `∑_i Δ i` for some `Δ` with
`0 ≤ Δ i ≤ M (1/3) (8 √q)^d Inf_i^{≤d}(h)^{3/2}`. -/
def MooUniformQaryCoordinateTelescopingBound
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
          ∃ Δ : Fin R → ℝ,
            |Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
                gaussianMean W.n (fun z => Ψ (W.s z))|
              ≤
            ∑ i : Fin R, Δ i ∧
            ∀ i : Fin R,
              0 ≤ Δ i ∧
              Δ i ≤
                mooUniformQaryPaperCoordinateError q d
                  ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M

theorem mooUniformQaryCoordinateLindebergBound_of_telescoping
    {q : ℕ} [NeZero q]
    (htel : MooUniformQaryCoordinateTelescopingBound q) :
    MooUniformQaryCoordinateLindebergBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases htel γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW⟩
  refine ⟨W, ?_⟩
  intro Ψ M hC3
  rcases hW Ψ M hC3 with ⟨Δ, hΔsum, hΔbound⟩
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean W.n (fun z => Ψ (W.s z))|
      ≤
    ∑ i : Fin R, Δ i := hΔsum
    _ ≤
    ∑ i : Fin R,
      mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact (hΔbound i).2

/-- The telescoping bound implies `MooUniformQaryThirdDerivInvariancePrimitive`. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_telescoping
    {q : ℕ} [NeZero q]
    (htel : MooUniformQaryCoordinateTelescopingBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact mooUniformQaryThirdDerivInvariancePrimitive_of_coordinateLindeberg
    (q := q)
    (mooUniformQaryCoordinateLindebergBound_of_telescoping (q := q) htel)

end

end
end UniqueGames
