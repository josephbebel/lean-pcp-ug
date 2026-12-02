import UniqueGames.LongCodeMOO.Invariance.Reduction

/-!
# Coordinate-sum Lindeberg bound

The Lindeberg replacement argument for the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance
principle bounds the test-function error of a single Gaussian witness by a sum of per-coordinate
contributions `(M / 3) (8 √q)^d Inf_i^{3/2}`, one for each coordinate `i` swapped. This file
states that coordinate-sum bound (`MooUniformQaryCoordinateLindebergBound`) and derives from it
the primitive invariance theorem `MooUniformQaryThirdDerivInvariancePrimitive`.
-/

namespace UniqueGames
section

noncomputable section

/-- The contribution `M (1/3) (8 √q)^d x` of one coordinate to the Lindeberg error, where `x`
stands for `Inf_i^{3/2}` and `M` bounds the third derivative of the test function. -/
def mooUniformQaryPaperCoordinateError
    (q : ℕ) [NeZero q] (d : ℕ) (x M : ℝ) : ℝ :=
  M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d * x

/-- The proposition that, under the hypotheses of the invariance theorem, some Gaussian witness
`W` satisfies, for every `C^3` test function `Ψ` with `|Ψ'''| ≤ M`,
`|E[Ψ(smoothed low-degree part of h)] - E[Ψ(W.s)]| ≤ ∑_i (M/3) (8 √q)^d Inf_i^{≤d}(h)^{3/2}`. -/
def MooUniformQaryCoordinateLindebergBound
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
          ∑ i : Fin R,
            mooUniformQaryPaperCoordinateError q d
              ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M

/-- The coordinate-sum bound implies the single-witness bound
`MooUniformQarySingleWitnessLindebergBound` by factoring out the common constant. -/
theorem mooUniformQarySingleWitnessLindebergBound_of_coordinateLindeberg
    {q : ℕ} [NeZero q]
    (hcoord : MooUniformQaryCoordinateLindebergBound q) :
    MooUniformQarySingleWitnessLindebergBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hcoord γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW⟩
  refine ⟨W, ?_⟩
  intro Ψ M hC3
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean W.n (fun z => Ψ (W.s z))|
      ≤
    ∑ i : Fin R,
      mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := hW Ψ M hC3
    _ =
    M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d *
      ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
          simp [mooUniformQaryPaperCoordinateError, Finset.mul_sum, mul_assoc, mul_left_comm,
            mul_comm]

/-- The coordinate-sum Lindeberg bound implies the primitive uniform-`q` invariance theorem. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_coordinateLindeberg
    {q : ℕ} [NeZero q]
    (hcoord : MooUniformQaryCoordinateLindebergBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact mooUniformQaryThirdDerivInvariancePrimitive_of_singleWitnessLindeberg
    (q := q)
    (mooUniformQarySingleWitnessLindebergBound_of_coordinateLindeberg (q := q) hcoord)

end

end
end UniqueGames
