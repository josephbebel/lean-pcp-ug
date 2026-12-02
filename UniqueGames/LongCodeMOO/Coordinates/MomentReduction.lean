import UniqueGames.LongCodeMOO.Coordinates.Telescoping

/-!
# Reduction of the invariance theorem to coordinate bounds

This file splits the proof of the uniform `q`-ary invariance principle of Mossel, O'Donnell and
Oleszkiewicz (MOO) into three propositions:

1. the discrete-to-Gaussian error is bounded by a sum of nonnegative coordinate terms `E i`;
2. each `E i` is bounded by the coordinate error `M (1/3) (8 √q)^d Inf_i^{3/2}`
   (third-order Taylor remainder and moment matching);
3. the rescaling identity `M · error(·, 1) = error(·, M)` for that coordinate error.

Together they give `MooUniformQaryCoordinateTelescopingBound` and hence
`MooUniformQaryThirdDerivInvariancePrimitive`.

## Implementation notes

As stated, `MooUniformQaryCoordinateTaylorBound` quantifies over *every* nonnegative `E`, not
over the `E` produced in step 1, so it cannot hold (take `Ψ = 0`, `M = 0` and `E i = 1`); the
implications in this file are therefore vacuous.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem, there is a Gaussian
witness `W` such that for every `Ψ` with `|Ψ'''| ≤ M` the error
`|E[Ψ(smoothed low-degree part of h)] - E[Ψ(W.s)]|` is at most `∑_i E i` for some nonnegative
`E : Fin R → ℝ`. -/
def MooUniformQaryCoordinateMomentBound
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
          ∃ E : Fin R → ℝ,
            |Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
                gaussianMean W.n (fun z => Ψ (W.s z))|
              ≤
            ∑ i : Fin R, E i ∧
            ∀ i : Fin R, 0 ≤ E i

/-- The proposition that, under the hypotheses of the invariance theorem, for every `Ψ` with
`|Ψ'''| ≤ M` and *every* nonnegative `E : Fin R → ℝ`, each `E i` is at most
`M (1/3) (8 √q)^d Inf_i^{≤d}(h)^{3/2}`. Because `E` is arbitrary, this proposition is false (for
`Ψ = 0`, `M = 0`, `E i = 1`). -/
def MooUniformQaryCoordinateTaylorBound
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
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
        ∀ E : Fin R → ℝ,
          (∀ i : Fin R, 0 ≤ E i) →
          (∀ i : Fin R,
            E i ≤
              M *
                mooUniformQaryPaperCoordinateError q d
                  ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) 1)

/-- The rescaling identity `M · error(Inf_i^{3/2}, 1) = error(Inf_i^{3/2}, M)` for the coordinate
error `mooUniformQaryPaperCoordinateError`. It always holds
(`mooUniformQaryCoordinateThirdMomentBound_trivial`). -/
def MooUniformQaryCoordinateThirdMomentBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ, ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R), ∀ i : Fin R, ∀ M : ℝ,
    M *
        mooUniformQaryPaperCoordinateError q d
          ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) 1
      =
    mooUniformQaryPaperCoordinateError q d
      ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M

theorem mooUniformQaryCoordinateThirdMomentBound_trivial
    {q : ℕ} [NeZero q] :
    MooUniformQaryCoordinateThirdMomentBound q := by
  intro d R _ h i M
  unfold mooUniformQaryPaperCoordinateError
  ring

theorem mooUniformQaryCoordinateTelescoping_of_momentBounds
    {q : ℕ} [NeZero q]
    (hmoment : MooUniformQaryCoordinateMomentBound q)
    (htaylor : MooUniformQaryCoordinateTaylorBound q)
    (hthird : MooUniformQaryCoordinateThirdMomentBound q) :
    MooUniformQaryCoordinateTelescopingBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hmoment γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW⟩
  refine ⟨W, ?_⟩
  intro Ψ M hC3
  rcases hW Ψ M hC3 with ⟨E, hEsum, hEnonneg⟩
  refine ⟨E, hEsum, ?_⟩
  intro i
  refine ⟨hEnonneg i, ?_⟩
  have hTaylor :=
    htaylor γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 E hEnonneg i
  exact le_trans hTaylor (by simp [hthird d h i M])

/-- The three coordinate propositions imply `MooUniformQaryThirdDerivInvariancePrimitive`. Since
`MooUniformQaryCoordinateTaylorBound` is false as stated, this implication is vacuous. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_momentBounds
    {q : ℕ} [NeZero q]
    (hmoment : MooUniformQaryCoordinateMomentBound q)
    (htaylor : MooUniformQaryCoordinateTaylorBound q)
    (hthird : MooUniformQaryCoordinateThirdMomentBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact mooUniformQaryThirdDerivInvariancePrimitive_of_telescoping
    (q := q)
    (mooUniformQaryCoordinateTelescoping_of_momentBounds
      (q := q) hmoment htaylor hthird)

end

end
end UniqueGames
