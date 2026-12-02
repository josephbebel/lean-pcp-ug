import UniqueGames.LongCodeMOO.Coordinates.MomentReduction

/-!
# Per-coordinate errors through block moments

In the Lindeberg proof of the `q`-ary invariance principle, the error of replacing one
coordinate is controlled in two steps:

* a third-order Taylor and moment-matching step bounds the error `E_i` of coordinate `i` by
  `(M / 3) B_i`, where `B_i` is a third moment of the block along `i`;
* a hypercontractive estimate bounds `B_i` by `(8 √q)^d Inf_i^{≤ d}(h)^{3/2}`.

The proposition `MooUniformQaryCoordinateBlockReduction` states both steps for a single Gaussian
witness; `mooUniformQaryCoordinateMomentBound_of_blockReduction` derives from it the
per-coordinate error statement `MooUniformQaryCoordinateMomentBound` of
`UniqueGames.LongCodeMOO.Coordinates.MomentReduction`.
-/

namespace UniqueGames
section

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem (`0 < γ < 1`,
`0 < τ < 1/2`, `h` with values in `[0, 1]`, mean `1/q` and degree-`≤ d` influences at most `τ`),
there is a Gaussian witness `W` such that for every `Ψ` with `|Ψ'''| ≤ M` there are `E, B` with
`|E[Ψ(h_{γ,d})] - E[Ψ(W.s)]| ≤ ∑_i E_i`, `0 ≤ E_i ≤ (M / 3) B_i` and
`B_i ≤ (8 √q)^d Inf_i^{≤ d}(h)^{3/2}`. Here `h_{γ,d}` is `longCodeSmoothedLowDegreePart γ d h`. -/
def MooUniformQaryCoordinateBlockReduction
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
          ∃ E B : Fin R → ℝ,
            |Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
                gaussianMean W.n (fun z => Ψ (W.s z))|
              ≤
            ∑ i : Fin R, E i ∧
            (∀ i : Fin R, 0 ≤ E i) ∧
            (∀ i : Fin R, E i ≤ M * ((1 : ℝ) / 3) * B i) ∧
            (∀ i : Fin R,
              B i ≤ (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

/-- The block-moment statement implies the per-coordinate error statement
`MooUniformQaryCoordinateMomentBound` (only the first two bounds are used). -/
theorem mooUniformQaryCoordinateMomentBound_of_blockReduction
    {q : ℕ} [NeZero q]
    (hred : MooUniformQaryCoordinateBlockReduction q) :
    MooUniformQaryCoordinateMomentBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hred γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW⟩
  refine ⟨W, ?_⟩
  intro Ψ M hC3
  rcases hW Ψ M hC3 with ⟨E, B, hEsum, hEnonneg, hTaylor, hBlock⟩
  refine ⟨E, hEsum, ?_⟩
  intro i
  exact hEnonneg i

end

end
end UniqueGames
