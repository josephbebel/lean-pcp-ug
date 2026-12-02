import UniqueGames.LongCodeMOO.Invariance.Lindeberg
import UniqueGames.LongCodeMOO.Coordinates.ReplacementChain

/-!
# Single-swap form of the Lindeberg step

This file states the Lindeberg step of the uniform `q`-ary invariance proof as a proposition: a
scalar chain `G 0, ..., G R` from the discrete expectation to a Gaussian expectation whose adjacent
differences are bounded by the coordinate error `M (1/3) (8 √q)^d Inf_k^{3/2}`. It shows that this
proposition implies `MooUniformQaryCoordinateLindebergBound` and hence
`MooUniformQaryThirdDerivInvariancePrimitive`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The single-swap bound: under the hypotheses of the invariance theorem (`0 < γ < 1`,
`0 < τ < 1/2`, `h` with values in `[0, 1]` and mean `1/q`, degree-`d` influences at most `τ`) there
is a Gaussian witness `W` such that for every `Ψ` with `|Ψ'''| ≤ M` some sequence `G` satisfies
`G 0 = E[Ψ(smoothed low-degree part of h)]`, `G R = E[Ψ(W.s)]`, and
`|G (k+1) - G k| ≤ M (1/3) (8 √q)^d Inf_k^{≤d}(h)^{3/2}` for `k < R`. -/
def MooUniformQarySingleSwapBound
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
          ∃ G : ℕ → ℝ,
            G 0 =
              Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ∧
            G R = gaussianMean W.n (fun z => Ψ (W.s z)) ∧
            ∀ k : ℕ, ∀ hk : k < R,
              |G (k + 1) - G k|
                ≤
              mooUniformQaryPaperCoordinateError q d
                ((longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩)
                  ^ (3 / 2 : ℝ)) M

theorem mooUniformQaryCoordinateLindebergBound_of_singleSwap
    {q : ℕ} [NeZero q]
    (hswap : MooUniformQarySingleSwapBound q) :
    MooUniformQaryCoordinateLindebergBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hswap γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW⟩
  refine ⟨W, ?_⟩
  intro Ψ M hC3
  rcases hW Ψ M hC3 with ⟨G, hG0, hGR, hstep⟩
  have hstep' :
      ∀ i : Fin R,
        |G (i.1 + 1) - G i.1|
          ≤ mooUniformQaryPaperCoordinateError q d
            ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
    intro i
    simpa using hstep i.1 i.2
  have hsum_eq :
      Finset.sum (Finset.range R) (fun k => |G (k + 1) - G k|) =
        ∑ i : Fin R, |G (i.1 + 1) - G i.1| := by
    simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ => |G (k + 1) - G k|) R).symm
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean W.n (fun z => Ψ (W.s z))|
      = |G R - G 0| := by rw [hG0, hGR, abs_sub_comm]
    _ ≤ Finset.sum (Finset.range R) (fun k => |G (k + 1) - G k|) := abs_sub_le_sum_range_succ G R
    _ = ∑ i : Fin R, |G (i.1 + 1) - G i.1| := hsum_eq
    _ ≤ ∑ i : Fin R,
      mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hstep' i
    _ = ∑ i : Fin R,
      mooUniformQaryPaperCoordinateError q d
        ((longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) M := by
          rfl

/-- The single-swap bound implies `MooUniformQaryThirdDerivInvariancePrimitive`. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwap
    {q : ℕ} [NeZero q]
    (hswap : MooUniformQarySingleSwapBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact mooUniformQaryThirdDerivInvariancePrimitive_of_coordinateLindeberg
    (q := q)
    (mooUniformQaryCoordinateLindebergBound_of_singleSwap (q := q) hswap)

end

end
end UniqueGames
