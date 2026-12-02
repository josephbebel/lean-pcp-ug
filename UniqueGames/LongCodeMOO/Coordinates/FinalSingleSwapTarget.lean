import UniqueGames.LongCodeMOO.Coordinates.Block.Moment
import UniqueGames.LongCodeMOO.Coordinates.SwapInterface

/-!
# Single-swap block bound for the uniform `q`-ary invariance theorem

This file states the analytic content of the uniform `q`-ary invariance principle of Mossel,
O'Donnell and Oleszkiewicz (MOO) as one proposition, `MooUniformQarySingleSwapBlockBound`: a
scalar chain from the discrete expectation to a Gaussian expectation whose per-step errors are
controlled by block moments, with each block moment bounded by `(8 √q)^d` times the `3/2`-power
of the degree-`d` influence of that coordinate. It then shows that this proposition implies
`MooUniformQaryThirdDerivInvariancePrimitive`.
-/

namespace UniqueGames
section

noncomputable section

/-- The single-swap block bound for `q`-ary long-code functions. For all `0 < γ < 1`, degrees `d`
and `0 < τ < 1/2`, and every `[0,1]`-valued `h` with mean `1/q` whose degree-`d` influences are at
most `τ`, there is a Gaussian witness `W` such that for every `Ψ` with `|Ψ'''| ≤ M` there are
sequences `G, B` with `G 0 = E[Ψ(smoothed low-degree part of h)]`, `G R = E[Ψ(W.s)]`,
`|G (k+1) - G k| ≤ (M / 3) B k` and `B k ≤ (8 √q)^d · Inf_k^{≤d}(h)^{3/2}` for `k < R`. -/
def MooUniformQarySingleSwapBlockBound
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
          ∃ G B : ℕ → ℝ,
            G 0 =
              Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ∧
            G R = gaussianMean W.n (fun z => Ψ (W.s z)) ∧
            (∀ k : ℕ, k < R →
              |G (k + 1) - G k| ≤ M * ((1 : ℝ) / 3) * B k) ∧
            (∀ k : ℕ, k < R →
              B k ≤ (8 * Real.sqrt q) ^ d *
                ((if hk : k < R then
                    longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩
                  else 0) ^ (3 / 2 : ℝ)))

/-- The single-swap block bound implies `MooUniformQaryThirdDerivInvariancePrimitive`. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwapBlockBound
    {q : ℕ} [NeZero q]
    (hfinal : MooUniformQarySingleSwapBlockBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  have hswap : MooUniformQarySingleSwapBound q := by
    intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
    rcases hfinal γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with ⟨W, hW⟩
    refine ⟨W, ?_⟩
    intro Ψ M hC3
    have hM0 : 0 ≤ M := by
      rcases hC3 with ⟨_, hderiv⟩
      exact le_trans (abs_nonneg (iteratedDeriv 3 Ψ 0)) (hderiv 0)
    rcases hW Ψ M hC3 with ⟨G, B, hG0, hGR, hstep, hblock⟩
    refine ⟨G, hG0, hGR, ?_⟩
    intro k hk
    have hblock' :
        B k ≤ (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) := by
      simpa [hk] using hblock k hk
    have hfac : 0 ≤ M * ((1 : ℝ) / 3) := by
      nlinarith
    calc
      |G (k + 1) - G k| ≤ M * ((1 : ℝ) / 3) * B k := hstep k hk
      _ ≤ M * ((1 : ℝ) / 3) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h
                  ⟨k, hk⟩ ^ (3 / 2 : ℝ))) := by
                  exact mul_le_mul_of_nonneg_left hblock' hfac
      _ = mooUniformQaryPaperCoordinateError q d
              ((longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))) M := by
                unfold mooUniformQaryPaperCoordinateError
                ring
  exact mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwap (q := q) hswap

end

end
end UniqueGames
