import PCP.ABSSW.Endgame.WitnessSoundness

/-!
# Soundness of corrected Algorithm 8 at finite parameters

This file proves the soundness theorem of corrected Algorithm 8 (Section 7 of
Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic proof of the PCP theorem*)
for fixed finite parameters: if the global rejection probability `G` satisfies the numerical
conditions `algorithm8CorrectedFiniteExactMargins`, then some polynomial of total degree at most
`4cd` takes values in `{1, ω, ω²}` on `H^m` and properly colours the graph given by the edge
indicator. The proof
recovers the polynomials and Claim 7.3, selects good self-correction shifts, and applies the two
ZERO soundness arguments.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Soundness of corrected Algorithm 8 at finite parameters. Let `ω ≠ 1` with `ω³ = 1`, and assume
the field-size and degree conditions on `c`, `d`, `m1` and `|F|`. If the global rejection
probability `G` of the oracle data `D` satisfies
`algorithm8CorrectedFiniteExactMargins c d edgeDegree H G` (the conditions used by Claim 7.3 and
the two ZERO applications), then there is a polynomial `χ` of total degree at most `4cd` taking
only the values `1`, `ω`, `ω²` on `H^m` and taking different values at `a`, `b ∈ H^m` whenever the
edge indicator is nonzero at `(a, b)`. -/
theorem algorithm8Corrected_soundness_of_finiteExactMargins
    {m m1 c d edgeDegree t : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (hedge : D.edgeIndicator.totalDegree ≤ edgeDegree)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (G : ℝ) (hG : G = D.finiteGlobalRate H basis zeta)
    (hmargins : algorithm8CorrectedFiniteExactMargins (F := F)
      c d edgeDegree H G) :
    ∃ chi : MvPolynomial (Fin m) F, chi.totalDegree ≤ 4 * c * d ∧
      (∀ a : Fin m → F, (∀ i, a i ∈ H) →
        MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
          MvPolynomial.eval a chi = omega ^ 2) ∧
      ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
        MvPolynomial.eval (Fin.addCases a b) D.edgeIndicator ≠ 0 →
          MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi := by
  have hmargins' := hmargins
  rw [algorithm8CorrectedFiniteExactMargins] at hmargins'
  rcases hmargins' with ⟨hsmall, hclaimMargin, _horigin,
    _hvalidGraph, _hproperGraph⟩
  have hrecovered := algorithm8Corrected_recover_claim_of_globalRate
    (d := d) (edgeDegree := edgeDegree) hcEven hzeta hroom hfield H basis D
    hedge hc hcm hd htabfield G hG hsmall hclaimMargin
  have hwitnesses := algorithm8Corrected_select_fixedShifts_of_recoveredClaim
    hroom H basis D G hG hmargins hrecovered
  exact algorithm8Corrected_fixedShiftWitnesses_imply_color_and_proper
    hcEven hzeta homega hone hroom hfield H hH basis D hc hcm hd
    (algorithm8CorrectedFiniteEndgameBudget (F := F) c G) hwitnesses

end

end
end PCP.ABSSW
