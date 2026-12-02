import PCP.ABSSW.Endgame.ParameterSelection
import PCP.ABSSW.Endgame.FiniteSoundness

/-!
# Soundness of the corrected Algorithm 8 for non-colourable graphs

The contrapositive form of the soundness argument of Section 7 of
Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (*A simple algebraic proof of the PCP theorem*,
ECCC TR26-134): if the graph on `H^m` given by an edge indicator polynomial has no
three-colouring, then the corrected Algorithm 8 rejects every proof with positive probability.
It combines the parameter choice
`exists_pos_algorithm8CorrectedFiniteExactMargins_of_fieldGridBound` with the soundness theorem
`algorithm8Corrected_soundness_of_finiteExactMargins`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The graph on `H^m` whose edges are the pairs `(a, b)` with `edgeIndicator(a, b) ≠ 0` has a
three-colouring by cube roots of unity: there is a polynomial `χ` with values in
`{1, ω, ω²}` on `H^m` and `χ(a) ≠ χ(b)` on every edge. -/
def Algorithm8CorrectedGridThreeColorable {m : ℕ} (H : Finset F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F) (omega : F) : Prop :=
  ∃ chi : MvPolynomial (Fin m) F,
    (∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2) ∧
    ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
      MvPolynomial.eval (Fin.addCases a b) edgeIndicator ≠ 0 →
        MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi

/-- Soundness of the corrected Algorithm 8. Under the field-size and grid-size conditions of
Section 7 (`hfield`, `htabfield`, `hcard`), if the graph given by the edge indicator of the oracle
`D` has no three-colouring, then the verifier's rejection probability `D.finiteGlobalRate` is
positive: there is `gamma > 0` below it.

As stated, `gamma` may depend on the oracle `D`. The `gamma` constructed in the proof depends only
on `c`, `d`, `edgeDegree` and `H`. -/
theorem exists_pos_algorithm8Corrected_globalRate_lt_of_not_threeColorable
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
    (hcard :
      12 * (4 * c * d) +
          4 * max (max (4 * c * d) (12 * c * d))
            (max (4 * c * d) (edgeDegree + 12 * c * d)) * H.card + 2 ≤
        Fintype.card F)
    (hnotColorable : ¬ Algorithm8CorrectedGridThreeColorable H D.edgeIndicator omega) :
    ∃ gamma : ℝ, 0 < gamma ∧
      gamma < D.finiteGlobalRate H basis zeta := by
  obtain ⟨gamma, hgamma, hmargins⟩ :=
    exists_pos_algorithm8CorrectedFiniteExactMargins_of_fieldGridBound
      (F := F) c d edgeDegree H hcard
  refine ⟨gamma, hgamma, ?_⟩
  apply lt_of_not_ge
  intro hrate
  apply hnotColorable
  obtain ⟨chi, _hdegree, hcolor, hproper⟩ :=
    algorithm8Corrected_soundness_of_finiteExactMargins hcEven hzeta homega hone
      hroom hfield H hH basis D hedge hc hcm hd htabfield
      (D.finiteGlobalRate H basis zeta) rfl
      (hmargins (D.finiteGlobalRate H basis zeta)
        (D.finiteGlobalRate_nonneg H basis zeta) hrate)
  exact ⟨chi, hcolor, hproper⟩

end

end
end PCP.ABSSW
