import PCP.BGHSV04.Claim85.AGHPBinary
import PCP.BGHSV04.Common.Binary.Claim85
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Characteristic-two direction sampler for the common two-index verifier

The weighted §8.3 construction of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of
Proximity*) needs a characteristic-two field, a small-bias sampler of line directions, a pivot
coordinate on which every direction is nonzero, and an element of the algebraic test random type.
This file provides these for `F = GaloisField 2 f`, using the shifted Alon–Goldreich–Håstad–Peralta
(AGHP) trace sampler of §8.1 (`exists_galoisTrace_smallBias_algebraicTestRandom`). The numerical
inequalities of §8.3 are hypotheses of the statements that use them.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- Classical decidable equality on `GaloisField 2 r`. -/
noncomputable instance galoisFieldBinaryDecidableEq (r : ℕ) :
    DecidableEq (GaloisField 2 r) := Classical.decEq _

/-- The shifted AGHP trace direction: the seed `(a, b) ∈ GF(2^r)²` is sent to the binary vector
`i ↦ Tr(b · aⁱ)`, read as an element of `GF(2^f)¹` by `binaryCoordinateEquiv`, plus `shift`. -/
noncomputable def galoisTraceDirection (f r : ℕ) (shift : Fin 1 → GaloisField 2 f) :
    GaloisField 2 r × GaloisField 2 r → (Fin 1 → GaloisField 2 f) := fun ab =>
  binaryCoordinateEquiv (F := GaloisField 2 f) 1
    (traceEvaluationDirection
      (n := 1 * Module.finrank (ZMod 2) (GaloisField 2 f)) ab.1 ab.2) + shift

/-- If `4 (f/λ + 1)² < |GF(2^f)|`, there are `r > 0`, a shift and a pivot such that the shifted
trace direction `galoisTraceDirection f r shift` is `λ`-biased, every direction is nonzero at its
pivot coordinate, and the algebraic test random type with `B` layers is nonempty. These are the
direction, pivot and sample data the weighted verifier is built from. The field-size condition is
the hypothesis of `exists_nonzero_galoisTraceEvaluation_basis_of_largeTarget` for a field of
dimension `f`.
-/
theorem exists_galoisTrace_smallBias_algebraicTestRandom
    {f B : ℕ} (hf : 0 < f) (hB : 0 < B) {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : 4 * (((f : ℝ) / lambda) + 1) ^ 2 <
      (Fintype.card (GaloisField 2 f) : ℝ)) :
    ∃ r : ℕ, 0 < r ∧
      ∃ shift : Fin 1 → GaloisField 2 f,
      ∃ pivot : GaloisField 2 r × GaloisField 2 r → Fin 1,
        finiteFieldSmallBias (galoisTraceDirection f r shift) lambda ∧
          (∀ line : canonicalLineCarrier (F := GaloisField 2 f) pivot,
            galoisTraceDirection f r shift line.1 (pivot line.1) ≠ 0) ∧
          Nonempty (AlgebraicTestRandom (GaloisField 2 f)
            (GaloisField 2 r × GaloisField 2 r) B 0 (2 ^ B) pivot) := by
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 f) = f := by
    exact GaloisField.finrank 2 hf.ne'
  have hN : 0 < 1 * Module.finrank (ZMod 2) (GaloisField 2 f) := by
    rw [hfinrank]
    omega
  have hlarge' :
      4 * ((((1 * Module.finrank (ZMod 2) (GaloisField 2 f) : ℕ) : ℝ) /
        lambda) + 1) ^ 2 <
        (Fintype.card (Fin 1 → GaloisField 2 f) : ℕ) := by
    simpa [hfinrank, Fintype.card_fun] using hlarge
  obtain ⟨r, hr, shift, hdirY, hsmall, _hseed⟩ :=
    exists_nonzero_galoisTraceEvaluation_basis_of_largeTarget
      (F := GaloisField 2 f) (m := 1) hN hlambda hlarge'
  let direction : GaloisField 2 r × GaloisField 2 r →
      (Fin 1 → GaloisField 2 f) := fun ab =>
    galoisTraceDirection f r shift ab
  have hdirY' : ∀ ab : GaloisField 2 r × GaloisField 2 r, direction ab ≠ 0 := by
    intro ab
    simpa [direction, galoisTraceDirection] using hdirY ab
  let pivot : GaloisField 2 r × GaloisField 2 r → Fin 1 :=
    nonzeroDirectionPivot (F := GaloisField 2 f) direction hdirY'
  have hpivot : ∀ line : canonicalLineCarrier (F := GaloisField 2 f) pivot,
      direction line.1 (pivot line.1) ≠ 0 := by
    intro line
    exact nonzeroDirectionPivot_spec (F := GaloisField 2 f) direction hdirY' line.1
  have hsample : Nonempty (AlgebraicTestRandom (GaloisField 2 f)
      (GaloisField 2 r × GaloisField 2 r) B 0 (2 ^ B) pivot) := by
    exact algebraicTestRandom_zero_nonempty pivot (by omega)
  refine ⟨r, hr, shift, pivot, ?_, ?_, hsample⟩
  · change finiteFieldSmallBias
      (fun ab : GaloisField 2 r × GaloisField 2 r =>
        binaryCoordinateEquiv (F := GaloisField 2 f) 1
          (traceEvaluationDirection
            (n := 1 * Module.finrank (ZMod 2) (GaloisField 2 f)) ab.1 ab.2) + shift)
      lambda
    exact hsmall
  · exact hpivot

end
end
end PCP.BGHSV04
