import Invariance.Mossel.Ensemble.CompleteReindex
import Invariance.Mossel.LongCode.RealFourierBasis

/-!
# The real long-code Fourier ensemble on a one-entry block

The left marginal of `projectionBlockJointMass q 1 ρ` lives on `LongCodePoint q 1`, that is
`Fin 1 → ZMod q`, not on `ZMod q`. This file transports the complete real long-code Fourier
ensemble across `(Fin 1 → ZMod q) ≃ ZMod q` with
`CompleteFiniteOrthonormalEnsemble.reindexEquiv`. The result is the left ensemble with which
the module `UniqueGames.RichGames.MISTSource` applies Mossel's Majority Is Stablest theorem.
-/

namespace Invariance.Mossel

open UniqueGames
open scoped BigOperators
open Probability

noncomputable section

/-- `ZMod q ≃ LongCodePoint q 1`: a one-entry long-code point is a letter. -/
def longCodeBlockOneEquiv (q : ℕ) [NeZero q] :
    LongCodeValue q ≃ LongCodePoint q 1 :=
  (FiniteProbabilityMass.piFinOneEquiv (fun _ : Fin 1 => ZMod q)).symm

@[simp]
theorem longCodeBlockOneEquiv_apply (q : ℕ) [NeZero q]
    (a : LongCodeValue q) (i : Fin 1) :
    longCodeBlockOneEquiv q a i = a := rfl

@[simp]
theorem longCodeBlockOneEquiv_symm_apply (q : ℕ) [NeZero q]
    (x : LongCodePoint q 1) :
    (longCodeBlockOneEquiv q).symm x = x 0 := rfl

/-- The uniform mass on a one-entry long-code block. -/
def longCodeBlockOneUniformMass (q : ℕ) [NeZero q] :
    FiniteProbabilityMass (LongCodePoint q 1) :=
  FiniteProbabilityMass.reindexEquiv (longCodeBlockOneEquiv q)
    (FiniteProbabilityMass.longCodeValueUniformMass q)

/--
The complete real long-code Fourier ensemble, transported to the one-entry block
`LongCodePoint q 1` with its uniform mass.
-/
def longCodeBlockOneRealCompleteFourierEnsemble (q : ℕ) [NeZero q] :
    CompleteFiniteOrthonormalEnsemble
      (longCodeBlockOneUniformMass q) (longCodeRealFourierBasisDim q) :=
  (longCodeRealCompleteFourierEnsemble q).reindexEquiv (longCodeBlockOneEquiv q)

@[simp]
theorem longCodeBlockOneRealCompleteFourierEnsemble_basis (q : ℕ) [NeZero q]
    (a : Fin (longCodeRealFourierBasisDim q + 1)) (x : LongCodePoint q 1) :
    (longCodeBlockOneRealCompleteFourierEnsemble q).ensemble.basis a x
      = longCodeRealFourierBasis (q := q) a (x 0) := rfl

/-- Every point of the one-entry block has mass `(card (ZMod q))⁻¹` under
`longCodeBlockOneUniformMass q`. -/
@[simp]
theorem longCodeBlockOneUniformMass_weight (q : ℕ) [NeZero q]
    (x : LongCodePoint q 1) :
    (longCodeBlockOneUniformMass q).weight x
      = (Fintype.card (LongCodeValue q) : ℝ)⁻¹ := rfl

end

end Invariance.Mossel
