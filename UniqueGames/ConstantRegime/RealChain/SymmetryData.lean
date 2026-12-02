import ForMathlib.Analysis.Complex.ConjAbsCompat
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# UniqueGames.ConstantRegime.RealChain.SymmetryData

Low-level symmetry predicates for the corrected real-basis chain.

Several downstream noisy-join files need the support symmetry `β ↦ -β` and coefficient
conjugation class before the higher tensorized reduction stack. This file keeps those declarations
below that stack so they can be shared without creating an import cycle.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Real-valued long-code data induces coefficient families paired by `β ↦ -β` and complex
conjugation. This is the paper-faithful coefficient class for the corrected real-basis route. -/
def LongCodePointConjSymmetric
    {q R : ℕ} [NeZero q] (c : LongCodePoint q R → ℂ) : Prop :=
  ∀ β, c (-β) = Complex.conj (c β)

/-- Paper-faithful supports are stable under the pairing `β ↦ -β`. -/
def LongCodePointNegClosed
    {q R : ℕ} [NeZero q] (s : Finset (LongCodePoint q R)) : Prop :=
  ∀ β, β ∈ s ↔ -β ∈ s

theorem longCodePointNegClosed_lowDegreeFilter
    {q R : ℕ} [NeZero q] (d : ℕ) :
    LongCodePointNegClosed
      (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d)) := by
  intro β
  simp [longCodeDegree_neg]

end

end UniqueGames.ConstantRegime
