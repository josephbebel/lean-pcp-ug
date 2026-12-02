import Grassmann.Pseudorandom.Eq30.SignedBatchBound.Equation29AffineReindex
import Grassmann.Pseudorandom.Lemma72.TermOneIdentification
import Grassmann.Pseudorandom.Lemma73.TermTwoIdentification
import Grassmann.Pseudorandom.Lemma72.FinalTermOneIdentification
import Grassmann.Pseudorandom.Eq30.TermOne

/-!
# Term 2 of equation (30)

Part of the proof of Theorem 2.15 in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The Cauchy–Schwarz steps
leading to (30) produce a Term-2 mass `finalFourthSecondBatchMass`; this file shows it is bounded
by `FourWiseCorrelation.Equation30.termTwo`. The bound of the correlation (25) by
`√Term₁ · √Term₂` is in `Grassmann.Pseudorandom.Eq30.TradedCorrelationBound`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- **Term 2 of equation (30).** The Term-2 mass `finalFourthSecondBatchMass` along `paperRows`
is at most `FourWiseCorrelation.Equation30.termTwo`.

Both sides are stated in the coordinates after the Step-3 basis change of Section 5.5, where the
`Γ̄` Cauchy–Schwarz of `Grassmann.Pseudorandom.Eq30.Final.GammaCauchy` is performed, so they
agree by definition. These are the coordinates in which the bound of Lemma 7.3 is stated (its
block counts are those of `data.HN.carriers`; see `Grassmann.Pseudorandom.Eq30.TermTwo`).

Before Step 3 the `Γ̄` average cannot be inserted on both sides and cancelled: that would need
the squared `M₂` and `M₄` factors to be pointwise independent of `Γ̄`, which fails for `M₄`. -/
theorem MainTheorem.Eq30.finalFourthSecondBatchMass_le_termTwo
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.finalFourthSecondBatchMass data hnormal B F
        (data.paperRows hnormal) ≤
      FourWiseCorrelation.Equation30.termTwo data hnormal B F :=
  le_rfl

end Grassmann.Pseudorandom
