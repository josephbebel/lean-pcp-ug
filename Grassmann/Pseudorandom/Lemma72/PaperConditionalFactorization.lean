import Grassmann.Pseudorandom.Theorem215.PaperBounds
import Grassmann.Pseudorandom.Lemma72.RoleSupport.M3ResidualMass

/-!
# Lemma 7.2 for the paper's conditional product

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). After the simultaneous P/Q shear, the paper writes the
first term of equation (30) as a conditional product: an average over the prefix of a sum over
the common `(W,Y,D)` frequency of the M1 factor times the M3 mass. This file defines that
expression (`paperTermOne`) and proves the Lemma 7.2 bound for it (`paperTermOne_le_pairBound`):
Appendix A.5 bounds the average by a single M1 fiber times the M3 mass, the M1 factor is bounded
by Lemma 3.20, and fixed-static Parseval identifies the M3 mass with the mean square of the
zoom-level table.

## Implementation notes

`paperTermOne` conditions both factors on the same raw prefix, and it is not shown to equal the
first term of equation (30) as obtained from the source. The bound for that term is proved for
`paperNativeTermOne` (module `Grassmann.Pseudorandom.Lemma72.PaperNativeFinish`), whose
conditional masses are indexed by a semantic common key and whose M1 factor is compared with
`termOneD1PrefixFirstFactor` through one prefix per key.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The paper's post-shear first term as a conditional product: the average over the prefix
`pref` of the sum over the common `(W,Y,D)` frequency `shared` of the M1 factor
`termOneD1PrefixFirstFactor` times the M3 mass `termOneD1M3PaperFixedStaticSharedFrequencyMass`.
Both factors are conditioned on the same raw prefix; the version indexed by a semantic common
key is `paperNativeTermOne`. -/
noncomputable def MainTheorem.Eq30.paperTermOne
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg
    (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right,
        termOneD1PrefixFirstFactor data B F pref shared *
          termOneD1M3PaperFixedStaticSharedFrequencyMass
            data hb B F pref shared)

/-- The paper conditional product is nonnegative. -/
theorem MainTheorem.Eq30.paperTermOne_nonneg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    0 ≤ MainTheorem.Eq30.paperTermOne data hb B F := by
  classical
  unfold MainTheorem.Eq30.paperTermOne
  apply Probability.avg_nonneg
  intro pref
  apply Finset.sum_nonneg
  intro shared _
  apply mul_nonneg
  · exact termOneD1PrefixFirstFactor_nonneg data B F pref shared
  · unfold termOneD1M3PaperFixedStaticSharedFrequencyMass
    exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ =>
        Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _

namespace FourWiseCorrelation.Equation30

/-- Lemma 7.2 for the paper's post-shear conditional product: if `B` is an orthogonal pairing,
`F` is `0/1`-valued, basis-invariant and satisfies `HPseudorandom F idx.1 ε` with `0 ≤ ε`, and
`idx < l`, then `paperTermOne` is at most `pairTermBound idx d₁ l (fourierLevelSqMass B F idx) ε`.

Appendix A.5 bounds the average by one prefix/shared-frequency fiber of the M1 factor times the
M3 mass; the Lemma 3.20 estimate bounds that fiber, and fixed-static Parseval identifies the M3
mass with the zoom-level square mass.
-/
theorem paperTermOne_le_pairBound
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (heps : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidxlt : idx.1 < l) :
    MainTheorem.Eq30.paperTermOne data hb B F ≤
      MainTheorem.Boundary.pairTermBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
        l (MainTheorem.Boundary.fourierLevelSqMass B F idx) eps := by
  classical
  unfold MainTheorem.Eq30.paperTermOne
  obtain ⟨keyMax, hcollapse⟩ :=
    avg_sum_termOneD1PrefixFirstFactor_mul_m3PaperMass_le_someFiber
      data hb B hB F
  let firstMax :=
    termOneD1PrefixFirstFactor data B F keyMax.1 keyMax.2
  let zoomMass :=
    Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2)
  apply FourCorrelation.termOneBound
    (Shared := Unit) (Right := Unit) B hB hBasis idx
    (Probability.avg
      (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
        ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
          termOneD1PrefixFirstFactor data B F pref shared *
            termOneD1M3PaperFixedStaticSharedFrequencyMass
              data hb B F pref shared))
    (fun _ : Unit => firstMax) (fun _ _ : Unit => zoomMass) heps
  · exact le_rfl
  · intro _
    exact termOneD1PrefixFirstFactor_nonneg
      data B F keyMax.1 keyMax.2
  · intro _ _
    unfold zoomMass
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  · calc
      _ ≤ firstMax * zoomMass := hcollapse
      _ = Probability.avg (fun _ : Unit =>
          firstMax * Probability.avg (fun _ : Unit => zoomMass)) := by
        rw [Probability.avg_const, Probability.avg_const]
  · intro _
    unfold firstMax
    exact termOneD1PrefixFirstFactor_le_final
      data B hB F hBasis h01 hpr hidxlt keyMax.1 keyMax.2
  · rw [Probability.avg_const]

end FourWiseCorrelation.Equation30

end Grassmann.Pseudorandom
