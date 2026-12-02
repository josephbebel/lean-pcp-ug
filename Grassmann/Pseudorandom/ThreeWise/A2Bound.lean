import Grassmann.Pseudorandom.ThreeWise.Bounds
import Grassmann.Pseudorandom.Zoom.Lemma320.CoarseDisplayedForm

/-!
# The `A₂` bound for Theorem 4.4

In the proof of Theorem 4.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for each fixed common prefix `g` one writes

`A₂(T) = ∑_{W,P} ĥ_g(W,T,P)²`.

This file proves the Parseval identity behind the equality `E_g ∑_T A₂(T) = E_g ‖h_g‖₂²`, and
combines it with Lemma 4.3 for the zoom-level function to obtain display (16), the bound
`E_g ∑_T A₂(T) ≤ a2Bound`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace ThreeWiseScalar


open scoped BigOperators
open Boolean

universe u

/-- The coefficient mass `∑_T ∑_W ∑_P ĥ(W,T,P)²` of Section 4.2. -/
def threewiseA2CoefficientMass {t n m : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (H : HVertex (Fin (t + (n + m))) V → ℝ) : ℝ :=
  ∑ T : Fin n → V, ∑ W : Fin t → V, ∑ P : Fin m → V,
    (fourierCoeff B H (Fin.append W (Fin.append T P))) ^ 2

/--
Parseval for the `A₂` coefficient mass: summing over `T,W,P` is the full
Fourier square mass of `h`.
-/
theorem threewiseA2CoefficientMass_eq_avg_sq
    {t n m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H : HVertex (Fin (t + (n + m))) V → ℝ) :
    threewiseA2CoefficientMass B H =
      Probability.avg (fun x : HVertex (Fin (t + (n + m))) V => H x ^ 2) := by
  classical
  let tailCoeff : (Fin (n + m) → V) → (Fin t → V) → ℝ := fun U W =>
    (fourierCoeff B H (Fin.append W U)) ^ 2
  let coeff : (Fin (t + (n + m)) → V) → ℝ := fun S =>
    (fourierCoeff B H S) ^ 2
  calc
    threewiseA2CoefficientMass B H
        = ∑ W : Fin t → V, ∑ T : Fin n → V, ∑ P : Fin m → V,
            (fourierCoeff B H (Fin.append W (Fin.append T P))) ^ 2 := by
          dsimp [threewiseA2CoefficientMass]
          rw [Finset.sum_comm]
    _ = ∑ W : Fin t → V, ∑ U : Fin (n + m) → V,
            (fourierCoeff B H (Fin.append W U)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro W _
          exact sum_finAppend_eq_sum (fun U => tailCoeff U W)
    _ = ∑ S : Fin (t + (n + m)) → V, (fourierCoeff B H S) ^ 2 := by
          exact sum_finAppend_eq_sum coeff
    _ = Probability.avg (fun x : HVertex (Fin (t + (n + m))) V => H x ^ 2) :=
          sum_fourierCoeff_sq_eq_avg_sq B hB H

/--
The paper's equality `E_g ∑_T A₂(T) = E_g ||h_g||₂²`, with the right-hand side
recombined into the global square norm over the appended prefix and tail.
-/
theorem avg_threewiseA2CoefficientMass_prefix_eq_avg_sq
    {s t n m : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H : HVertex (Fin (s + (t + (n + m)))) V → ℝ) :
    Probability.avg (fun g : HVertex (Fin s) V =>
        threewiseA2CoefficientMass B
          (fun z : HVertex (Fin (t + (n + m))) V => H (Fin.append g z))) =
      Probability.avg (fun x : HVertex (Fin (s + (t + (n + m)))) V => H x ^ 2) := by
  classical
  let splitSq : HVertex (Fin s) V → HVertex (Fin (t + (n + m))) V → ℝ :=
    fun g z => H (Fin.append g z) ^ 2
  calc
    Probability.avg (fun g : HVertex (Fin s) V =>
        threewiseA2CoefficientMass B
          (fun z : HVertex (Fin (t + (n + m))) V => H (Fin.append g z)))
        = Probability.avg (fun g : HVertex (Fin s) V =>
            Probability.avg (fun z : HVertex (Fin (t + (n + m))) V =>
              H (Fin.append g z) ^ 2)) := by
          apply Probability.avg_eq_of_const
          intro g
          rw [threewiseA2CoefficientMass_eq_avg_sq B hB]
    _ = Probability.avg (fun p : HVertex (Fin s) V × HVertex (Fin (t + (n + m))) V =>
          splitSq p.1 p.2) := by
          exact (Probability.avg_prod_eq_avg_avg splitSq).symm
    _ = Probability.avg (fun x : HVertex (Fin (s + (t + (n + m)))) V => H x ^ 2) := by
          exact avg_comp_equiv (Fin.appendEquiv s (t + (n + m)))
            (fun x : HVertex (Fin (s + (t + (n + m)))) V => H x ^ 2)

/--
Display (16) of the paper, after fixing the common prefix: if `E[(F^{=i})²] ≤ η` with
`i = s + t + n + m` and `0 < tail`, then the average over prefixes `g` of the `A₂` coefficient
mass of the zoom-level function is at most `a2Bound (i·i) i (i + tail) η`. The proof combines
Parseval (`avg_threewiseA2CoefficientMass_prefix_eq_avg_sq`) with Lemma 4.3
(`avg_zoomLevel_sq_le_a2Bound`).
-/
theorem avg_threewiseA2CoefficientMass_zoomLevelPrefix_le_a2Bound
    {s t n m tail : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (htail : 0 < tail) (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((s + (t + (n + m))) + tail)) V → ℝ}
    (hF : BasisInvariant F) {eta : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin ((s + (t + (n + m))) + tail)) V =>
      (fourierLevel B F (s + (t + (n + m))) x) ^ 2) ≤ eta) :
    Probability.avg (fun g : HVertex (Fin s) V =>
        threewiseA2CoefficientMass B
          (fun z : HVertex (Fin (t + (n + m))) V =>
            zoomLevel (s + (t + (n + m))) tail F (Fin.append g z))) ≤
      a2Bound ((s + (t + (n + m))) * (s + (t + (n + m))))
        (s + (t + (n + m))) ((s + (t + (n + m))) + tail) eta := by
  have hparse :=
    avg_threewiseA2CoefficientMass_prefix_eq_avg_sq B hB
      (H := zoomLevel (s + (t + (n + m))) tail F)
  rw [hparse]
  exact avg_zoomLevel_sq_le_a2Bound htail B hB hF heta

end ThreeWiseScalar
end Grassmann.Pseudorandom
