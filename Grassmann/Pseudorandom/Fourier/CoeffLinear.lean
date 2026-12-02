import Grassmann.HGraph.FourierCoeff
import Grassmann.HGraph.CharacterOrthogonality

/-!
# Linear algebra for Fourier coefficients

This file records small algebraic facts about tuple Fourier coefficients, on top of
`Grassmann.HGraph.FourierCoeff`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/-- Fourier coefficients commute with pointwise subtraction. -/
theorem fourierCoeff_sub {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (F G : HVertex ι V → ℝ) (T : ι → V) :
    fourierCoeff B (fun x : HVertex ι V => F x - G x) T =
      fourierCoeff B F T - fourierCoeff B G T := by
  unfold fourierCoeff
  calc
    Probability.avg (fun x : HVertex ι V => (F x - G x) * hCharacter B T x)
        = Probability.avg (fun x : HVertex ι V =>
            F x * hCharacter B T x - G x * hCharacter B T x) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = Probability.avg (fun x : HVertex ι V => F x * hCharacter B T x) -
        Probability.avg (fun x : HVertex ι V => G x * hCharacter B T x) := by
          rw [Probability.avg_sub]

/-- Constants have only the zero-frequency Fourier coefficient. -/
theorem fourierCoeff_const {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) (T : ι → V) :
    fourierCoeff B (fun _ : HVertex ι V => c) T =
      c * if ∀ i, T i = 0 then 1 else 0 := by
  unfold fourierCoeff
  rw [Probability.avg_mul_left]
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB T]

/-- A nonzero frequency has zero Fourier coefficient against a constant. -/
theorem fourierCoeff_const_eq_zero_of_not_forall_eq_zero {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) {T : ι → V} (hT : ¬ ∀ i, T i = 0) :
    fourierCoeff B (fun _ : HVertex ι V => c) T = 0 := by
  rw [fourierCoeff_const B hB c T]
  rw [ite_eq_right hT]
  ring

/-- The constant's zero-frequency Fourier coefficient is the constant. -/
theorem fourierCoeff_const_zeroFrequency {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) :
    fourierCoeff B (fun _ : HVertex ι V => c) (fun _ : ι => (0 : V)) = c := by
  rw [fourierCoeff_const B hB]
  simp

end Grassmann.Pseudorandom
