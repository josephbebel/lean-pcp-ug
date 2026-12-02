import Gaussian.NoiseOp.Multilinear
import Slice.Harmonic.Polynomial.Uniqueness
import Slice.Harmonic.Gaussian.Measure

/-!
# Gaussian noise operator on harmonic extensions

On multilinear polynomials, and hence on harmonic extensions, the Gaussian (Ornstein-Uhlenbeck)
noise operator `gaussianNoiseOp ρ` acts by scaling the input by `ρ`.
-/

open Finset

namespace Slice

open scoped BigOperators

open Real

noncomputable section

namespace MultilinearPoly
open Boolean Gaussian

variable {n : ℕ}

/-- On multilinear polynomials, the Gaussian noise operator acts by scaling the input:
`T_ρ p (x) = p(ρ x)`. It combines `gaussianNoiseOp_eval_eq_eval_scaleByCard` with
`eval_scaleByCard`. -/
lemma gaussianNoiseOp_eval_eq_eval_smul (p : MultilinearPoly n) (ρ : ℝ) (x : Fin n → ℝ) :
    gaussianNoiseOp n ρ (fun y : Fin n → ℝ => p.eval y) x = p.eval (fun i => ρ * x i) := by
  calc
    gaussianNoiseOp n ρ (fun y : Fin n → ℝ => p.eval y) x =
        (MultilinearPoly.scaleByCard ρ p).eval x := by
          simpa using (MultilinearPoly.gaussianNoiseOp_eval_eq_eval_scaleByCard (n := n) p ρ x)
    _ = p.eval (fun i => ρ * x i) := by
          simpa using (MultilinearPoly.eval_scaleByCard (n := n) (c := ρ) (p := p) (x := x))

end MultilinearPoly

namespace Harmonic
open Gaussian Boolean

variable {n r : ℕ}

/-- **Gaussian noise operator on the harmonic extension**: since `harmonicExtension f` is
multilinear, `T_ρ (harmonicExtension f) (x) = harmonicExtension f (ρ x)`. This identifies the
Ornstein–Uhlenbeck operator, defined as the Gaussian average `E_Z[F(ρx + √(1-ρ²) Z)]`, with
input scaling on harmonic extensions. -/
lemma gaussianNoiseOp_harmonicExtension (f : Slice n r → ℝ) (ρ : ℝ) (x : Fin n → ℝ) :
    gaussianNoiseOp n ρ (harmonicExtension (n := n) (r := r) f) x =
      harmonicExtension (n := n) (r := r) f (fun i => ρ * x i) := by
  classical
  -- Convert `harmonicExtension f` into an explicit multilinear polynomial.
  have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
    fun i x t => (harmonicExtension_spec f).multilinear i x t
  let p : MultilinearPoly n := toMultilinearPoly (harmonicExtension (n := n) (r := r) f)
  have hp_eval : ∀ y : Fin n → ℝ, p.eval y = harmonicExtension (n := n) (r := r) f y := by
    intro y
    simpa [p] using (toMultilinearPoly_eval_eq_of_multilinear (n := n) hf_multi y)
  calc
    gaussianNoiseOp n ρ (harmonicExtension (n := n) (r := r) f) x =
        gaussianNoiseOp n ρ (fun y : Fin n → ℝ => p.eval y) x := by
          simp [hp_eval]
    _ = p.eval (fun i => ρ * x i) := by
          simpa using (MultilinearPoly.gaussianNoiseOp_eval_eq_eval_smul (n := n) p ρ x)
    _ = harmonicExtension (n := n) (r := r) f (fun i => ρ * x i) := by
          simp [hp_eval]

end Harmonic

end

end Slice
