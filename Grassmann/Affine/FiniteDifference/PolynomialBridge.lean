import Grassmann.Affine.FiniteDifference.DegreeCode
import Grassmann.Affine.RobustSoundness.Constructors
import Grassmann.Affine.PrimeField.Interpolation
import Grassmann.Affine.ReedMuller.Exactification

/-!
# Polynomial representation of finite-difference degree

The robust finite-difference theorem concludes closeness to a function of finite-difference
degree `≤ d`; the Reed–Muller form concludes closeness to a polynomial of total degree `≤ d`. The
structure `DegreeLEPolynomialBridge` states the algebraic fact connecting them: every function
`Kⁿ → K` of finite-difference degree `≤ d` is the evaluation of a polynomial of total degree
`≤ d`. From it this file derives

* the positive distance of the degree-`≤ d` code by Schwartz–Zippel (`degreeLECodeDistance`),
  which cocycle exactification needs;
* robust Reed–Muller soundness from robust finite-difference soundness
  (`robustReedMullerSoundness`).

The representation fails over non-prime finite fields with `MvPolynomial.totalDegree` (over `𝔽₄`,
`x ↦ x²` is additive, so it has finite-difference degree `1`); there one needs a reduced degree
notion. It holds over `ZMod p` with `d < p`: that is `zmodPrimeDegreeLEPolynomialBridge` in
`Grassmann.Affine.PrimeField.MultivariateBridge`.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {n d : ℕ}

/--
Polynomial representation for finite-difference degree: every function `(Fin n → K) → K` of
finite-difference degree `≤ d` is the evaluation of a polynomial of total degree `≤ d`.

Over `ZMod p` with `d < p` this is `zmodPrimeDegreeLEPolynomialBridge`.
-/
structure DegreeLEPolynomialBridge (K : Type*) [Field K] [Fintype K]
    (n d : ℕ) where
  represent :
    ∀ f : (Fin n → K) → K,
      DegreeLE d f →
        ∃ P : MvPolynomial (Fin n) K,
          P.totalDegree ≤ d ∧
            ∀ x : Fin n → K, f x = MvPolynomial.eval x P

namespace DegreeLEPolynomialBridge

/--
The distance bound for the degree-`≤ d` code over `Kⁿ` from a polynomial representation: by
Schwartz–Zippel, two distinct functions of degree `≤ d` differ on at least a `1 - d / |K|`
fraction of points, which is positive when `d / |K| < 1`.
-/
def degreeLECodeDistance
    (B : DegreeLEPolynomialBridge K n d)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) < 1) :
    DegreeLECodeDistance (Fin n → K) K d where
  distanceLower := 1 - (d : ℝ) / (Fintype.card K : ℝ)
  distanceLower_pos := ReedMullerExactification.threshold_pos hfield
  distance := by
    intro p q hp hq hpq
    rcases B.represent p hp with ⟨P, hPdeg, hP⟩
    rcases B.represent q hq with ⟨Q, hQdeg, hQ⟩
    have hPQ : P ≠ Q := by
      intro hpoly
      apply hpq
      funext x
      rw [hP x, hQ x, hpoly]
    have hdist :=
      ReedMullerExactification.disagreement_eventProb_ge_one_sub_degree_div_card_of_ne
        (K := K) (n := n) (d := d) (P := P) (Q := Q) hPQ hPdeg hQdeg
    have hevent :
        (fun x : Fin n → K => MvPolynomial.eval x P ≠ MvPolynomial.eval x Q) =
          (fun x : Fin n → K => p x ≠ q x) := by
      funext x
      rw [hP x, hQ x]
    simpa [hevent] using hdist

/--
Robust Reed–Muller soundness from robust finite-difference soundness and a polynomial
representation, with the same error function: the function of degree `≤ d` close to `f` is a
polynomial evaluation.
-/
def robustReedMullerSoundness
    (B : DegreeLEPolynomialBridge K n d)
    (R : RobustSoundness (Fin n → K) K d) :
    RobustReedMullerSoundness K n d where
  errorBound := R.errorBound
  close_of_reject_le := by
    intro f δ hreject
    rcases R.close_of_reject_le f δ hreject with ⟨g, hgdeg, hgclose⟩
    rcases B.represent g hgdeg with ⟨P, hPdeg, hP⟩
    refine ⟨P, hPdeg, ?_⟩
    have hevent :
        (fun x : Fin n → K => f x ≠ MvPolynomial.eval x P) =
          (fun x : Fin n → K => f x ≠ g x) := by
      funext x
      rw [hP x]
    simpa [hevent] using hgclose

end DegreeLEPolynomialBridge

end FiniteDifference

end

end Grassmann.Affine
