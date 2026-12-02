import Grassmann.Affine.FiniteDifference.PolynomialBridge
import Grassmann.Affine.PrimeField.MultivariateBridge
import Grassmann.Affine.PrimeField.UnivariateBridge

/-!
# Prime-field instances of `DegreeLEPolynomialBridge`

`DegreeLEPolynomialBridge K n d` asserts that every function `Kⁿ → K` of finite-difference
degree `≤ d` is the evaluation of a polynomial of total degree `≤ d`; the robust Reed–Muller
results take it as input. For `K = ZMod p` it holds for all `n` when `d < p`
(`zmodPrimeDegreeLEPolynomialBridge`), and this file proves it for `n = 1` and every `d`
(`zmodPrimeDegreeLEPolynomialBridgeFinOne`).
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

/--
`DegreeLEPolynomialBridge (ZMod p) 1 d` for every `d`: a function of one variable over
`ZMod p` of finite-difference degree `≤ d` is a polynomial of degree `≤ d`.
-/
theorem zmodPrimeDegreeLEPolynomialBridgeFinOne
    (p d : ℕ) [Fact p.Prime] :
    DegreeLEPolynomialBridge (ZMod p) 1 d where
  represent := by
    intro f hdeg
    let f₁ : ZMod p → ZMod p := fun t => f (fun _ : Fin 1 => t)
    have hdeg₁ : DegreeLE d f₁ := by
      intro x dirs
      let xvec : Fin 1 → ZMod p := fun _ => x
      let dirvecs : Fin (d + 1) → (Fin 1 → ZMod p) :=
        fun j _ => dirs j
      have h := hdeg xvec dirvecs
      have hsum :
          alternatingCubeSum f xvec dirvecs =
            alternatingCubeSum f₁ x dirs := by
        unfold alternatingCubeSum f₁
        apply Finset.sum_congr rfl
        intro bits _hbits
        congr 2
        ext i
        fin_cases i
        simp only [cubePoint, xvec, dirvecs, Pi.add_apply]
        congr 1
        rw [Fintype.sum_apply]
        apply Finset.sum_congr rfl
        intro j _hj
        by_cases hb : bits j = true
        · simp [hb]
        · simp [hb]
      rwa [hsum] at h
    rcases exists_zmod_univariate_polynomial_of_degreeLE f₁ hdeg₁ with
      ⟨P, hPdeg, hPeval⟩
    refine ⟨Polynomial.toMvPolynomial (0 : Fin 1) P, ?_, ?_⟩
    · exact (totalDegree_toMvPolynomial_le_natDegree (0 : Fin 1) P).trans hPdeg
    · intro x
      have hx : x = fun _ : Fin 1 => x 0 := by
        funext i
        fin_cases i
        rfl
      rw [hx]
      change f₁ (x 0) =
        MvPolynomial.eval (fun _ : Fin 1 => x 0) (Polynomial.toMvPolynomial 0 P)
      rw [hPeval (x 0), MvPolynomial.eval_toMvPolynomial]

end FiniteDifference

end

end Grassmann.Affine
