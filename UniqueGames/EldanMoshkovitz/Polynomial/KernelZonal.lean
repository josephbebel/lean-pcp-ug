import UniqueGames.EldanMoshkovitz.Sphere.PolynomialSpan
import UniqueGames.EldanMoshkovitz.Sphere.ZonalKernel

/-!
# The reproducing kernel of `V_d` is zonal

A step of the proof of Lemma 6.2 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean
Unique Games* (ECCC TR20-093).  Let `V_d = spherePolynomialSpan hn d` be the span in `L²(σ)` of
the restrictions to the sphere of polynomials of total degree `≤ d`.  For a suitable orthonormal
basis of `V_d` by polynomials `p_k` of degree `≤ d`, the kernel `K(x, y) = ∑_k p_k(x) p_k(y)` is
invariant under orthogonal maps (`exists_spherePolynomialKernel_unit_invariant`, in
`UniqueGames.EldanMoshkovitz.Sphere.PolynomialSpan`), so `exists_zonal_polynomial_sphereLaw`
replaces it, inside any iterated `sphereLaw` integral, by `q(⟨x, y⟩)` for a one-variable
polynomial `q` of degree `≤ d`.
-/

open scoped BigOperators ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Set Function Matrix Topology WithLp

namespace UniqueGames.EldanMoshkovitz

noncomputable section

variable {n : ℕ}

/-- **Zonal form of the kernel of `V_d`.**  Let `0 < n`, `i ≠ j` two coordinates, and `F` a weight.
There are a family `p` of polynomials of total degree `≤ d` whose restrictions form an orthonormal
basis of `V_d`, and a one-variable polynomial `q` of degree `≤ d`, such that
`∫∫ (∑_k p_k(x) p_k(y)) F(x, y) dσ dσ = ∫∫ q(⟨x, y⟩) F(x, y) dσ dσ`.  As stated, `p` and `q` may
depend on `F`. -/
theorem exists_spherePolynomialKernel_zonal {n : ℕ} (hn : 0 < n) (d : ℕ)
    {i j : Fin n} (hij : i ≠ j)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    ∃ p : Fin (Module.finrank ℝ (spherePolynomialSpan hn d)) →
        MvPolynomial (Fin n) ℝ,
      (∀ k, (p k).totalDegree ≤ d) ∧
        Orthonormal ℝ (fun k => spherePolynomialL2 hn (p k)) ∧
        Submodule.span ℝ (Set.range (fun k => spherePolynomialL2 hn (p k))) =
          spherePolynomialSpan hn d ∧
        ∃ q : Polynomial ℝ, q.degree ≤ (d : WithBot ℕ) ∧
          ∫ x, ∫ y, spherePolynomialKernel p x y * F x y
              ∂sphereLaw n ∂sphereLaw n =
            ∫ x, ∫ y, q.eval (x ⬝ᵥ y) * F x y
              ∂sphereLaw n ∂sphereLaw n := by
  obtain ⟨p, hpdeg, hp, hspan, hK⟩ :=
    exists_spherePolynomialKernel_unit_invariant hn d
  obtain ⟨q, hqdeg, hint⟩ :=
    exists_zonal_polynomial_sphereLaw hK hij
      (spherePolynomialKernelSection p i)
      (fun y => spherePolynomialKernel_section_eval p i y) F
  refine ⟨p, hpdeg, hp, hspan, q, ?_, hint⟩
  exact hqdeg.trans (WithBot.coe_le_coe.mpr
    (totalDegree_spherePolynomialKernelSection_le p d hpdeg i))

end

end UniqueGames.EldanMoshkovitz
