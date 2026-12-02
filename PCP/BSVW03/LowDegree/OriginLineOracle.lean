import PCP.BSVW03.LowDegree.AugmentedTest
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Geometric origin-line questions for the augmented BSVW test

In its origin-line case, the augmented low-degree test samples a raw direction `z`, but the prover
must be queried by the geometric line through the origin.  Otherwise an adversarial prover could
answer differently on the two names `z` and `c • z` of the same line, invalidating the rescaling
identity used in Theorem A.6.

Here nonzero origin lines are represented by projective points, with a separate question for the
zero direction.  Answers are parameterized along `Projectivization.rep`; the unique scalar taking
that representative to the sampled raw direction reparameterizes the answer.  The rescaling law
and degree bound then hold for every oracle by construction.
-/

namespace PCP.BSVW03
section

open scoped LinearAlgebra.Projectivization

noncomputable section

/-- A geometric line through the origin, with a separate degenerate zero direction. -/
abbrev OriginLineQuestion (F : Type*) [Field F] (m : ℕ) :=
  Unit ⊕ Projectivization F (Fin m → F)

/-- A univariate answer whose degree bound is enforced by its carrier. -/
abbrev BoundedOriginLinePolynomial (F : Type*) [Field F] (d : ℕ) :=
  {p : Polynomial F // p.natDegree ≤ d}

/-- A raw nonzero direction is a scalar multiple of the canonical representative of its
projective class. -/
theorem exists_projectiveDirectionScale
    {F : Type*} [Field F] {m : ℕ} (z : Fin m → F) (hz : z ≠ 0) :
    ∃ s : F, s • (Projectivization.mk F z hz).rep = z := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F z hz
  refine ⟨(a : F)⁻¹, ?_⟩
  rw [← ha]
  simpa only [Units.smul_def] using inv_smul_smul₀ (Units.ne_zero a) z

/-- The scalar expressing a raw direction in the canonical representative of its projective
class; it is set to zero at the degenerate direction. -/
noncomputable def projectiveDirectionScale
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ} (z : Fin m → F) : F :=
  if hz : z = 0 then 0 else Classical.choose (exists_projectiveDirectionScale z hz)

/-- The defining equation for `projectiveDirectionScale`. -/
theorem projectiveDirectionScale_spec
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (z : Fin m → F) (hz : z ≠ 0) :
    projectiveDirectionScale z • (Projectivization.mk F z hz).rep = z := by
  rw [projectiveDirectionScale, dif_neg hz]
  exact Classical.choose_spec (exists_projectiveDirectionScale z hz)

/-- Scaling a raw direction scales its coordinate in the fixed projective representative by
the same field element. -/
theorem projectiveDirectionScale_smul
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (c : F) (hc : c ≠ 0) (z : Fin m → F) (hz : z ≠ 0) :
    projectiveDirectionScale (c • z) = c * projectiveDirectionScale z := by
  have hcz : c • z ≠ 0 := smul_ne_zero hc hz
  have hproj :
      Projectivization.mk F (c • z) hcz = Projectivization.mk F z hz := by
    exact (Projectivization.mk_eq_mk_iff' F (c • z) z hcz hz).2 ⟨c, rfl⟩
  apply smul_left_injective F
    (Projectivization.rep_nonzero (Projectivization.mk F z hz))
  calc
    projectiveDirectionScale (c • z) • (Projectivization.mk F z hz).rep =
        projectiveDirectionScale (c • z) •
          (Projectivization.mk F (c • z) hcz).rep := by rw [hproj]
    _ = c • z := projectiveDirectionScale_spec (c • z) hcz
    _ = (c * projectiveDirectionScale z) •
        (Projectivization.mk F z hz).rep := by
      rw [mul_smul, projectiveDirectionScale_spec z hz]

/-- Reparameterize a geometric-line answer so that parameter `t` denotes the raw point `t • z`.
The zero direction uses its separate answer verbatim. -/
def originPolynomialOfProjectiveOracle
    {F : Type*} [Field F] [DecidableEq F] {m d : ℕ}
    (oracle : OriginLineQuestion F m → BoundedOriginLinePolynomial F d)
    (z : Fin m → F) : Polynomial F :=
  if hz : z = 0 then (oracle (Sum.inl ())).1
  else
    (oracle (Sum.inr (Projectivization.mk F z hz))).1.comp
      (Polynomial.C (projectiveDirectionScale z) * Polynomial.X)

/-- Projective reparameterization preserves the answer's degree bound. -/
theorem originPolynomialOfProjectiveOracle_natDegree_le
    {F : Type*} [Field F] [DecidableEq F] {m d : ℕ}
    (oracle : OriginLineQuestion F m → BoundedOriginLinePolynomial F d)
    (z : Fin m → F) :
    (originPolynomialOfProjectiveOracle oracle z).natDegree ≤ d := by
  by_cases hz : z = 0
  · simp [originPolynomialOfProjectiveOracle, hz, (oracle (Sum.inl ())).2]
  · rw [originPolynomialOfProjectiveOracle, dif_neg hz]
    calc
      ((oracle (Sum.inr (Projectivization.mk F z hz))).1.comp
        (Polynomial.C (projectiveDirectionScale z) * Polynomial.X)).natDegree ≤
          (oracle (Sum.inr (Projectivization.mk F z hz))).1.natDegree *
            (Polynomial.C (projectiveDirectionScale z) * Polynomial.X).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul (oracle _).2
        (Polynomial.natDegree_mul_le.trans (by simp))
      _ = d := Nat.mul_one d

/-- Every projective origin-line oracle induces exactly the rescaling law required by the
augmented BSVW analysis; no consistency hypothesis on an adversarial strategy is needed. -/
theorem originPolynomialOfProjectiveOracle_isOriginRescaling
    {F : Type*} [Field F] [DecidableEq F] {m d : ℕ}
    (oracle : OriginLineQuestion F m → BoundedOriginLinePolynomial F d) :
    IsOriginRescaling (originPolynomialOfProjectiveOracle oracle) := by
  intro c hc z hz t
  have hcz : c • z ≠ 0 := smul_ne_zero hc hz
  have hproj :
      Projectivization.mk F (c • z) hcz = Projectivization.mk F z hz := by
    exact (Projectivization.mk_eq_mk_iff' F (c • z) z hcz hz).2 ⟨c, rfl⟩
  rw [originPolynomialOfProjectiveOracle, dif_neg hcz,
    originPolynomialOfProjectiveOracle, dif_neg hz, hproj,
    Polynomial.eval_comp, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_X,
    projectiveDirectionScale_smul c hc z hz]
  congr 1
  ring

/-- The honest answer on a geometric origin line is the ambient polynomial restricted to the
canonical projective representative of that line. -/
def honestProjectiveOriginOracle
    {F : Type*} [Field F] {m d : ℕ}
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) :
    OriginLineQuestion F m → BoundedOriginLinePolynomial F d
  | Sum.inl _ =>
      ⟨dilationPoly P 0, (natDegree_dilationPoly_le P 0).trans hP⟩
  | Sum.inr q =>
      ⟨dilationPoly P q.rep, (natDegree_dilationPoly_le P q.rep).trans hP⟩

/-- Reparameterizing the honest geometric answer by a raw direction reads the ambient
polynomial at that direction. -/
theorem honestProjectiveOriginOracle_eval_one
    {F : Type*} [Field F] [DecidableEq F] {m d : ℕ}
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d)
    (z : Fin m → F) :
    (originPolynomialOfProjectiveOracle
      (honestProjectiveOriginOracle P hP) z).eval 1 = MvPolynomial.eval z P := by
  by_cases hz : z = 0
  · subst z
    simp [originPolynomialOfProjectiveOracle, honestProjectiveOriginOracle,
      eval_dilationPoly]
  · rw [originPolynomialOfProjectiveOracle, dif_neg hz, Polynomial.eval_comp]
    simp only [honestProjectiveOriginOracle, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_one, eval_dilationPoly]
    rw [projectiveDirectionScale_spec z hz]

end

end
end PCP.BSVW03
