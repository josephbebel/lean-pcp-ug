import Gaussian.Hypercontractivity.OU.RealLineReduction
import Gaussian.Entropy.ProductCoordinate

/-!
# The tensorization step from the product-space inequality

This file reduces the tensorization step `MooGaussianCoordinateEntropyTensorization` to a
log-Sobolev inequality on the product `ℝ × (Fin n → ℝ)` with measure `γ₁ ⊗ γₙ`
(`MooGaussianCoordinateEntropyProductTransport`), by identifying `Fin (n + 1) → ℝ` with
`ℝ × (Fin n → ℝ)`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The log-Sobolev inequality on `ℝ × ℝⁿ` with measure `γ₁ ⊗ γₙ`: for every `n` and every positive
`C¹` function `G`, `Ent(G) ≤ ½ ∫ (|∂₁G|² + |∇₂G|²)/G`.

No integrability is assumed and the integrals are Bochner integrals (`0` on non-integrable
functions), so, as for `GaussianCoordinateLogSobolevEntropyForm`, the statement is false: at
`n = 0`, a bounded positive `G` with infinite Fisher information in the first coordinate has
right side `0` and positive entropy. It is used only as a hypothesis. -/
def MooGaussianCoordinateEntropyProductTransport : Prop :=
  ∀ n (G : ℝ × (Fin n → ℝ) → ℝ),
    (∀ p, 0 < G p) →
    ContDiff ℝ 1 G →
    gaussianEntropyProd n G ≤
      ∫ p, (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
          ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
          G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n))

/-- The product-space log-Sobolev inequality implies the tensorization step. -/
theorem mooGaussianCoordinateEntropyTensorization_of_productTransport
    (hprod : MooGaussianCoordinateEntropyProductTransport) :
    MooGaussianCoordinateEntropyTensorization := by
  intro n h1 hn g hg_pos hg_smooth
  let G : ℝ × (Fin n → ℝ) → ℝ := fun p => g (fun i : Fin (n + 1) => Fin.cases p.1 p.2 i)
  have hEqg : g = fun x : Fin (n + 1) → ℝ => G (x 0, fun j : Fin n => x (Fin.succ j)) := by
    funext x
    have hx : (fun i : Fin (n + 1) => Fin.cases (x 0) (fun j : Fin n => x (Fin.succ j)) i) = x := by
      ext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rfl
    simpa [G] using (congrArg g hx).symm
  have hG_pos : ∀ p, 0 < G p := by
    intro p
    exact hg_pos (fun i : Fin (n + 1) => Fin.cases p.1 p.2 i)
  have hG_smooth : ContDiff ℝ 1 G := by
    let s : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ := fun p i => Fin.cases p.1 p.2 i
    have hGs : G = fun p => g (s p) := by
      funext p
      rfl
    have hs : ContDiff ℝ 1 s := by
      refine contDiff_pi.2 ?_
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [s] using
          (contDiff_fst : ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) => p.1)
      · intro j
        have hcoord : ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) => p.2 j) :=
          (contDiff_pi.1 contDiff_snd) j
        simpa [s] using hcoord
    rw [hGs]
    exact hg_smooth.comp hs
  have hbase := hprod n G hG_pos hG_smooth
  rw [← gaussianEntropyCoord_succ_eq_prod G] at hbase
  calc
    gaussianEntropyCoord (n + 1) g =
        gaussianEntropyCoord (n + 1) (fun x : Fin (n + 1) → ℝ => G (x 0, fun j : Fin n => x (Fin.succ j))) := by
          rw [hEqg]
    _ ≤
        ∫ p, (1 / 2 : ℝ) *
          (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
            ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
            G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := hbase
    _ = ∫ x : Fin (n + 1) → ℝ,
          (1 / 2 : ℝ) *
            ((∑ i : Fin (n + 1),
                (gradient' (fun x : Fin (n + 1) → ℝ => G (x 0, fun j : Fin n => x (Fin.succ j))) x i) ^
                  (2 : ℕ)) /
              G (x 0, fun j : Fin n => x (Fin.succ j))) ∂Gaussian.coordinateGaussian (n + 1) := by
          exact (coordinateGaussian_succ_energy_eq_prod G).symm
    _ = ∫ x : Fin (n + 1) → ℝ,
          (1 / 2 : ℝ) *
            ((∑ i : Fin (n + 1), (gradient' g x i) ^ (2 : ℕ)) / g x) ∂Gaussian.coordinateGaussian (n + 1) := by
          simp [hEqg]

theorem mooGaussianEuclideanLogSobolevSq_of_real_and_productTransport
    (hreal : GaussianRealLogSobolevEntropyForm)
    (hprod : MooGaussianCoordinateEntropyProductTransport) :
    GaussianEuclideanLogSobolevSq := by
  exact
    mooGaussianEuclideanLogSobolevSq_of_real_and_tensorization hreal
      (mooGaussianCoordinateEntropyTensorization_of_productTransport hprod)

/-- From the one-dimensional log-Sobolev inequality and the product-space inequality:
`E[|T_ρ f|³] ≤ (E[f²])^{3/2}` at `ρ = 1/√2` for every bounded measurable `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_real_and_productTransport_of_bdd
    (hreal : GaussianRealLogSobolevEntropyForm)
    (hprod : MooGaussianCoordinateEntropyProductTransport) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
      Measurable f →
      (∃ C, ∀ z, |f z| ≤ C) →
      Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwo_of_real_and_tensorization_of_bdd hreal
      (mooGaussianCoordinateEntropyTensorization_of_productTransport hprod)

end

end Gaussian
