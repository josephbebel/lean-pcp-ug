import Gaussian.Hermite.Expansion.DerivativeCoeff
import Gaussian.RobustBorell.Poincare.SideHermiteGrowth
import Gaussian.BakryLedoux.Growth.Polynomial
import Gaussian.OU.Differentiation.TimeSpaceSemigroup
import Gaussian.Calculus.Gradient.Bridge

namespace Gaussian

open RobustBorell

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace GaussianBV

/--
If an approximant is uniformly bounded by `1`, then multiplying it by a multivariate Hermite
polynomial preserves polynomial growth.
-/
lemma boundedApproximant_mul_hermiteMulti_has_poly_growth
    (A : Rn(n) → ℝ) (α : Fin n → ℕ)
    (hA_bound : ∀ x : Rn(n), ‖A x‖ ≤ 1) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n),
        ‖A x * hermiteMulti (n := n) α x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  classical
  rcases hermiteMulti_polyGrowth (n := n) α with ⟨C0, m0, hC0, hm0, h0⟩
  refine ⟨C0, m0, hC0, hm0, ?_⟩
  intro x
  calc
    ‖A x * hermiteMulti (n := n) α x‖
        = ‖A x‖ * ‖hermiteMulti (n := n) α x‖ := by
            rw [norm_mul]
    _ ≤ 1 * ‖hermiteMulti (n := n) α x‖ := by
          exact mul_le_mul_of_nonneg_right (hA_bound x) (norm_nonneg _)
    _ = ‖hermiteMulti (n := n) α x‖ := by ring
    _ ≤ C0 * (1 + ‖x‖ ^ m0) := h0 x

/--
Derivative polynomial growth for `x ↦ A x * H_α x`, assuming `A` is `C¹`, bounded by `1`, and
has coordinate-gradient polynomial growth.
-/
lemma fderiv_boundedApproximant_mul_hermiteMulti_has_poly_growth_of_grad_has_poly_growth
    (A : Rn(n) → ℝ) (α : Fin n → ℕ)
    (hA_smooth : ContDiff ℝ 1 A)
    (hA_bound : ∀ x : Rn(n), ‖A x‖ ≤ 1)
    (hA_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' A x i‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n),
        ‖fderiv ℝ (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  classical
  rcases hA_grad_growth with ⟨CA, mu, hCA_pos, hmu, hgradA⟩
  rcases hermiteMulti_polyGrowth (n := n) α with ⟨CH, mH, hCH, hmH, hH⟩
  have hHgrad : ∀ i : Fin n, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n), ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ ≤
        C * (1 + ‖x‖ ^ m) :=
    fun i => hermiteMulti_grad_has_poly_growth (n := n) α i
  choose CHg mHg hCHg hmHg hHg using hHgrad

  let CgSum : ℝ := (∑ i : Fin n, CHg i) + 1
  let mgSum : ℝ := ∑ i : Fin n, mHg i
  have hCgSum : 0 < CgSum := by
    have hsum : 0 ≤ (∑ i : Fin n, CHg i) :=
      Finset.sum_nonneg (fun i _ => (le_of_lt (hCHg i)))
    linarith [hsum]
  have hmgSum : 0 ≤ mgSum := by
    simp [mgSum, Finset.sum_nonneg, hmHg]

  let m : ℝ := mu + mH + mgSum
  have hm : 0 ≤ m := by nlinarith [hmu, hmH, hmgSum]
  let Cgrad : ℝ := 8 * (CA * CH) + 4 * CgSum
  have hCgrad_pos : 0 < Cgrad := by
    have h1 : 0 < 8 * (CA * CH) := by
      have : 0 < CA * CH := mul_pos hCA_pos hCH
      nlinarith
    have h2 : 0 < 4 * CgSum := by nlinarith [hCgSum]
    linarith
  have hgrad_prod :
      ∀ i : Fin n, ∀ x : Rn(n),
        ‖gradient'
            (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) x i‖ ≤
          Cgrad * (1 + ‖x‖ ^ m) := by
    intro i x
    have hdiff1 : DifferentiableAt ℝ A x :=
      (hA_smooth.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hdiff2 : DifferentiableAt ℝ (fun z : Rn(n) => hermiteMulti (n := n) α z) x :=
      (Gaussian.Hermite.contDiff_hermiteMulti (n := n) α (1 : WithTop ℕ∞)).differentiable
        (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt
    have hprod :
        gradient'
            (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) x i =
          gradient' A x i * hermiteMulti (n := n) α x +
            A x * gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i := by
      exact gradient'_mul (f := A)
        (g := fun z : Rn(n) => hermiteMulti (n := n) α z) (x := x) hdiff1 hdiff2 i
    have hA0 : ‖A x‖ ≤ 1 := hA_bound x
    have hH_up : ‖hermiteMulti (n := n) α x‖ ≤ CH * (1 + ‖x‖ ^ mH) := hH x
    have hHg_up0 : ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ ≤
        CHg i * (1 + ‖x‖ ^ (mHg i)) := hHg i x
    have hHg_up : ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ ≤
        (2 * CgSum) * (1 + ‖x‖ ^ mgSum) := by
      have hCgi : CHg i ≤ CgSum := by
        have hCgi' : CHg i ≤ ∑ j : Fin n, CHg j := by
          simpa using (Finset.single_le_sum (f := fun j : Fin n => CHg j)
            (fun j _ => le_of_lt (hCHg j)) (by simp : i ∈ (Finset.univ : Finset (Fin n))))
        exact le_trans hCgi' (by simp [CgSum])
      have hmgi : mHg i ≤ mgSum := by
        simpa [mgSum] using (Finset.single_le_sum (f := fun j : Fin n => mHg j)
          (fun j _ => hmHg j) (by simp : i ∈ (Finset.univ : Finset (Fin n))))
      have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
      have hpow : ‖x‖ ^ (mHg i) ≤ 1 + ‖x‖ ^ mgSum :=
        rpow_le_one_add_rpow_of_le (r := ‖x‖) hx0 (hmHg i) hmgi
      calc
        ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖
            ≤ CHg i * (1 + ‖x‖ ^ (mHg i)) := hHg_up0
        _ ≤ CHg i * (2 * (1 + ‖x‖ ^ mgSum)) := by
              have h12 : 1 + ‖x‖ ^ (mHg i) ≤ 2 * (1 + ‖x‖ ^ mgSum) := by
                have h1 : 1 + ‖x‖ ^ (mHg i) ≤ 2 + ‖x‖ ^ mgSum := by linarith [hpow]
                have hy : 0 ≤ ‖x‖ ^ mgSum := Real.rpow_nonneg hx0 _
                have h2 : 2 + ‖x‖ ^ mgSum ≤ 2 * (1 + ‖x‖ ^ mgSum) := by
                  have : 2 + ‖x‖ ^ mgSum ≤ 2 + 2 * (‖x‖ ^ mgSum) := by linarith [hy]
                  simpa [mul_add, add_mul, two_mul, mul_assoc, add_assoc, add_left_comm, add_comm] using this
                exact le_trans h1 h2
              exact mul_le_mul_of_nonneg_left h12 (le_of_lt (hCHg i))
        _ ≤ CgSum * (2 * (1 + ‖x‖ ^ mgSum)) := by
              have hnonneg : 0 ≤ 2 * (1 + ‖x‖ ^ mgSum) := by
                have : 0 ≤ 1 + ‖x‖ ^ mgSum := by
                  have : 0 ≤ ‖x‖ ^ mgSum := Real.rpow_nonneg hx0 _
                  linarith
                nlinarith
              exact mul_le_mul_of_nonneg_right hCgi hnonneg
        _ = (2 * CgSum) * (1 + ‖x‖ ^ mgSum) := by ring
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
    have hmul :
        (1 + ‖x‖ ^ mu) * (1 + ‖x‖ ^ mH) ≤ 4 * (1 + ‖x‖ ^ (mu + mH)) :=
      one_add_rpow_prod_le (t := ‖x‖) (m₁ := mu) (m₂ := mH) hx0 hmu hmH
    have hpow_up : ‖x‖ ^ (mu + mH) ≤ 1 + ‖x‖ ^ m := by
      have : mu + mH ≤ m := by linarith [hmgSum]
      exact rpow_le_one_add_rpow_of_le (r := ‖x‖) hx0 (by nlinarith [hmu, hmH]) this
    have hpow_up2 : ‖x‖ ^ mgSum ≤ 1 + ‖x‖ ^ m := by
      have : mgSum ≤ m := by linarith [hmu, hmH]
      exact rpow_le_one_add_rpow_of_le (r := ‖x‖) hx0 hmgSum this
    have habs :
        ‖gradient'
            (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) x i‖ ≤
          ‖gradient' A x i‖ * ‖hermiteMulti (n := n) α x‖ +
            ‖A x‖ *
              ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ := by
      have := norm_add_le
        (gradient' A x i * hermiteMulti (n := n) α x)
        (A x * gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i)
      simpa [hprod, norm_mul, mul_assoc] using this
    have hA_term :
        ‖gradient' A x i‖ * ‖hermiteMulti (n := n) α x‖ ≤
          (8 * (CA * CH)) * (1 + ‖x‖ ^ m) := by
      have h1 : ‖gradient' A x i‖ ≤ CA * (1 + ‖x‖ ^ mu) := hgradA i x
      have h2 : ‖hermiteMulti (n := n) α x‖ ≤ CH * (1 + ‖x‖ ^ mH) := hH_up
      have hCA_nonneg : 0 ≤ CA * (1 + ‖x‖ ^ mu) := by
        have : 0 ≤ 1 + ‖x‖ ^ mu := by
          have : 0 ≤ ‖x‖ ^ mu := Real.rpow_nonneg (norm_nonneg _) _
          linarith
        exact mul_nonneg hCA_pos.le this
      have hmul_le :
          ‖gradient' A x i‖ * ‖hermiteMulti (n := n) α x‖ ≤
            (CA * (1 + ‖x‖ ^ mu)) * (CH * (1 + ‖x‖ ^ mH)) :=
        mul_le_mul h1 h2 (norm_nonneg _) hCA_nonneg
      have hmul_eq : (CA * (1 + ‖x‖ ^ mu)) * (CH * (1 + ‖x‖ ^ mH)) =
          (CA * CH) * ((1 + ‖x‖ ^ mu) * (1 + ‖x‖ ^ mH)) := by ring
      calc
        ‖gradient' A x i‖ * ‖hermiteMulti (n := n) α x‖
            ≤ (CA * CH) * ((1 + ‖x‖ ^ mu) * (1 + ‖x‖ ^ mH)) := by
                  simpa [hmul_eq] using hmul_le
        _ ≤ (CA * CH) * (4 * (1 + ‖x‖ ^ (mu + mH))) := by
              gcongr
        _ ≤ (CA * CH) * (4 * (2 * (1 + ‖x‖ ^ m))) := by
              have hpow' : 1 + ‖x‖ ^ (mu + mH) ≤ 2 * (1 + ‖x‖ ^ m) := by
                have h1 : 1 + ‖x‖ ^ (mu + mH) ≤ 2 + ‖x‖ ^ m := by linarith [hpow_up]
                have hy : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg _) _
                have h2 : 2 + ‖x‖ ^ m ≤ 2 * (1 + ‖x‖ ^ m) := by
                  have : 2 + ‖x‖ ^ m ≤ 2 + 2 * (‖x‖ ^ m) := by linarith [hy]
                  simpa [mul_add, add_mul, two_mul, mul_assoc, add_assoc, add_left_comm, add_comm] using this
                exact le_trans h1 h2
              gcongr
        _ = (8 * (CA * CH)) * (1 + ‖x‖ ^ m) := by ring
    have hB_term :
        ‖A x‖ * ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ ≤
          (4 * CgSum) * (1 + ‖x‖ ^ m) := by
      have h1 : ‖A x‖ ≤ 1 := hA0
      have h2 : ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ ≤
          (2 * CgSum) * (1 + ‖x‖ ^ mgSum) := hHg_up
      have hstart :
          ‖A x‖ * ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ ≤
            (2 * CgSum) * (1 + ‖x‖ ^ mgSum) := by
        have hstart' :
            ‖A x‖ * ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ ≤
              1 * ((2 * CgSum) * (1 + ‖x‖ ^ mgSum)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        simpa [one_mul, mul_assoc] using hstart'
      have hpow' : 1 + ‖x‖ ^ mgSum ≤ 2 * (1 + ‖x‖ ^ m) := by
        have h1 : 1 + ‖x‖ ^ mgSum ≤ 2 + ‖x‖ ^ m := by linarith [hpow_up2]
        have hy : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg _) _
        have h2 : 2 + ‖x‖ ^ m ≤ 2 * (1 + ‖x‖ ^ m) := by
          have : 2 + ‖x‖ ^ m ≤ 2 + 2 * (‖x‖ ^ m) := by linarith [hy]
          simpa [mul_add, add_mul, two_mul, mul_assoc, add_assoc, add_left_comm, add_comm] using this
        exact le_trans h1 h2
      have hC : 0 ≤ 2 * CgSum := by nlinarith [hCgSum.le]
      have hstep : (2 * CgSum) * (1 + ‖x‖ ^ mgSum) ≤
          (2 * CgSum) * (2 * (1 + ‖x‖ ^ m)) := by
        exact mul_le_mul_of_nonneg_left hpow' hC
      calc
        ‖A x‖ * ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖
            ≤ (2 * CgSum) * (1 + ‖x‖ ^ mgSum) := hstart
        _ ≤ (2 * CgSum) * (2 * (1 + ‖x‖ ^ m)) := hstep
        _ = (4 * CgSum) * (1 + ‖x‖ ^ m) := by ring
    calc
      ‖gradient' (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) x i‖
          ≤ ‖gradient' A x i‖ * ‖hermiteMulti (n := n) α x‖ +
              ‖A x‖ *
                ‖gradient' (fun z : Rn(n) => hermiteMulti (n := n) α z) x i‖ := habs
      _ ≤ (8 * (CA * CH)) * (1 + ‖x‖ ^ m) + (4 * CgSum) * (1 + ‖x‖ ^ m) := by
            exact add_le_add hA_term hB_term
      _ = Cgrad * (1 + ‖x‖ ^ m) := by ring

  have hg_smooth :
      ContDiff ℝ 1 (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) := by
    have hH : ContDiff ℝ 1 (fun z : Rn(n) => hermiteMulti (n := n) α z) := by
      simpa using (Gaussian.Hermite.contDiff_hermiteMulti (n := n) α (1 : WithTop ℕ∞))
    simpa using hA_smooth.mul hH
  refine ⟨(n.succ : ℝ) * Cgrad, m,
    mul_pos (Nat.cast_pos.2 (Nat.succ_pos _)) hCgrad_pos, hm, ?_⟩
  intro x
  have hfderiv0 :
      ‖fderiv ℝ (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) x‖ ≤
        (n : ℝ) * Cgrad * (1 + ‖x‖ ^ m) :=
    OrnsteinUhlenbeck.norm_fderiv_le_of_forall_norm_gradient_le (n := n)
      (g := fun z : Rn(n) => A z * hermiteMulti (n := n) α z)
      hg_smooth (C := Cgrad) (m := m)
      (by
        intro i y
        exact hgrad_prod i y) x
  have hn : (n : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.le_succ n
  have hfac : 0 ≤ Cgrad * (1 + ‖x‖ ^ m) := by
    have : 0 ≤ 1 + ‖x‖ ^ m := by
      have : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg _) _
      linarith
    exact mul_nonneg (le_of_lt hCgrad_pos) this
  have hn' :
      (n : ℝ) * (Cgrad * (1 + ‖x‖ ^ m)) ≤ (n.succ : ℝ) * (Cgrad * (1 + ‖x‖ ^ m)) :=
    mul_le_mul_of_nonneg_right hn hfac
  have : ‖fderiv ℝ (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) x‖ ≤
      (n.succ : ℝ) * Cgrad * (1 + ‖x‖ ^ m) := by
    have : ‖fderiv ℝ (fun z : Rn(n) => A z * hermiteMulti (n := n) α z) x‖ ≤
        (n : ℝ) * (Cgrad * (1 + ‖x‖ ^ m)) := by
      simpa [mul_assoc] using hfderiv0
    exact this.trans (by simpa [mul_assoc] using hn')
  simpa [mul_assoc] using this

end GaussianBV

end

end Gaussian
