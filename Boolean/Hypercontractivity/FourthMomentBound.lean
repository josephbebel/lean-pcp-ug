import Boolean.Hypercontractivity.Bonami
import Boolean.Polynomial.Basic

/-!
# Fourth-moment bound for low-degree multilinear polynomials

For a multilinear polynomial `P` of degree at most `d`, evaluated on the uniform Boolean cube,
`E[P⁴] ≤ 9^d (E[P²])²` (`hypercontractivity_fourth_moment`), from the tensorized Bonami
inequality `Boolean.Cube.bonami_tensor_q4` at `ρ = 1/√3`.
-/

open Finset

namespace Boolean

open scoped BigOperators
open Real

/-- The constant `(q-1)^{d/2}` of the `(2, q)`-hypercontractive bound
`‖P‖_q ≤ (q-1)^{d/2} ‖P‖_2` for degree-`d` polynomials over the uniform Boolean cube. -/
noncomputable def hypercontractivityConst (d : ℕ) (q : ℝ) : ℝ :=
  (q - 1) ^ (d / 2 : ℝ)

/-- The constant `9^d` of the fourth-moment bound `E[P⁴] ≤ 9^d (E[P²])²` for degree-`d`
multilinear polynomials on the Boolean cube, the fourth power of `‖P‖₄ ≤ (√3)^d ‖P‖₂`. -/
noncomputable def fourthMomentConst (d : ℕ) : ℝ := 9 ^ d

/-- **Fourth-moment bound** (Bonami): for a multilinear polynomial `P` of degree at most `d`
on the uniform Boolean cube, `E[P⁴] ≤ 9^d (E[P²])²`.

The proof writes `P = T_ρ g` with `ρ = 1/√3`, where `g` has Fourier coefficients
`ρ^{-|S|} P̂(S)`; the tensorized Bonami inequality `Cube.bonami_tensor_q4` gives
`E[(T_ρ g)⁴] ≤ (∑_S ĝ(S)²)²`, and the degree bound gives `∑_S ĝ(S)² ≤ 3^d ∑_S P̂(S)²`, which is
`3^d E[P²]` by Parseval. -/
theorem hypercontractivity_fourth_moment
    (n : ℕ) (p : MultilinearPoly n) (d : ℕ) (hd : p.hasDegreeAtMost d) :
    Cube.avg (ι := Fin n)
        (fun x : Cube.Ω (Fin n) => (p.eval (fun i => Cube.sgn (x i))) ^ 4) ≤
      fourthMomentConst d *
        (Cube.avg (ι := Fin n)
          (fun x : Cube.Ω (Fin n) => (p.eval (fun i => Cube.sgn (x i))) ^ 2)) ^ 2 := by
  classical
  -- Walsh polynomial associated to `p` on the Boolean cube.
  let c : Finset (Fin n) → ℝ := p.coeff
  let f : Cube.Ω (Fin n) → ℝ := fun x => ∑ S : Finset (Fin n), c S * Cube.χ S x
  have hf_eval : ∀ x : Cube.Ω (Fin n), f x = p.eval (fun i => Cube.sgn (x i)) := by
    intro x
    simp [f, c, MultilinearPoly.eval, Cube.χ]

  -- Choose `ρ = 1 / √3`, so `3 ρ² = 1`.
  let ρ : ℝ := (1 / Real.sqrt 3)
  have hρ : 3 * ρ ^ 2 ≤ 1 := by
    have hsqrt3_pos : 0 < Real.sqrt (3 : ℝ) := by positivity
    have hsqrt3_ne : (Real.sqrt (3 : ℝ)) ≠ 0 := hsqrt3_pos.ne'
    have hsqrt3_sq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := by
      simp [pow_two]
    -- `ρ^2 = (1/√3)^2 = 1/3`.
    have hρ2 : ρ ^ 2 = 1 / 3 := by
      calc
        ρ ^ 2 = (1 / Real.sqrt (3 : ℝ)) ^ 2 := by simp [ρ]
        _ = (1 : ℝ) ^ 2 / (Real.sqrt (3 : ℝ)) ^ 2 := by simp
        _ = 1 / 3 := by simp [hsqrt3_sq]
    nlinarith [hρ2]
  have hρ_ne : ρ ≠ 0 := by
    have : (0 : ℝ) < ρ := by
      have hsqrt3_pos : 0 < Real.sqrt (3 : ℝ) := by positivity
      have : 0 < (1 : ℝ) / Real.sqrt (3 : ℝ) := by positivity
      simp [ρ]
    exact this.ne'

  -- Define `g` with Fourier coefficients scaled by `(1/ρ)^{|S|}` so that `Tρ g = f`.
  let c' : Finset (Fin n) → ℝ := fun S => (1 / ρ) ^ S.card * c S

  have h_lhs :
      Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (f x) ^ 4) =
        Cube.avg (ι := Fin n)
          (fun x : Cube.Ω (Fin n) =>
            (∑ S : Finset (Fin n), (ρ ^ S.card) * c' S * Cube.χ S x) ^ 4) := by
    -- Termwise: `ρ^{|S|} * (1/ρ)^{|S|} = 1`, so the inner sum equals `f`.
    have hterm : ∀ S : Finset (Fin n), (ρ ^ S.card) * c' S = c S := by
      intro S
      have hmul : (ρ ^ S.card) * ((1 / ρ) ^ S.card) = (1 : ℝ) := by
        calc
          (ρ ^ S.card) * ((1 / ρ) ^ S.card)
              = (ρ * (1 / ρ)) ^ S.card := by
                  simp [mul_pow]
          _ = 1 ^ S.card := by simp [hρ_ne]
          _ = 1 := by simp
      unfold c'
      calc
        (ρ ^ S.card) * ((1 / ρ) ^ S.card * c S)
            = ((ρ ^ S.card) * ((1 / ρ) ^ S.card)) * c S := by ring
        _ = 1 * c S := by rw [hmul]
        _ = c S := by simp
    classical
    unfold f
    congr 1
    funext x
    congr 1
    refine Finset.sum_congr rfl ?_
    intro S _
    simp [hterm S]

  have h_bonami :
      Cube.avg (ι := Fin n)
          (fun x : Cube.Ω (Fin n) =>
            (∑ S : Finset (Fin n), (ρ ^ S.card) * c' S * Cube.χ S x) ^ 4) ≤
        (∑ S : Finset (Fin n), (c' S) ^ 2) ^ 2 := by
    -- `Boolean.Cube.bonami_tensor_q4` is the q=4 tensor Bonami inequality.
    simpa using (Cube.bonami_tensor_q4 (ι := Fin n) ρ hρ c')

  -- Bound `∑ (c' S)^2` using the degree assumption `hd`.
  have h_sum_c' :
      (∑ S : Finset (Fin n), (c' S) ^ 2) ≤
        (1 / ρ) ^ (2 * d) * (∑ S : Finset (Fin n), (c S) ^ 2) := by
    classical
    -- Termwise comparison, using `c S = 0` for `|S| > d` and monotonicity of powers for `|S| ≤ d`.
    have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt (3 : ℝ) := by
      have := (Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ (3 : ℝ)))
      simp
    have hρ_pos : 0 < ρ := by
      have hsqrt3_pos : 0 < Real.sqrt (3 : ℝ) := by positivity
      simp [ρ]
    have hρ_le1 : ρ ≤ 1 := by
      have hsqrt3_pos : 0 < Real.sqrt (3 : ℝ) := by positivity
      have : (1 : ℝ) / Real.sqrt (3 : ℝ) ≤ 1 := by
        simpa using (div_le_one hsqrt3_pos).2 hsqrt3_ge1
      simpa [ρ] using this
    have hbase : 1 ≤ (1 / ρ) := one_le_one_div hρ_pos hρ_le1
    have hterm :
        ∀ S : Finset (Fin n),
          (c' S) ^ 2 ≤ (1 / ρ) ^ (2 * d) * (c S) ^ 2 := by
      intro S
      by_cases hSd : d < S.card
      · -- High-degree term vanishes.
        have hc0 : c S = 0 := hd S hSd
        simp [c', c, hc0]
      · -- Low-degree term: use `(1/ρ)^(2|S|) ≤ (1/ρ)^(2d)`.
        have hcard_le : S.card ≤ d := Nat.le_of_not_gt hSd
        have hpow_le : (1 / ρ) ^ (2 * S.card) ≤ (1 / ρ) ^ (2 * d) := by
          refine Bound.pow_le_pow_right_of_le_one_or_one_le (a := (1 / ρ))
            (m := (2 * d)) (n := (2 * S.card)) ?_
          exact Or.inl ⟨hbase, Nat.mul_le_mul_left 2 hcard_le⟩
        -- `(c' S)^2 = ((1/ρ)^{|S|} * c S)^2 = (1/ρ)^{2|S|} * (c S)^2`.
        have : (c' S) ^ 2 = (1 / ρ) ^ (2 * S.card) * (c S) ^ 2 := by
          simp [c', pow_two, pow_mul, mul_assoc, mul_left_comm, mul_comm]
        calc
          (c' S) ^ 2 = (1 / ρ) ^ (2 * S.card) * (c S) ^ 2 := this
          _ ≤ (1 / ρ) ^ (2 * d) * (c S) ^ 2 := by
                exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    have hsum :
        (∑ S : Finset (Fin n), (c' S) ^ 2) ≤
          ∑ S : Finset (Fin n), (1 / ρ) ^ (2 * d) * (c S) ^ 2 := by
      classical
      refine Finset.sum_le_sum ?_
      intro S _
      exact hterm S
    -- `∑ S, (1/ρ)^(2d) * (c S)^2 = (1/ρ)^(2d) * ∑ S, (c S)^2`.
    simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hsum

  -- Square the coefficient bound.
  have h_sum_sq :
      (∑ S : Finset (Fin n), (c' S) ^ 2) ^ 2 ≤
        ((1 / ρ) ^ (2 * d) * (∑ S : Finset (Fin n), (c S) ^ 2)) ^ 2 := by
    have ha : 0 ≤ (∑ S : Finset (Fin n), (c' S) ^ 2) := by
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hb : 0 ≤ (1 / ρ) ^ (2 * d) * (∑ S : Finset (Fin n), (c S) ^ 2) := by
      have : 0 ≤ (1 / ρ) ^ (2 * d) := by positivity
      have : 0 ≤ (∑ S : Finset (Fin n), (c S) ^ 2) :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact mul_nonneg (by positivity) this
    nlinarith [h_sum_c', ha, hb]

  -- Simplify the RHS square into `(1/ρ)^(4d) * (∑ c^2)^2`.
  have h_expand_sq :
      ((1 / ρ) ^ (2 * d) * (∑ S : Finset (Fin n), (c S) ^ 2)) ^ 2 =
        (1 / ρ) ^ (4 * d) * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 := by
    set a : ℝ := (1 / ρ) ^ (2 * d)
    set s : ℝ := ∑ S : Finset (Fin n), (c S) ^ 2
    calc
      (a * s) ^ 2 = a ^ 2 * s ^ 2 := by simp [pow_two, mul_assoc, mul_left_comm, mul_comm]
      _ = (1 / ρ) ^ (4 * d) * s ^ 2 := by
            have : a ^ 2 = (1 / ρ) ^ (4 * d) := by
              subst a
              have hmul : (2 * d) * 2 = 4 * d := by omega
              calc
                ((1 / ρ) ^ (2 * d)) ^ 2 = (1 / ρ) ^ ((2 * d) * 2) := by
                  simp [pow_mul]
                _ = (1 / ρ) ^ (4 * d) := by simp [hmul]
            simp [this]
      _ = (1 / ρ) ^ (4 * d) * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 := by
            simp [s]

  -- Convert the coefficient square into `‖f‖₂⁴` by Parseval.
  have h_parseval :
      (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 =
        (Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (f x) ^ 2)) ^ 2 := by
    simpa [f, pow_two] using (Cube.parseval_rhs_squared (ι := Fin n) (c := c))

  -- Identify `(1/ρ)^(4d)` with `9^d`.
  have h_const : (1 / ρ) ^ (4 * d) = fourthMomentConst d := by
    have hsqrt3_pos : 0 < Real.sqrt (3 : ℝ) := by positivity
    have hsqrt3_ne : (Real.sqrt (3 : ℝ)) ≠ 0 := hsqrt3_pos.ne'
    have h_inv : (1 / ρ) = Real.sqrt (3 : ℝ) := by
      simp [ρ]
    have hsq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := by
      simp [pow_two]
    have h4 : (Real.sqrt (3 : ℝ)) ^ 4 = 9 := by
      calc
        (Real.sqrt (3 : ℝ)) ^ 4 = ((Real.sqrt (3 : ℝ)) ^ 2) ^ 2 := by
          simpa using (pow_mul (Real.sqrt (3 : ℝ)) 2 2)
        _ = (3 : ℝ) ^ 2 := by simp [hsq]
        _ = 9 := by norm_num
    calc
      (1 / ρ) ^ (4 * d) = (Real.sqrt (3 : ℝ)) ^ (4 * d) := by simp [h_inv]
      _ = ((Real.sqrt (3 : ℝ)) ^ 4) ^ d := by simp [pow_mul]
      _ = (9 : ℝ) ^ d := by simp [h4]
      _ = fourthMomentConst d := by simp [fourthMomentConst]

  have h_main :
      Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (f x) ^ 4) ≤
        fourthMomentConst d *
          (Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (f x) ^ 2)) ^ 2 := by
    calc
      Cube.avg (ι := Fin n) (fun x => (f x) ^ 4)
          = Cube.avg (ι := Fin n)
              (fun x => (∑ S : Finset (Fin n), (ρ ^ S.card) * c' S * Cube.χ S x) ^ 4) := by
                simpa using h_lhs
      _ ≤ (∑ S : Finset (Fin n), (c' S) ^ 2) ^ 2 := h_bonami
      _ ≤ ((1 / ρ) ^ (2 * d) * (∑ S : Finset (Fin n), (c S) ^ 2)) ^ 2 := h_sum_sq
      _ = (1 / ρ) ^ (4 * d) * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 := by
            simpa using h_expand_sq
      _ = fourthMomentConst d * (Cube.avg (ι := Fin n) (fun x => (f x) ^ 2)) ^ 2 := by
            have hmul_parseval :
                fourthMomentConst d * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 =
                  fourthMomentConst d *
                    (Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (f x) ^ 2)) ^ 2 := by
              exact congrArg (fun t => fourthMomentConst d * t) h_parseval
            have hmul_const :
                (1 / ρ) ^ (4 * d) * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 =
                  fourthMomentConst d * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 := by
              exact congrArg (fun a => a * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2) h_const
            calc
              (1 / ρ) ^ (4 * d) * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 =
                  fourthMomentConst d * (∑ S : Finset (Fin n), (c S) ^ 2) ^ 2 := hmul_const
              _ = fourthMomentConst d *
                  (Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (f x) ^ 2)) ^ 2 := hmul_parseval

  -- `Boolean.Cube.avg (f^k) = Boolean.Cube.avg ((p.eval)^k)` for k = 2,4.
  have h4 :
      Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (f x) ^ 4) =
        Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (p.eval (fun i => Cube.sgn (x i))) ^ 4) := by
    simp [Cube.avg, hf_eval]
  have h2 :
      Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (f x) ^ 2) =
        Cube.avg (ι := Fin n) (fun x : Cube.Ω (Fin n) => (p.eval (fun i => Cube.sgn (x i))) ^ 2) := by
    simp [Cube.avg, hf_eval]
  simpa [h4, h2] using h_main

end Boolean
