import Invariance.MOO.Bernoulli
import Boolean.Hypercontractivity.LinearFourthMoment

/-!
# Sharp affine Bonami inequality for finite Rademacher series

This file proves the sharp Bonami inequality for an arbitrary affine linear Rademacher polynomial
`a + b ∑ᵢ cᵢ εᵢ`, with noise parameter `(q - 1)^(-1/2)`, by applying the Boolean Gross theorem.
It is the finite input for the case of the uniform distribution on `[-√3, √3]` in the
Bonami–Beckner theorem as stated by Mossel–O'Donnell–Oleszkiewicz (Section 3.2) and by Mossel
("Gaussian bounds for noise correlation of functions", Theorem 3.16).
-/

namespace Boolean.Cube

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Boolean noise operator preserves addition. -/
lemma Tρ_add (ρ : ℝ) (f g : Ω ι → ℝ) :
    Tρ ρ (fun x => f x + g x) =
      fun x => Tρ ρ f x + Tρ ρ g x := by
  have h := Tρ_sum (ι := ι) ρ (Finset.univ : Finset Bool)
    (fun b => if b then g else f)
  simpa [add_comm] using h

/-- The Boolean noise operator fixes constants. -/
lemma Tρ_const (ρ a : ℝ) :
    Tρ (ι := ι) ρ (fun _x => a) = fun _x => a := by
  have h := Tρ_const_mul (ι := ι) ρ a (fun _x => (1 : ℝ))
  have hone : Tρ (ι := ι) ρ (fun _x => (1 : ℝ)) = fun _x => 1 := by
    have hchi : (fun _x : Ω ι => (1 : ℝ)) = χ ∅ := by
      funext x
      simp [χ]
    rw [hchi, Tρ_on_χ]
    simp [χ]
  rw [hone] at h
  simpa using h

/-- The Boolean noise operator scales every linear Rademacher polynomial by
its noise parameter. -/
theorem Tρ_linearRademacher (ρ : ℝ) (c : ι → ℝ) :
    Tρ ρ (linearRademacher c) =
      fun x => ρ * linearRademacher c x := by
  unfold linearRademacher
  rw [Tρ_sum]
  ext x
  simp only [Tρ_const_mul]
  calc
    (∑ i : ι, c i * Tρ ρ (fun x => sgn (x i)) x) =
        ∑ i : ι, c i * (ρ * sgn (x i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      have hchi : (fun y : Ω ι => sgn (y i)) = χ {i} := by
        funext y
        simp [χ]
      rw [hchi, Tρ_on_χ]
      simp [χ]
    _ = ρ * ∑ i : ι, c i * sgn (x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Exact noise action on an affine linear Rademacher polynomial. -/
theorem Tρ_affine_linearRademacher (ρ a b : ℝ) (c : ι → ℝ) :
    Tρ ρ (fun x => a + b * linearRademacher c x) =
      fun x => a + ρ * b * linearRademacher c x := by
  rw [show (fun x => a + b * linearRademacher c x) =
    fun x => (fun _y => a) x + (fun y => b * linearRademacher c y) x by rfl]
  rw [Tρ_add, Tρ_const, Tρ_const_mul, Tρ_linearRademacher]
  ext x
  ring

end

end Boolean.Cube

namespace Invariance.MOO
section

noncomputable section

/-- The Boolean Gross time corresponding to `q` has the exact Bonami
exponent and noise parameter. -/
lemma cube_bonami_time_spec {q : ℝ} (hq : 2 < q) :
    let T := Real.log (Real.sqrt (q - 1))
    0 < T ∧ Boolean.Cube.grossQ T = q ∧
      Real.exp (-T) = (q - 1) ^ (-(1 / 2 : ℝ)) := by
  dsimp
  have hx1 : 1 < q - 1 := by linarith
  have hx0 : 0 < q - 1 := lt_trans zero_lt_one hx1
  have hsqrt1 : 1 < Real.sqrt (q - 1) := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
    exact hx1
  have hsqrt0 : 0 < Real.sqrt (q - 1) :=
    lt_trans zero_lt_one hsqrt1
  refine ⟨Real.log_pos hsqrt1, ?_, ?_⟩
  · rw [Boolean.Cube.grossQ]
    have hexp :
        Real.exp (2 * Real.log (Real.sqrt (q - 1))) =
          (Real.sqrt (q - 1)) ^ (2 : ℕ) := by
      rw [show 2 * Real.log (Real.sqrt (q - 1)) =
        Real.log (Real.sqrt (q - 1)) +
          Real.log (Real.sqrt (q - 1)) by ring,
        Real.exp_add, Real.exp_log hsqrt0]
      ring
    rw [hexp, Real.sq_sqrt hx0.le]
    ring
  · rw [Real.exp_neg, Real.exp_log hsqrt0]
    rw [Real.rpow_neg hx0.le]
    congr 1
    rw [Real.sqrt_eq_rpow]

/-- The sharp affine Bonami inequality for an arbitrary finite Rademacher
series. This is the finite tensor step used in the dyadic approximation
of the variance-one uniform law. -/
theorem linearRademacher_affine_bonami
    {n : ℕ} {q : ℝ} (hq : 2 < q) (a b : ℝ) (c : Fin n → ℝ) :
    (Boolean.Cube.avg (fun x : Boolean.Cube.Ω (Fin n) =>
      |a + (q - 1) ^ (-(1 / 2 : ℝ)) * b *
        Boolean.Cube.linearRademacher c x| ^ q)) ^ (1 / q) ≤
      (Boolean.Cube.avg (fun x : Boolean.Cube.Ω (Fin n) =>
        |a + b * Boolean.Cube.linearRademacher c x| ^ (2 : ℝ))) ^
          ((1 : ℝ) / 2) := by
  let T : ℝ := Real.log (Real.sqrt (q - 1))
  obtain ⟨hT, hqT, hetaT⟩ := cube_bonami_time_spec hq
  let f : Boolean.Cube.Ω (Fin n) → ℝ :=
    fun x => a + b * Boolean.Cube.linearRademacher c x
  have hgross := Boolean.Cube.cubeSemigroup_hypercontractive T hT.le f
  have hsemigroup :
      Boolean.Cube.cubeSemigroup (ι := Fin n) T f =
        fun x => a + (q - 1) ^ (-(1 / 2 : ℝ)) * b *
          Boolean.Cube.linearRademacher c x := by
    ext x
    rw [Boolean.Cube.cubeSemigroup_apply_eq_Tρ]
    rw [hetaT]
    simpa [f] using congrFun
      (Boolean.Cube.Tρ_affine_linearRademacher
        ((q - 1) ^ (-(1 / 2 : ℝ))) a b c) x
  rw [hsemigroup, hqT] at hgross
  simpa [one_div] using hgross

end

end
end Invariance.MOO
