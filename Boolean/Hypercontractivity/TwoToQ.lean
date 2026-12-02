import Boolean.Fourier.Basic
import Boolean.Fourier.NoiseDiagonalization
import Boolean.Hypercontractivity.Bonami
import Boolean.Hypercontractivity.BonamiBeckner
import Boolean.Hypercontractivity.ConcaveJensen
import Boolean.Noise.ConditionalExpectation
import ForMathlib.Data.Real.CastOneCompat
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# The `(2, 1+ρ²)` Bonami–Beckner inequality: one-bit and fiber forms

The `(2, q)`-hypercontractivity for `q = 1 + ρ²`,
  `‖T_ρ f‖_2 ≤ ‖f‖_{1+ρ²}`,
which is dual to the form `‖T_ρ f‖_{1+ρ⁻²} ≤ ‖f‖_2` (the `2 → 4` inequality when `3ρ² = 1`).

The one-bit inequality `one_bit_2_q_ineq` is a corollary of `Boolean.Cube.bonami_beckner` on
`Fin 1`. The file also proves its fiber form `fiber_2_q_ineq` and the single-coordinate `L²`
contraction `avg_lift_2_q`; the full-cube theorem `bonami_beckner_2_q` restates
`Boolean.Cube.bonami_beckner` (`Boolean.Hypercontractivity.BonamiBeckner`).
-/

namespace Boolean.Cube

open scoped BigOperators
open Classical Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## One-Bit Inequality for (2, q)-Hypercontractivity

For a single Rademacher variable t ∈ {±1} and q = 1 + ρ²:
  𝔼_t[(a + ρtb)²] ≤ (𝔼_t[|a + tb|^q])^{2/q}

This is equivalent to:
  (a² + ρ²b²) ≤ ((|a+b|^q + |a-b|^q)/2)^{2/q}
-/

/-- The Rademacher average of (a + ρtb)² equals a² + ρ²b². -/
lemma rademacher_sq_avg (a b ρ : ℝ) :
    ((a + ρ * 1 * b)^2 + (a + ρ * (-1) * b)^2) / 2 = a^2 + ρ^2 * b^2 := by
  ring

/-- The Rademacher average of |a + tb|^q. -/
noncomputable def rademacherLqAvg (q : ℝ) (a b : ℝ) : ℝ :=
  (|a + b|^q + |a - b|^q) / 2

/-- **One-bit (2, q) inequality**: for `0 ≤ ρ ≤ 1` and `q = 1 + ρ²`,
    `a² + ρ²b² ≤ (rademacherLqAvg q a b)^{2/q}`, that is,
    (a² + ρ²b²) ≤ ((|a+b|^{1+ρ²} + |a-b|^{1+ρ²})/2)^{2/(1+ρ²)}

    **Boundary cases:**
    - ρ = 0: LHS = a², RHS = ((|a+b| + |a-b|)/2)² ≥ |a|² = a².
    - ρ = 1: LHS = a² + b², RHS = ((|a+b|² + |a-b|²)/2)^1 = a² + b². Equality holds.

    The proof applies the full-cube Bonami–Beckner inequality `bonami_beckner` to the
    one-dimensional cube `Ω (Fin 1)` with `f = a + b χ`.

    Reference: Bonami (1970), Beckner (1975) -/
lemma one_bit_2_q_ineq (ρ : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1) (a b : ℝ) :
    a^2 + ρ^2 * b^2 ≤ (rademacherLqAvg (1 + ρ^2) a b) ^ (2 / (1 + ρ^2)) := by
  classical
  let i : Fin 1 := 0
  let f : Ω (Fin 1) → ℝ :=
    fun x => a * χ (∅ : Finset (Fin 1)) x + b * χ ({i} : Finset (Fin 1)) x

  -- On the one-dimensional cube, averaging is just the `{x, flip x}` average.
  have avg_eq_flip (g : Ω (Fin 1) → ℝ) (x : Ω (Fin 1)) :
      avg g = (g x + g (flipAt i x)) / 2 := by
    -- `C_univ` is constant with value `avg`.
    have huniv : (Finset.univ : Finset (Fin 1)) = ({i} : Finset (Fin 1)) := by
      ext j
      fin_cases j
      simp only [univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.zero_eta, mem_singleton, i]
    have hconst := congrFun (C_univ_const (ι := Fin 1) (f := g)) x
    -- rewrite `C_S univ` as `C₁ i` (since `univ = {i}` for `Fin 1`)
    have hCi : C_S ({i} : Finset (Fin 1)) g = C₁ i g := by
      have := C_insert (ι := Fin 1) (S := (∅ : Finset (Fin 1))) (i := i) (by simp) g
      simpa [C_S_empty] using this
    rw [huniv] at hconst
    rw [hCi] at hconst
    simpa [C₁_def, flipAt, eq_comm, add_comm, add_left_comm, add_assoc] using hconst

  let x0 : Ω (Fin 1) := fun _ => false
  have hx0_flip : flipAt i x0 = (fun _ : Fin 1 => true) := by
    ext j
    fin_cases j
    simp only [flipAt, Fin.isValue, Bool.not_false, Fin.zero_eta, Function.update_self, x0, i]

  -- Apply the full cube Bonami–Beckner for `ι := Fin 1`.
  have hbb :=
    Cube.bonami_beckner (ι := Fin 1) (ρ := ρ) hρ_nonneg hρ_le (f := f)

  -- Compute the left-hand side.
  have hL :
      ip (Tρ (ι := Fin 1) ρ f) (Tρ (ι := Fin 1) ρ f) = a ^ 2 + ρ ^ 2 * b ^ 2 := by
    -- First rewrite `Tρ` on `f` using diagonalization on characters.
    have hTρf :
        Tρ (ι := Fin 1) ρ f
          = fun x => a * χ (∅ : Finset (Fin 1)) x + b * (ρ * χ ({i} : Finset (Fin 1)) x) := by
      -- write `f` as a 2-term sum and use `Tρ_sum`
      let term : Bool → Ω (Fin 1) → ℝ :=
        fun t =>
          if t then (fun x => b * χ ({i} : Finset (Fin 1)) x) else (fun x => a * χ (∅ : Finset (Fin 1)) x)
      have hf : (fun x => ∑ t : Bool, term t x) = f := by
        funext x
        simp only [Fintype.univ_bool, chi_empty, mul_one, mem_singleton, Bool.true_eq_false,
          not_false_eq_true, sum_insert, ↓reduceIte, sum_singleton, Bool.false_eq_true, add_comm,
          term, f]
      have hTsum :
          Tρ (ι := Fin 1) ρ (fun x => ∑ t : Bool, term t x)
            = (fun x => ∑ t : Bool, Tρ (ι := Fin 1) ρ (term t) x) := by
        simpa using (Tρ_sum (ι := Fin 1) ρ (Finset.univ : Finset Bool) (fun t => term t))
      -- compute the two terms using `Tρ_on_χ`
      have hT0 :
          Tρ (ι := Fin 1) ρ (fun x => a * χ (∅ : Finset (Fin 1)) x)
            = (fun x => a * χ (∅ : Finset (Fin 1)) x) := by
        -- `Tρ` fixes constants (characters of the empty set).
        rw [Tρ_const_mul (ι := Fin 1) (ρ := ρ) (c := a) (f := χ (∅ : Finset (Fin 1)))]
        funext x
        rw [Tρ_on_χ (ι := Fin 1) (ρ := ρ) (A := (∅ : Finset (Fin 1)))]
        simp only [card_empty, pow_zero, chi_empty, mul_one]
      have hT1 :
          Tρ (ι := Fin 1) ρ (fun x => b * χ ({i} : Finset (Fin 1)) x)
            = (fun x => b * (ρ * χ ({i} : Finset (Fin 1)) x)) := by
        -- `Tρ` scales the degree-1 character by `ρ`.
        rw [Tρ_const_mul (ι := Fin 1) (ρ := ρ) (c := b) (f := χ ({i} : Finset (Fin 1)))]
        funext x
        rw [Tρ_on_χ (ι := Fin 1) (ρ := ρ) (A := ({i} : Finset (Fin 1)))]
        simp only [card_singleton, pow_one, mul_left_comm]
      ext x
      have hx :
          Tρ (ι := Fin 1) ρ f x = (∑ t : Bool, Tρ (ι := Fin 1) ρ (term t) x) := by
        have hTsum' :
            Tρ (ι := Fin 1) ρ f = (fun x => ∑ t : Bool, Tρ (ι := Fin 1) ρ (term t) x) := by
          calc
            Tρ (ι := Fin 1) ρ f
                = Tρ (ι := Fin 1) ρ (fun x => ∑ t : Bool, term t x) := by
                    simpa using (congrArg (Tρ (ι := Fin 1) ρ) hf).symm
            _ = (fun x => ∑ t : Bool, Tρ (ι := Fin 1) ρ (term t) x) := hTsum
        simpa using congrFun hTsum' x
      have hterm0 : Tρ (ι := Fin 1) ρ (term false) x = a * χ (∅ : Finset (Fin 1)) x := by
        simpa [term] using congrArg (fun h => h x) hT0
      have hterm1 : Tρ (ι := Fin 1) ρ (term true) x = b * (ρ * χ ({i} : Finset (Fin 1)) x) := by
        simpa [term] using congrArg (fun h => h x) hT1
      simp only [hx, Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
        sum_insert, hterm1, sum_singleton, hterm0, chi_empty, mul_one, add_comm]
    -- `ip` as a two-point average
    unfold ip
    have havg :
        avg (fun x => (Tρ (ι := Fin 1) ρ f x) * (Tρ (ι := Fin 1) ρ f x))
          = ((a + ρ * 1 * b) ^ 2 + (a + ρ * (-1) * b) ^ 2) / 2 := by
      let x1 : Ω (Fin 1) := fun _ => true
      have hx0_update : Function.update x0 i (!x0 i) = x1 := by
        ext j
        fin_cases j
        simp [x0, x1, i]
      have hflip :=
        avg_eq_flip (fun x => (Tρ (ι := Fin 1) ρ f x) * (Tρ (ι := Fin 1) ρ f x)) x0
      have hflip' :
          avg (fun x => Tρ (ι := Fin 1) ρ f x * Tρ (ι := Fin 1) ρ f x)
            = (Tρ (ι := Fin 1) ρ f x0 * Tρ (ι := Fin 1) ρ f x0
                + Tρ (ι := Fin 1) ρ f x1 * Tρ (ι := Fin 1) ρ f x1) / 2 := by
        simpa [flipAt, hx0_update] using hflip
      have hx0 : Tρ (ι := Fin 1) ρ f x0 = a + ρ * 1 * b := by
        -- `χ ∅ x0 = 1`, `χ {i} x0 = 1`.
        simp only [hTρf, χ, sgn, Bool.false_eq_true, ↓reduceIte, prod_const_one, mul_one,
          Fin.isValue, mul_comm, x0, i]
      have hx1 : Tρ (ι := Fin 1) ρ f x1 = a + ρ * (-1) * b := by
        -- `χ ∅ x1 = 1`, `χ {i} x1 = -1`.
        simp only [hTρf, χ, sgn, ↓reduceIte, prod_const, card_empty, pow_zero, mul_one, Fin.isValue,
          card_singleton, pow_one, mul_neg, mul_comm, x1, i]
      simp only [hflip', hx0, mul_one, hx1, mul_neg, neg_mul, pow_two]
    calc
      avg (fun x => Tρ (ι := Fin 1) ρ f x * Tρ (ι := Fin 1) ρ f x)
          = ((a + ρ * 1 * b) ^ 2 + (a + ρ * (-1) * b) ^ 2) / 2 := havg
      _ = a ^ 2 + ρ ^ 2 * b ^ 2 := by
          simpa [pow_two] using (rademacher_sq_avg a b ρ)

  -- Compute the right-hand side average as the Rademacher `L^q` average.
  have hR :
      avg (fun x : Ω (Fin 1) => |f x| ^ (1 + ρ ^ 2))
        = rademacherLqAvg (1 + ρ ^ 2) a b := by
    let x1 : Ω (Fin 1) := fun _ => true
    have hx0_update : Function.update x0 i (!x0 i) = x1 := by
      ext j
      fin_cases j
      simp [x0, x1, i]
    have hflip := avg_eq_flip (fun x => |f x| ^ (1 + ρ ^ 2)) x0
    have hflip' :
        avg (fun x : Ω (Fin 1) => |f x| ^ (1 + ρ ^ 2))
          = (|f x0| ^ (1 + ρ ^ 2) + |f x1| ^ (1 + ρ ^ 2)) / 2 := by
      simpa [flipAt, hx0_update] using hflip
    have hf0 : f x0 = a + b := by
      simp only [χ, sgn, prod_empty, mul_one, Fin.isValue, prod_singleton, mul_ite, mul_neg,
        Bool.false_eq_true, ↓reduceIte, f, i, x0]
    have hf1 : f x1 = a - b := by
      simp only [χ, sgn, prod_empty, mul_one, Fin.isValue, prod_singleton, mul_ite, mul_neg,
        ↓reduceIte, sub_eq_add_neg, f, i, x1]
    -- expand at the two points (`a ± b`)
    simp only [hflip', hf0, hf1, sub_eq_add_neg, rademacherLqAvg]

  have hbb' :
      a ^ 2 + ρ ^ 2 * b ^ 2
        ≤ (rademacherLqAvg (1 + ρ ^ 2) a b) ^ (2 / (1 + ρ ^ 2)) := by
    simpa [hL, hR] using hbb
  simpa [pow_two] using hbb'

/-! ## Fiber form of the one-bit inequality

For `f = A + χ_{i} B` with `A, B` independent of coordinate `i` (the even–odd decomposition of
`Boolean.Hypercontractivity.Bonami`), the one-bit inequality holds on every fiber of
coordinate `i`.
-/

omit [Fintype ι] in
/-- For `A, B` independent of coordinate `i` (fixed by `C₁ i`), the fiber average of
`(A + ρ χ_{i} B)²` is `A² + ρ² B²`, pointwise. -/
lemma fiber_L2_after_noise (i : ι) (ρ : ℝ) (A B : Ω ι → ℝ)
    (hA : C₁ i A = A) (hB : C₁ i B = B) (x : Ω ι) :
    C₁ i (fun y => (A y + ρ * χ ({i} : Finset ι) y * B y)^2) x =
    A x^2 + ρ^2 * B x^2 := by
  unfold C₁ flipAt
  have A_inv : A x = A (Function.update x i (!x i)) := by
    have := congrFun hA x
    unfold C₁ flipAt at this
    linarith
  have B_inv : B x = B (Function.update x i (!x i)) := by
    have := congrFun hB x
    unfold C₁ flipAt at this
    linarith
  have h1 : χ ({i} : Finset ι) x = sgn (x i) := by simp [χ, Finset.prod_singleton]
  have h2 : χ ({i} : Finset ι) (Function.update x i (!x i)) = sgn (!x i) := by
    simp [χ, Finset.prod_singleton, Function.update_self]
  have sgn_neg : sgn (!x i) = -sgn (x i) := sgn_not (x i)
  -- expand `C₁` as the average of `x` and its flip at `i`
  simp only [h1, h2, A_inv, B_inv, sgn_neg]
  -- case split on the bit `x i`
  cases hxi : x i <;> simp [sgn] <;> ring

omit [Fintype ι] in
/-- Fiber form of the one-bit `(2, q)` inequality, `q = 1 + ρ²`: for `A, B` independent of
coordinate `i`, `C₁ i ((A + ρχ_{i}B)²) ≤ (C₁ i |A + χ_{i}B|^q)^{2/q}` pointwise. -/
lemma fiber_2_q_ineq (i : ι) (ρ : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    (A B : Ω ι → ℝ) (hA : C₁ i A = A) (hB : C₁ i B = B) (x : Ω ι) :
    C₁ i (fun y => (A y + ρ * χ ({i} : Finset ι) y * B y)^2) x ≤
    (C₁ i (fun y => |A y + χ ({i} : Finset ι) y * B y| ^ (1 + ρ^2)) x) ^ (2 / (1 + ρ^2)) := by
  rw [fiber_L2_after_noise i ρ A B hA hB x]
  -- Apply one-bit inequality to A x and B x
  have h := one_bit_2_q_ineq ρ hρ_nonneg hρ_le (A x) (B x)
  have A_inv : A x = A (Function.update x i (!x i)) := by
    have := congrFun hA x
    unfold C₁ flipAt at this
    linarith
  have B_inv : B x = B (Function.update x i (!x i)) := by
    have := congrFun hB x
    unfold C₁ flipAt at this
    linarith
  have h1 : χ ({i} : Finset ι) x = sgn (x i) := by simp [χ, Finset.prod_singleton]
  have h2 : χ ({i} : Finset ι) (Function.update x i (!x i)) = sgn (!x i) := by
    simp [χ, Finset.prod_singleton, Function.update_self]
  have sgn_neg : sgn (!x i) = -sgn (x i) := sgn_not (x i)
  -- The fiber average equals the Rademacher average
  have fiber_eq_rademacher :
      C₁ i (fun y => |A y + χ ({i} : Finset ι) y * B y| ^ (1 + ρ^2)) x =
      rademacherLqAvg (1 + ρ^2) (A x) (B x) := by
    unfold C₁ flipAt rademacherLqAvg
    simp only [h1, h2, A_inv, B_inv, sgn_neg]
    cases hxi : x i <;> simp [sgn] <;> ring_nf
  rw [fiber_eq_rademacher]
  exact h

/-! ## Single-coordinate `L²` contraction -/

/-- Single-coordinate noise is an `L²` contraction on averages. -/
lemma avg_lift_2_q (i : ι) (ρ : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    (f : Ω ι → ℝ) :
    avg (fun x => (Tρ_coord ρ i f x)^2) ≤ avg (fun x => (f x)^2) := by
  classical
  have hρ_abs : |ρ| ≤ 1 := by
    refine abs_le.mpr ?_
    constructor
    · nlinarith [hρ_nonneg]
    · exact hρ_le
  have ptw := Tρ_coord_sq_le_C₁ρ (ι := ι) ρ hρ_abs i f
  have hsum : ∑ x : Ω ι, (Tρ_coord ρ i f x)^2
      ≤ ∑ x : Ω ι, C₁ρ ρ i (fun y => (f y)^2) x :=
    Finset.sum_le_sum (fun x _ => ptw x)
  have hcard_pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hmul :=
    mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr (le_of_lt hcard_pos))
  have havg :
      avg (fun x => (Tρ_coord ρ i f x)^2)
        ≤ avg (C₁ρ ρ i (fun y => (f y)^2)) := by
    simpa [avg] using hmul
  simpa [C₁ρ_avg_preserve] using havg

/-! ## Main Theorem -/

/-- **Bonami–Beckner `(2, 1+ρ²)`-hypercontractivity**: `‖T_ρ f‖_2² ≤ ‖f‖_{1+ρ²}²` for
`0 ≤ ρ ≤ 1`, i.e. `⟪T_ρ f, T_ρ f⟫ ≤ (avg |f|^{1+ρ²})^{2/(1+ρ²)}`. This restates
`Boolean.Cube.bonami_beckner`. -/
theorem bonami_beckner_2_q (ρ : ℝ) (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1) (f : Ω ι → ℝ) :
    ip (Tρ ρ f) (Tρ ρ f) ≤ (avg (fun x => |f x| ^ (1 + ρ^2))) ^ (2 / (1 + ρ^2)) := by
  simpa using (Cube.bonami_beckner (ι := ι) (ρ := ρ) hρ_nonneg hρ_le f)

end Boolean.Cube
