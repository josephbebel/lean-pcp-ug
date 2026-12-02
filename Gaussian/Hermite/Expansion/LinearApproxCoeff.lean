import Gaussian.Hermite.Expansion.Parseval
open Finset

/-!
# Hermite coefficients of the linear approximation

For `f ∈ L²(γⁿ)` and `a ∈ ℝⁿ`, `linearApprox f a = f - ⟨x, a⟩ - 𝔼f` is `f` with its mean and a
linear part removed. Its Hermite coefficients are `0` at degree 0, `f̂(eᵢ) - aᵢ` at `eᵢ`, and
`f̂(α)` otherwise (`hermiteCoeff_linearApprox`). The file also proves linearity of
`hermiteCoeff` (sums, negation, differences, scalar multiples, finite sums) and computes the
coefficients of a linear form.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

lemma unitMultiIndex_injective (n : ℕ) : Function.Injective (unitMultiIndex (n := n)) := by
  intro i j hij
  by_cases hji : j = i
  · simp [hji]
  · have h := congrArg (fun f : Fin n → ℕ => f i) hij
    -- LHS is 1, RHS is 0 when `j ≠ i`.
    simp [unitMultiIndex, hji] at h

lemma hermiteCoeff_add
    (f g : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ)
    (hf : Integrable (fun x : Fin n → ℝ => f x * hermiteMulti (n := n) α x) μg)
    (hg : Integrable (fun x : Fin n → ℝ => g x * hermiteMulti (n := n) α x) μg) :
    hermiteCoeff (n := n) (fun x => f x + g x) α =
      hermiteCoeff (n := n) f α + hermiteCoeff (n := n) g α := by
  unfold hermiteCoeff
  simp [MeasureTheory.integral_add hf hg, div_eq_mul_inv, add_mul]

lemma hermiteCoeff_neg (f : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ) :
    hermiteCoeff (n := n) (fun x => -f x) α = -hermiteCoeff (n := n) f α := by
  unfold hermiteCoeff
  simp [MeasureTheory.integral_neg, neg_mul, div_eq_mul_inv]

lemma hermiteCoeff_sub
    (f g : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ)
    (hf : Integrable (fun x : Fin n → ℝ => f x * hermiteMulti (n := n) α x) μg)
    (hg : Integrable (fun x : Fin n → ℝ => g x * hermiteMulti (n := n) α x) μg) :
    hermiteCoeff (n := n) (fun x => f x - g x) α =
      hermiteCoeff (n := n) f α - hermiteCoeff (n := n) g α := by
  have hg' :
      Integrable (fun x : Fin n → ℝ => (-g x) * hermiteMulti (n := n) α x) μg := by
    have hAE :
        (fun x : Fin n → ℝ => (-g x) * hermiteMulti (n := n) α x) =ᵐ[μg]
          fun x => -(g x * hermiteMulti (n := n) α x) := by
      refine ae_of_all _ (fun x => by ring)
    exact (hg.neg.congr hAE.symm)
  have hadd := hermiteCoeff_add (n := n) f (fun x => -g x) α hf hg'
  simpa [sub_eq_add_neg, hermiteCoeff_neg (n := n) g α] using hadd

lemma hermiteCoeff_const_mul
    (c : ℝ) (f : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ) :
    hermiteCoeff (n := n) (fun x => c * f x) α = c * hermiteCoeff (n := n) f α := by
  unfold hermiteCoeff
  simp [mul_assoc, MeasureTheory.integral_const_mul, mul_div_assoc]

lemma hermiteCoeff_finset_sum
    {ι : Type*} (s : Finset ι) (F : ι → (Fin n → ℝ) → ℝ) (α : Fin n → ℕ)
    (hF : ∀ i ∈ s, Integrable (fun x : Fin n → ℝ => F i x * hermiteMulti (n := n) α x) μg) :
    hermiteCoeff (n := n) (fun x => ∑ i ∈ s, F i x) α =
      ∑ i ∈ s, hermiteCoeff (n := n) (F i) α := by
  classical
  unfold hermiteCoeff
  -- Pull the finite sum out of the integral, then divide.
  have hsum :
      (fun x : Fin n → ℝ => (∑ i ∈ s, F i x) * hermiteMulti (n := n) α x) =
        fun x => ∑ i ∈ s, (F i x * hermiteMulti (n := n) α x) := by
    funext x
    simp [Finset.sum_mul]
  have hint : ∀ i ∈ s, Integrable (fun x : Fin n → ℝ => F i x * hermiteMulti (n := n) α x) μg := hF
  simp [MeasureTheory.integral_finsetSum (μ := μg) s
      (f := fun i => fun x => F i x * hermiteMulti (n := n) α x) hint,
    div_eq_mul_inv, Finset.sum_mul]

lemma integrable_coord_mul_hermiteMulti (i : Fin n) (α : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => (x i) * hermiteMulti (n := n) α x) μg := by
  -- `x i` is a Hermite polynomial `hermiteMulti (unitMultiIndex i)`.
  have hx : (fun x : Fin n → ℝ => x i) = hermiteMulti (n := n) (unitMultiIndex (n := n) i) := by
    funext x
    unfold hermiteMulti unitMultiIndex
    classical
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      have : (if i = j then 1 else 0) = 0 := by simp [Ne.symm hji]
      simp [this, Polynomial.hermite_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hbase :
      Integrable (fun x : Fin n → ℝ =>
        hermiteMulti (n := n) (unitMultiIndex (n := n) i) x * hermiteMulti (n := n) α x) μg :=
    hermiteMulti_mul_integrable_gaussianPi (n := n) (unitMultiIndex (n := n) i) α
  have hAE :
      (fun x : Fin n → ℝ => (x i) * hermiteMulti (n := n) α x) =ᵐ[μg]
        fun x =>
          hermiteMulti (n := n) (unitMultiIndex (n := n) i) x * hermiteMulti (n := n) α x := by
    refine ae_of_all _ (fun x => ?_)
    have hx' : x i = hermiteMulti (n := n) (unitMultiIndex (n := n) i) x := by
      simpa using congrArg (fun f : (Fin n → ℝ) → ℝ => f x) hx
    simp [hx']
  exact hbase.congr hAE.symm

lemma integrable_linearForm_mul_hermiteMulti (a : Fin n → ℝ) (α : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ =>
      (∑ i : Fin n, x i * a i) * hermiteMulti (n := n) α x) μg := by
  -- Write as a finite sum of integrable terms.
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : Fin n → ℝ => (x i * a i) * hermiteMulti (n := n) α x) μg := by
    intro i hi
    have hbase := integrable_coord_mul_hermiteMulti (n := n) i α
    have hAE :
        (fun x : Fin n → ℝ => (x i * a i) * hermiteMulti (n := n) α x) =ᵐ[μg]
          fun x => (a i) * ((x i) * hermiteMulti (n := n) α x) := by
      refine ae_of_all _ (fun x => by ring)
    exact (hbase.const_mul (a i)).congr hAE.symm
  have hsum :
      (fun x : Fin n → ℝ =>
          (∑ i : Fin n, x i * a i) * hermiteMulti (n := n) α x) =
        fun x => ∑ i : Fin n, (x i * a i) * hermiteMulti (n := n) α x := by
    funext x
    simp [Finset.sum_mul]
  rw [hsum]
  exact MeasureTheory.integrable_finsetSum (s := (Finset.univ : Finset (Fin n))) hint

lemma hermiteCoeff_linearForm (a : Fin n → ℝ) (α : Fin n → ℕ) :
    hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) α =
      ∑ i : Fin n, a i * hermiteCoeff (n := n) (fun x => x i) α := by
  classical
  -- First, pull the sum out of the coefficient.
  have hsum :
      hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) α =
        ∑ i : Fin n, hermiteCoeff (n := n) (fun x : Fin n → ℝ => x i * a i) α := by
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun x : Fin n → ℝ => (x i * a i) * hermiteMulti (n := n) α x) μg := by
      intro i hi
      have hbase := integrable_coord_mul_hermiteMulti (n := n) i α
      have hAE :
          (fun x : Fin n → ℝ => (x i * a i) * hermiteMulti (n := n) α x) =ᵐ[μg]
            fun x => (a i) * ((x i) * hermiteMulti (n := n) α x) := by
        refine ae_of_all _ (fun x => by ring)
      exact (hbase.const_mul (a i)).congr hAE.symm
    simpa using
      (hermiteCoeff_finset_sum (n := n) (s := (Finset.univ : Finset (Fin n)))
        (F := fun i => fun x : Fin n → ℝ => x i * a i) (α := α) hint)
  -- Then pull out the scalars termwise.
  have hterm : ∀ i : Fin n,
      hermiteCoeff (n := n) (fun x : Fin n → ℝ => x i * a i) α =
        a i * hermiteCoeff (n := n) (fun x : Fin n → ℝ => x i) α := by
    intro i
    have : (fun x : Fin n → ℝ => x i * a i) = fun x => (a i) * (x i) := by
      funext x; ring
    simpa [this] using
      (hermiteCoeff_const_mul (n := n) (c := a i) (f := fun x : Fin n → ℝ => x i) (α := α))
  simp [hsum, hterm]

lemma hermiteCoeff_linearApprox_expand
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) (a : Fin n → ℝ) (α : Fin n → ℕ) :
    hermiteCoeff (n := n) (linearApprox (n := n) f a) α =
      hermiteCoeff (n := n) f α
        - hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) α
        - hermiteCoeff (n := n) (fun _ : Fin n → ℝ => expectedValue (n := n) f) α := by
  classical
  have hH_L2 : MemLp (fun x : Fin n → ℝ => hermiteMulti (n := n) α x) 2 μg :=
    hermiteMulti_memLp_two_gaussianPi (n := n) α
  have hfH_int : Integrable (fun x : Fin n → ℝ => f x * hermiteMulti (n := n) α x) μg :=
    MeasureTheory.MemLp.integrable_mul (hf := hf) (hg := hH_L2)
  have hlin_int := integrable_linearForm_mul_hermiteMulti (n := n) a α
  have hconst_int :
      Integrable (fun x : Fin n → ℝ =>
        expectedValue (n := n) f * hermiteMulti (n := n) α x) μg :=
    (hermiteMulti_integrable_gaussianPi (n := n) α).const_mul (expectedValue (n := n) f)
  have hfl :
      hermiteCoeff (n := n) (fun x => f x - ∑ i : Fin n, x i * a i) α =
        hermiteCoeff (n := n) f α -
          hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) α := by
    exact hermiteCoeff_sub (n := n) f (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) α hfH_int hlin_int
  have hfl_int :
      Integrable (fun x : Fin n → ℝ =>
        (f x - (∑ i : Fin n, x i * a i)) * hermiteMulti (n := n) α x) μg := by
    have hAE :
        (fun x : Fin n → ℝ =>
            (f x - (∑ i : Fin n, x i * a i)) * hermiteMulti (n := n) α x) =ᵐ[μg]
          fun x => (f x * hermiteMulti (n := n) α x) -
            ((∑ i : Fin n, x i * a i) * hermiteMulti (n := n) α x) := by
      refine ae_of_all _ (fun x => by ring)
    exact (hfH_int.sub hlin_int).congr hAE.symm
  have hflc :
      hermiteCoeff (n := n)
          (fun x => f x - ∑ i : Fin n, x i * a i - expectedValue (n := n) f) α =
        hermiteCoeff (n := n) (fun x => f x - ∑ i : Fin n, x i * a i) α -
          hermiteCoeff (n := n) (fun _ : Fin n → ℝ => expectedValue (n := n) f) α := by
    exact
      hermiteCoeff_sub (n := n) (fun x => f x - ∑ i : Fin n, x i * a i)
        (fun _ => expectedValue (n := n) f) α hfl_int hconst_int
  have hflc' :
      hermiteCoeff (n := n) (linearApprox (n := n) f a) α =
        hermiteCoeff (n := n) (fun x => f x - ∑ i : Fin n, x i * a i) α -
          hermiteCoeff (n := n) (fun _ : Fin n → ℝ => expectedValue (n := n) f) α := by
    change
      hermiteCoeff (n := n)
          (fun x => f x - ∑ i : Fin n, x i * a i - expectedValue (n := n) f) α =
        hermiteCoeff (n := n) (fun x => f x - ∑ i : Fin n, x i * a i) α -
          hermiteCoeff (n := n) (fun _ : Fin n → ℝ => expectedValue (n := n) f) α
    exact hflc
  calc
    hermiteCoeff (n := n) (linearApprox (n := n) f a) α
        =
        hermiteCoeff (n := n) (fun x => f x - ∑ i : Fin n, x i * a i) α -
          hermiteCoeff (n := n) (fun _ : Fin n → ℝ => expectedValue (n := n) f) α := hflc'
    _ =
        (hermiteCoeff (n := n) f α -
            hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) α) -
          hermiteCoeff (n := n) (fun _ : Fin n → ℝ => expectedValue (n := n) f) α := by
        simp [hfl]
    _ =
        hermiteCoeff (n := n) f α -
          hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) α -
          hermiteCoeff (n := n) (fun _ : Fin n → ℝ => expectedValue (n := n) f) α := by
        rfl

/-- The Hermite coefficients of `linearApprox f a = f - ⟨x, a⟩ - 𝔼f` for `f ∈ L²(γⁿ)`: `0` at
`α = 0`, `f̂(eᵢ) - aᵢ` at `α = eᵢ`, and `f̂(α)` for `|α| ≥ 2`. -/
lemma hermiteCoeff_linearApprox
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) (a : Fin n → ℝ) (α : Fin n → ℕ) :
    hermiteCoeff (n := n) (linearApprox (n := n) f a) α =
      if α = 0 then 0
      else if h : ∃ i : Fin n, α = unitMultiIndex (n := n) i then
        let i := Classical.choose h
        hermiteCoeff (n := n) f α - a i
      else
        hermiteCoeff (n := n) f α := by
  classical

  have hlin_coeff := hermiteCoeff_linearForm (n := n) a α

  -- Constant term coefficient is handled by `hermiteCoeff_const`.
  have hconst_coeff :
      hermiteCoeff (n := n) (fun _ : Fin n → ℝ => expectedValue (n := n) f) α =
        if α = 0 then expectedValue (n := n) f else 0 := by
    simp [hermiteCoeff_const]

  have h_expand := hermiteCoeff_linearApprox_expand (n := n) f hf a α

  by_cases hα0 : α = 0
  · subst hα0
    have hmean : hermiteCoeff (n := n) f 0 = expectedValue (n := n) f := by
      simp [hermiteCoeff, expectedValue, Gaussian.gaussianMean, _root_.gaussianMean,
        _root_.gaussianPi, hermiteMulti]
    -- `unitMultiIndex i ≠ 0`, so the linear part contributes nothing at `α = 0`.
    have hunit0 : ∀ i : Fin n, (0 : Fin n → ℕ) ≠ unitMultiIndex (n := n) i := by
      intro i hEq
      have : (0 : ℕ) = 1 := by
        have := congrArg (fun f : Fin n → ℕ => f i) hEq
        simp_all [unitMultiIndex]
      exact Nat.zero_ne_one this
    simp [h_expand, hlin_coeff, hconst_coeff, hermiteCoeff_coord, hmean, hunit0]
  · by_cases h1 : ∃ i : Fin n, α = unitMultiIndex (n := n) i
    · let i := Classical.choose h1
      have hi : α = unitMultiIndex (n := n) i := Classical.choose_spec h1
      -- Evaluate the linear coefficient at the chosen `i`.
      have hlin_val :
          hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ j : Fin n, x j * a j) α = a i := by
        -- Only `j = i` contributes.
        have hinj := unitMultiIndex_injective n
        have hlin_coeff' :
            hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ j : Fin n, x j * a j)
                (unitMultiIndex (n := n) i) =
              ∑ j : Fin n, a j * hermiteCoeff (n := n) (fun x => x j) (unitMultiIndex (n := n) i) := by
          simpa [hi] using hlin_coeff
        simpa [hi] using (calc
          hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ j : Fin n, x j * a j) α
              =
              ∑ j : Fin n, a j * hermiteCoeff (n := n) (fun x => x j) (unitMultiIndex (n := n) i) := by
                simpa [hi] using hlin_coeff'
          _ = ∑ j : Fin n, (if j = i then a j else 0) := by
                classical
                simp [hermiteCoeff_coord, hinj.eq_iff, eq_comm, mul_ite]
          _ = a i := by
                classical
                exact
                  (Fintype.sum_ite_eq' (ι := Fin n) (i := i) (f := fun j : Fin n => a j)))
      simp [hα0, h1, h_expand, hlin_val, hconst_coeff, i]
    · -- No degree-1 index: the linear coefficient is 0.
      have hlin_val :
          hermiteCoeff (n := n) (fun x : Fin n → ℝ => ∑ j : Fin n, x j * a j) α = 0 := by
        have hterm : ∀ i : Fin n, hermiteCoeff (n := n) (fun x => x i) α = 0 := by
          intro i
          have : α ≠ unitMultiIndex (n := n) i := by
            intro hEq
            exact h1 ⟨i, hEq⟩
          simp [hermiteCoeff_coord, this]
        simp [hlin_coeff, hterm]
      simp [hα0, h1, h_expand, hlin_val, hconst_coeff]

end
end Hermite
end Gaussian
