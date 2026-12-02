import Boolean.Fourier.Basis

/-!
# Noise operator, variance and influence on the uniform cube

The spectrally defined noise operator `Tρ_spec` and its `L²` contraction, mean, variance,
spectral influences `Infl` and total influence `InflTot` with their Fourier formulas, noise
stability, and the Poincaré inequality `var f ≤ InflTot f`.
-/

namespace Boolean.Cube
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The noise operator `T_ρ` defined spectrally: `(T_ρ f)^(S) = ρ^|S| · f̂(S)`.
Equivalently, `T_ρ f(x) = ∑_S ρ^|S| · f̂(S) · χ_S(x)`. -/
noncomputable def Tρ_spec (ρ : ℝ) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => ∑ S : Finset ι, (ρ ^ (S.card : ℕ)) * fhat f S * χ S x

/-- **L² contraction identity**: `⟪T_ρ f, T_ρ f⟫ = ∑_S ρ^{2|S|} · (f̂(S))²`.
Combined with Parseval, this implies `‖T_ρ f‖₂ ≤ ‖f‖₂` when `|ρ| ≤ 1`. -/
theorem l2_contraction (ρ : ℝ) (f : Ω ι → ℝ) :
  ip (Tρ_spec ρ f) (Tρ_spec ρ f)
    = ∑ S : Finset ι, (ρ ^ (2 * S.card)) * (fhat f S)^2 := by
  classical
  unfold ip avg Tρ_spec
  have hpoint :
      (fun x =>
        (∑ S : Finset ι, (ρ ^ (S.card : ℕ)) * fhat f S * χ S x) *
        (∑ T : Finset ι, (ρ ^ (T.card : ℕ)) * fhat f T * χ T x))
      =
      (fun x =>
        ∑ S : Finset ι, ∑ T : Finset ι,
            (ρ ^ (S.card : ℕ)) * (ρ ^ (T.card : ℕ))
          * (fhat f S) * (fhat f T) * (χ S x * χ T x)) := by
    funext x
    -- `(∑S aS) * (∑T aT) = ∑S ∑T aS*aT`
    simp [Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm]
  -- `avg` of a constant multiple pulls out the constant
  have avg_smul (c : ℝ) (g : Ω ι → ℝ) : avg (fun x => c * g x) = c * avg g := by
    have h := avg_linear c g (fun _ => 0)
    have : avg (fun _ : Ω ι => (0 : ℝ)) = 0 := by simp [avg]
    simp [this] at h
    exact h
  -- use orthonormality to collapse the double sum
  have hip :
      ∀ S T : Finset ι,
        avg (fun x => χ S x * χ T x) = if S = T then 1 else 0 := by
    intro S T
    -- by definition, `avg (χ_S * χ_T) = ip (χ_S) (χ_T)`
    simpa [ip] using chi_orthonormal (S := S) (T := T)
  -- finish: only diagonal terms survive with eigenvalue squared
  have collapse :
      ∑ S : Finset ι, ∑ T : Finset ι,
          (ρ ^ (S.card : ℕ)) * (ρ ^ (T.card : ℕ)) * (fhat f S) * (fhat f T)
        * (if S = T then 1 else 0)
        =
      ∑ S : Finset ι, (ρ ^ (S.card : ℕ)) * (ρ ^ (S.card : ℕ)) * (fhat f S) * (fhat f S) := by
    refine Finset.sum_congr rfl ?_
    intro S _
    simp [Finset.sum_ite_eq, Finset.mem_univ, mul_left_comm, mul_comm]
  -- put the pieces together and tidy exponents
  have pow_tidy :
      ∀ S : Finset ι, (ρ ^ (S.card : ℕ)) * (ρ ^ (S.card : ℕ))
                      = ρ ^ (2 * S.card) := by
    intro S
    rw [← pow_add]
    congr 1
    ring
  calc
    (1 : ℝ) / Fintype.card (Ω ι)
        * ∑ x : Ω ι,
            (∑ S, (ρ ^ (S.card : ℕ)) * fhat f S * χ S x)
            * (∑ T, (ρ ^ (T.card : ℕ)) * fhat f T * χ T x)
        =
      (1 : ℝ) / Fintype.card (Ω ι)
        * ∑ x, ∑ S, ∑ T,
            (ρ ^ (S.card : ℕ)) * (ρ ^ (T.card : ℕ))
          * (fhat f S) * (fhat f T) * (χ S x * χ T x) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro x _
          have : (fun x => (∑ S, ρ ^ S.card * fhat f S * χ S x) * ∑ T, ρ ^ T.card * fhat f T * χ T x) x
               = (fun x => ∑ S, ∑ T, ρ ^ S.card * ρ ^ T.card * fhat f S * fhat f T * (χ S x * χ T x)) x := by
            exact congrFun hpoint x
          exact this
    _ =
      ∑ S, ∑ T,
        (ρ ^ (S.card : ℕ)) * (ρ ^ (T.card : ℕ)) * (fhat f S) * (fhat f T)
      * (avg (fun x => χ S x * χ T x)) := by
          simp only [avg, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro T _
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ =
      ∑ S, ∑ T,
        (ρ ^ (S.card : ℕ)) * (ρ ^ (T.card : ℕ)) * (fhat f S) * (fhat f T)
      * (if S = T then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro S _
          refine Finset.sum_congr rfl ?_
          intro T _
          rw [hip]
    _ =
      ∑ S, (ρ ^ (S.card : ℕ)) * (ρ ^ (S.card : ℕ)) * (fhat f S) * (fhat f S) := collapse
    _ =
      ∑ S, (ρ ^ (2 * S.card)) * (fhat f S)^2 := by
          refine Finset.sum_congr rfl ?_
          intro S _
          rw [pow_tidy, sq]
          ring


lemma l2_contraction_le (ρ : ℝ) (hρ : |ρ| ≤ 1) (f : Ω ι → ℝ) :
  ip (Tρ_spec ρ f) (Tρ_spec ρ f) ≤ ip f f := by
  rw [l2_contraction ρ f]
  have : ∀ S : Finset ι, ρ ^ (2 * S.card) * (fhat f S)^2 ≤ (fhat f S)^2 := by
    intro S
    by_cases h : fhat f S = 0
    · simp [h]
    · have hrho_sq : |ρ| ^ 2 ≤ 1 := by
        have h1 : 0 ≤ |ρ| := abs_nonneg ρ
        have h2 : |ρ| ≤ 1 := hρ
        nlinarith [sq_nonneg ρ, sq_nonneg (|ρ| - 1)]
      have hrho_pow : |ρ| ^ (2 * S.card) ≤ 1 := by
        calc |ρ| ^ (2 * S.card) = (|ρ| ^ 2) ^ S.card := by ring_nf
          _ ≤ 1 := by {
            induction S.card with
            | zero => norm_num
            | succ n ih =>
              calc (|ρ| ^ 2) ^ (n + 1) = |ρ| ^ 2 * (|ρ| ^ 2) ^ n := by ring
                _ ≤ 1 * (|ρ| ^ 2) ^ n := by apply mul_le_mul_of_nonneg_right hrho_sq; apply pow_nonneg; exact sq_nonneg _
                _ = (|ρ| ^ 2) ^ n := by ring
                _ ≤ 1 := ih
          }
      calc ρ ^ (2 * S.card) * (fhat f S)^2
          ≤ |ρ| ^ (2 * S.card) * (fhat f S)^2 := by {
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact le_trans (le_abs_self _) (abs_pow ρ (2 * S.card) ▸ le_refl _)
          }
        _ ≤ 1 * (fhat f S)^2 := mul_le_mul_of_nonneg_right hrho_pow (sq_nonneg _)
        _ = (fhat f S)^2 := one_mul _
  calc ∑ S : Finset ι, ρ ^ (2 * S.card) * (fhat f S)^2
      ≤ ∑ S : Finset ι, (fhat f S)^2 := by {
        apply Finset.sum_le_sum
        intro S _
        exact this S
      }
    _ = ip f f := parseval_coeffs f

end Boolean.Cube

namespace Boolean.Cube
open scoped BigOperators
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma chi_empty (x : Ω ι) : χ (∅ : Finset ι) x = 1 := by
  simp [χ]

@[simp] lemma fhat_empty (f : Ω ι → ℝ) : fhat f (∅ : Finset ι) = avg f := by
  simp [fhat, ip, avg, χ]

/-- The mean of `f` over the Boolean cube: `𝔼[f]`. -/
noncomputable def mean (f : Ω ι → ℝ) : ℝ := avg f

/-- The variance of `f` over the Boolean cube: `Var(f) = 𝔼[f²] - (𝔼[f])²`. -/
noncomputable def var  (f : Ω ι → ℝ) : ℝ := ip f f - (avg f)^2

/-- The spectral influence of coordinate `i` on function `f`:
`Inf_i(f) = ∑_{S ∋ i} (f̂(S))²`, measuring how much `f` depends on the `i`-th coordinate. -/
noncomputable def Infl (i : ι) (f : Ω ι → ℝ) : ℝ :=
  ∑ S : Finset ι, (if i ∈ S then (fhat f S)^2 else 0)

/-- The total influence of `f`: `I(f) = ∑_i Inf_i(f) = ∑_S |S| · (f̂(S))²`. -/
noncomputable def InflTot (f : Ω ι → ℝ) : ℝ := ∑ i : ι, Infl i f

/-- **Variance decomposition**: `Var(f) = ∑_{S ≠ ∅} (f̂(S))²`.
The variance equals the sum of squared non-constant Fourier coefficients. -/
lemma var_fourier (f : Ω ι → ℝ) :
  var f = ∑ S ∈ (Finset.univ.erase (∅ : Finset ι)), (fhat f S)^2 := by
  classical
  have hparse := parseval_coeffs f
  have hsplit :
      ∑ S : Finset ι, (fhat f S)^2
        = (fhat f (∅ : Finset ι))^2
          + ∑ S ∈ (Finset.univ.erase (∅ : Finset ι)), (fhat f S)^2 := by
    simp [Finset.mem_univ]
  have := congrArg (fun t => t - (fhat f (∅ : Finset ι))^2) hsplit
  have h1 : ip f f = ∑ S : Finset ι, (fhat f S)^2 := by
    simpa [fhat] using hparse.symm
  have hmean : (fhat f (∅ : Finset ι)) = avg f := fhat_empty f
  -- rewrite `var` using parseval and cancel the empty-set term
  have :
      var f = (∑ S : Finset ι, (fhat f S)^2) - (fhat f (∅ : Finset ι))^2 := by
    rw [var, h1, hmean]
  rw [this, hsplit]
  ring
/-- Total influence as a weighted Fourier sum: `I(f) = ∑_S |S| · (f̂(S))²`. -/
lemma InflTot_as_level_sum (f : Ω ι → ℝ) :
  InflTot f = ∑ S : Finset ι, (S.card : ℝ) * (fhat f S)^2 := by
  classical
  unfold InflTot Infl
  -- swap sums
  have := Finset.sum_comm
      (s := (Finset.univ : Finset ι))
      (t := (Finset.univ : Finset (Finset ι)))
      (f := fun i S => (if i ∈ S then (fhat f S)^2 else 0))
  -- inner sum over `i` counts `|S|` copies of `(fhat f S)^2`
  refine
    calc
      ∑ i : ι, ∑ S : Finset ι, (if i ∈ S then (fhat f S)^2 else 0)
          = ∑ S : Finset ι, ∑ i : ι, (if i ∈ S then (fhat f S)^2 else 0) := by
              simpa using this
      _ = ∑ S : Finset ι, (∑ i ∈ S, (fhat f S)^2) := by
              -- `sum_ite_mem` with `s = univ`, `t = S`
              simp [Finset.sum_ite_mem, Finset.sum_const,
                    nsmul_eq_mul]
      _ = ∑ S : Finset ι, (S.card : ℝ) * (fhat f S)^2 := by
              simp [Finset.sum_const, nsmul_eq_mul]

/-- **Noise stability** in spectral form: `Stab_ρ(f) = ∑_S ρ^|S| · (f̂(S))²`.

This is the spectral expression for the correlation `𝔼[f(X)f(Y)]` of a `ρ`-correlated pair
`(X, Y)` of uniform points. At `ρ = 1` it is `∑_S f̂(S)² = ⟪f, f⟫` (Parseval), and at `ρ = 0` it
is `f̂(∅)² = (avg f)²`. -/
noncomputable def noiseStability (ρ : ℝ) (f : Ω ι → ℝ) : ℝ :=
  ∑ S : Finset ι, ρ^(S.card) * (fhat f S)^2

/-- **Poincaré inequality** on the Boolean cube: `Var(f) ≤ I(f)`. In Fourier terms,
`∑_{S ≠ ∅} f̂(S)² ≤ ∑_S |S| · f̂(S)²`, since `|S| ≥ 1` for `S ≠ ∅`. -/
theorem poincare (f : Ω ι → ℝ) : var f ≤ InflTot f := by
  classical
  have hvar := var_fourier (ι := ι) f
  have hinf := InflTot_as_level_sum (ι := ι) f
  have step :
      ∑ S ∈ (Finset.univ.erase (∅ : Finset ι)), (fhat f S)^2
        ≤ ∑ S ∈ (Finset.univ.erase (∅ : Finset ι)),
             (S.card : ℝ) * (fhat f S)^2 := by
    refine Finset.sum_le_sum ?termwise
    intro S hS
    have S_ne : S ≠ (∅ : Finset ι) := (Finset.mem_erase.mp hS).1
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      have : 1 ≤ S.card :=
        Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr S_ne))
      exact_mod_cast this
    have nonneg : 0 ≤ (fhat f S)^2 := sq_nonneg _
    have : (fhat f S)^2 ≤ (S.card : ℝ) * (fhat f S)^2 := by
      nlinarith [hcard]
    simpa using this
  -- extend RHS from `erase ∅` to all `S` (the missing `S=∅` term is zero anyway)
  have extend :
      ∑ S ∈ (Finset.univ.erase (∅ : Finset ι)),
          (S.card : ℝ) * (fhat f S)^2
      ≤ ∑ S : Finset ι, (S.card : ℝ) * (fhat f S)^2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      exact Finset.mem_univ _
    · intro S hS hS'
      -- the added term at `S = ∅` is nonnegative
      exact mul_nonneg (by exact_mod_cast Nat.cast_nonneg S.card) (sq_nonneg _)
  -- put together and rewrite RHS as total influence
  have : var f ≤ ∑ S : Finset ι, (S.card : ℝ) * (fhat f S)^2 := by
    simpa [hvar] using le_trans step extend
  simpa [hinf] using this

end Boolean.Cube
