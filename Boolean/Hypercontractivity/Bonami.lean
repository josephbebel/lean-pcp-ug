import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Boolean.Noise.ConditionalExpectation
import Probability.Average.Basic
import Boolean.Fourier.NoiseDiagonalization

namespace Boolean.Cube

open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-! # Hypercontractivity via Fourier/Bonami

The `(2,4)`-hypercontractive inequality `𝔼|T_ρ f|⁴ ≤ (𝔼 f²)²` on the uniform cube for
`3ρ² ≤ 1` (`hypercontractive_2_4`), from a tensorized Bonami inequality for Walsh polynomials
(`bonami_tensor_q4`). -/

/-! ### Tensor Bonami on Walsh polynomials

For any Walsh polynomial with coefficients `c : Finset ι → ℝ`,
  P(x) = ∑_S ρ^{|S|} c(S) χ_S(x),
we have  avg (P^4) ≤ (∑_S c(S)^2)^2   when 3ρ² ≤ 1.

We prove this by induction on the number of active variables (those appearing in a set with
nonzero coefficient), using the one-bit inequality `fiber_Bonami_q4` at each step.
-/

/-! ### 0. Small algebraic helpers -/

omit [Fintype ι] [DecidableEq ι] in
lemma mul_castNat_one_real (t : ℝ) : t * ((↑(1 : ℕ) : ℝ)) = t := by
  norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma mul_rawCast_one_real (t : ℝ) : t * (Nat.rawCast 1 : ℝ) = t := by
  norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma rawCast_one_mul_real (t : ℝ) : (Nat.rawCast 1 : ℝ) * t = t := by
  norm_num

omit [Fintype ι] [DecidableEq ι] in
/-- `σ = χ {i}` is an involution taking values in `{±1}`. -/
@[simp] lemma chi_singleton_sq (i : ι) (x : Ω ι) :
  (χ ({i} : Finset ι) x)^2 = (1 : ℝ) := by
  simp [χ_sq]

omit [Fintype ι] in
/-- Mean-zero of `χ {i}` under `C₁ i` when applied to functions constant in coord i. -/
lemma C₁_chi_singleton_zero (i : ι) (u : Ω ι → ℝ)
    (hu : C₁ i u = u) :
  C₁ i (fun x => χ ({i} : Finset ι) x * u x) = fun _ => 0 := by
  funext x
  unfold C₁ flipAt
  simp only []
  have h1 : χ {i} x = sgn (x i) := by simp [χ, Finset.prod_singleton]
  have h2 : χ {i} (Function.update x i (!x i)) = sgn (!x i) := by
    simp [χ, Finset.prod_singleton, Function.update_self]
  -- From hu: u x = (u x + u (flipAt i x)) / 2, so u x = u (flipAt i x)
  have u_inv : u x = u (Function.update x i (!x i)) := by
    have := congrFun hu x
    unfold C₁ flipAt at this
    linarith
  rw [h1, h2, u_inv]
  have : sgn (!x i) = -sgn (x i) := sgn_not (x i)
  rw [this]
  ring


/-! ### 1. Even–odd decomposition along one bit -/

/-- The even part along `i`. -/
noncomputable def A_along (i : ι) (f : Ω ι → ℝ) : Ω ι → ℝ := C₁ i f

/-- The odd part along `i` (pulled back by `χ {i}`). -/
noncomputable def B_along (i : ι) (f : Ω ι → ℝ) : Ω ι → ℝ := C₁ i (fun x => χ ({i} : Finset ι) x * f x)

omit [Fintype ι] in
/-- `f` splits as even + odd along coordinate `i`. -/
lemma decompose_along (i : ι) (f : Ω ι → ℝ) :
  (fun x => f x)
    = (fun x => A_along i f x + χ ({i} : Finset ι) x * B_along i f x) := by
  classical
  funext x
  unfold A_along B_along C₁ flipAt
  have h1 : χ {i} x = sgn (x i) := by simp [χ, Finset.prod_singleton]
  have h2 : χ {i} (Function.update x i (!x i)) = sgn (!x i) := by
    simp [χ, Finset.prod_singleton, Function.update_self]
  simp only [h1, h2]
  cases hx : x i
  · simp [sgn]
    ring
  · simp [sgn]
    ring

omit [Fintype ι] in
/-- Evenness: `A_along i f` does not depend on bit `i`. -/
lemma A_invariant (i : ι) (f : Ω ι → ℝ) :
  C₁ i (A_along i f) = A_along i f := by
  simp [A_along]

omit [Fintype ι] in
/-- `B_along` is also `i`-invariant (it's already averaged in `i`). -/
lemma B_invariant (i : ι) (f : Ω ι → ℝ) :
  C₁ i (B_along i f) = B_along i f := by
  simp [B_along]


/-! ### 2. One-bit noise acts as “scale-odd, keep-even” -/

omit [Fintype ι] in
/-- On the even–odd split `f = A + χ B`, single-bit noise keeps `A` and scales `χ B` by `ρ`. -/
lemma Tρ_coord_on_split (ρ : ℝ) (i : ι) (f : Ω ι → ℝ) :
  (fun x => Tρ_coord ρ i f x)
  =
  (fun x => A_along i f x + ρ * χ ({i} : Finset ι) x * B_along i f x) := by
  classical
  funext x
  have hdec := congrFun (decompose_along i f) x
  unfold Tρ_coord A_along B_along C₁ flipAt at *
  have h1 : χ {i} x = sgn (x i) := by simp [χ, Finset.prod_singleton]
  have h2 : χ {i} (Function.update x i (!x i)) = sgn (!x i) := by
    simp [χ, Finset.prod_singleton, Function.update_self]
  simp only [h1, h2] at *
  cases x i <;> simp [sgn] at * <;> ring


/-! ### 3. One-bit L⁴ fiber identity (Khinchine at q=4) -/

omit [Fintype ι] in
/-- Exact 4th moment on the `i`-fiber: `E_i (A + ρ σ B)^4 = A^4 + 6ρ² A²B² + ρ⁴ B^4`. -/
lemma fiber_Khinchine_L4 (i : ι) (ρ : ℝ) (A B : Ω ι → ℝ)
    (hA : C₁ i A = A) (hB : C₁ i B = B) :
  C₁ i (fun y => (A y + ρ * χ {i} y * B y) ^ 4)
  = (fun x => A x ^ 4 + 6 * ρ^2 * (A x)^2 * (B x)^2 + ρ^4 * (B x)^4) := by
  classical
  funext x
  unfold C₁ flipAt
  -- Extract A and B invariance: A x = A (flipAt i x), B x = B (flipAt i x)
  have A_inv : A x = A (Function.update x i (!x i)) := by
    have := congrFun hA x
    unfold C₁ flipAt at this
    linarith
  have B_inv : B x = B (Function.update x i (!x i)) := by
    have := congrFun hB x
    unfold C₁ flipAt at this
    linarith
  have h1 : χ {i} x = sgn (x i) := by simp [χ, Finset.prod_singleton]
  have h2 : χ {i} (Function.update x i (!x i)) = sgn (!x i) := by
    simp [χ, Finset.prod_singleton, Function.update_self]
  simp only [h1, h2, A_inv, B_inv]
  have : sgn (!x i) = -sgn (x i) := sgn_not (x i)
  rw [this]
  -- ((A + ρ σ B)⁴ + (A - ρ σ B)⁴)/2 = A⁴ + 6ρ²A²B² + ρ⁴B⁴, where σ = sgn(x_i) and σ² = 1
  have sgn_sq : sgn (x i) * sgn (x i) = 1 := sgn_sq (x i)
  have sgn_pow2 : sgn (x i) ^ 2 = 1 := by rw [sq]; exact sgn_sq
  have sgn_pow4 : sgn (x i) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sgn_pow2]
    norm_num
  ring_nf
  by_cases hx : x i = true
  · have hm1 : ((-1 : ℝ) ^ 4) = 1 := by norm_num
    simp [hx, hm1]
  · simp [hx]

/-! ### 4. One-bit Bonami step at q=4 -/

omit [Fintype ι] in
/-- Pointwise inequality on the outer space:
    `E_i |A + ρ σ B|^4 ≤ (A^2 + 3ρ^2 B^2)^2`. -/
lemma fiber_Bonami_q4 (i : ι) (ρ : ℝ) (A B : Ω ι → ℝ)
    (hA : C₁ i A = A) (hB : C₁ i B = B) :
  (fun x => C₁ i (fun y => (A y + ρ * χ ({i} : Finset ι) y * B y)^4) x)
  ≤ (fun x => (A x^2 + 3 * ρ^2 * B x^2)^2) := by
  classical
  intro x
  have h_eq := congrFun (fiber_Khinchine_L4 i ρ A B hA hB) x
  calc C₁ i (fun y => (A y + ρ * χ ({i} : Finset ι) y * B y)^4) x
      = A x ^ 4 + 6 * ρ ^ 2 * (A x) ^ 2 * (B x) ^ 2 + ρ ^ 4 * (B x) ^ 4 := h_eq
    _ ≤ A x ^ 4 + 6 * ρ ^ 2 * (A x) ^ 2 * (B x) ^ 2 + 9 * ρ ^ 4 * (B x) ^ 4 := by
        have key : ρ ^ 4 * (B x) ^ 4 ≤ 9 * ρ ^ 4 * (B x) ^ 4 := by
          by_cases h : ρ ^ 4 = 0
          · simp [h]
          · rw [show 9 * ρ ^ 4 * (B x) ^ 4 = ρ ^ 4 * (9 * (B x) ^ 4) by ring]
            apply mul_le_mul_of_nonneg_left
            · have : (B x) ^ 4 ≤ 9 * (B x) ^ 4 := by
                have : 1 * (B x) ^ 4 ≤ 9 * (B x) ^ 4 := by
                  apply mul_le_mul_of_nonneg_right
                  · norm_num
                  · positivity
                rwa [one_mul] at this
              exact this
            · positivity
        linarith
    _ = A x ^ 4 + 6 * ρ ^ 2 * (A x) ^ 2 * (B x) ^ 2 + (3 * ρ^2)^2 * (B x)^4 := by ring
    _ = (A x^2 + 3 * ρ^2 * B x^2)^2 := by ring

/-! ### 5. Put the one-bit step on `Tρ_coord` via the split -/

omit [Fintype ι] in
/-- One-bit Bonami step for `Tρ_coord`:
    after splitting `f = A + χ B`, `E_i |Tρ_coord ρ i f|^4 ≤ (A^2 + 3ρ² B^2)^2`. -/
lemma bonami_one_bit_q4 (ρ : ℝ) (i : ι) (f : Ω ι → ℝ) :
  (fun x => C₁ i (fun y => |Tρ_coord ρ i f y|^4) x)
  ≤ (fun x => ((A_along i f x)^2 + 3 * ρ^2 * (B_along i f x)^2)^2) := by
  classical
  have hsplit := Tρ_coord_on_split ρ i f
  have hA := A_invariant i f
  have hB := B_invariant i f
  intro x
  have h_abs : (fun y => |Tρ_coord ρ i f y|^4) =
      (fun y => (Tρ_coord ρ i f y)^4) := by
    funext y
    rw [Even.pow_abs]
    norm_num
  rw [h_abs]
  have h_rw : (fun y => (Tρ_coord ρ i f y)^4) =
      (fun y => (A_along i f y + ρ * χ ({i} : Finset ι) y * B_along i f y)^4) := by
    funext y
    rw [congrFun hsplit y]
  rw [h_rw]
  exact fiber_Bonami_q4 i ρ (A_along i f) (B_along i f) hA hB x


/-! ### 6. From one bit to all bits
      The one-coordinate step on averages, used at each step of the induction for
      `bonami_tensor_q4`. -/

/-- Average-preserving in the outer space lets you lift the fiber inequality to global avg. -/
lemma avg_lift_from_fiber (i : ι) (u v : Ω ι → ℝ)
  (h : ∀ x, C₁ i u x ≤ C₁ i v x) :
  avg u ≤ avg v := by
  have hu : avg (C₁ i u) = avg u := avg_preserves_C₁ i u
  have hv : avg (C₁ i v) = avg v := avg_preserves_C₁ i v
  have hsum : avg (C₁ i u) ≤ avg (C₁ i v) := avg_le_avg h
  calc avg u = avg (C₁ i u) := hu.symm
    _ ≤ avg (C₁ i v) := hsum
    _ = avg v := hv

/-- One-coordinate Bonami step on averages. -/
lemma bonami_one_bit_q4_avg (ρ : ℝ) (i : ι) (f : Ω ι → ℝ) :
  avg (fun x => |Tρ_coord ρ i f x|^4)
  ≤ avg (fun x => ((A_along i f x)^2 + 3 * ρ^2 * (B_along i f x)^2)^2) := by
  classical
  apply avg_lift_from_fiber i
  intro x
  have h1 := bonami_one_bit_q4 ρ i f x
  simp only at h1
  have hA := A_invariant i f
  have hB := B_invariant i f
  calc C₁ i (fun y => |Tρ_coord ρ i f y|^4) x
      ≤ ((A_along i f x)^2 + 3 * ρ^2 * (B_along i f x)^2)^2 := h1
    _ = C₁ i (fun y => ((A_along i f y)^2 + 3 * ρ^2 * (B_along i f y)^2)^2) x := by
        unfold C₁ flipAt
        have hAx : A_along i f x = A_along i f (Function.update x i (!x i)) := by
          have := congrFun hA x
          unfold C₁ flipAt at this
          linarith
        have hBx : B_along i f x = B_along i f (Function.update x i (!x i)) := by
          have := congrFun hB x
          unfold C₁ flipAt at this
          linarith
        simp only [hAx, hBx]
        ring

/-- The scalar bound `a⁴ + 6ρ²a²b² + ρ⁴b⁴ ≤ (a² + b²)²` for `3ρ² ≤ 1`, used in the
one-dimensional factor `bonami_one_dim_factor`. -/
lemma quartic_scalar_bound {ρ a b : ℝ} (hρ : 3 * ρ^2 ≤ 1) :
  a^4 + 6 * ρ^2 * a^2 * b^2 + ρ^4 * b^4 ≤ (a^2 + b^2)^2 := by
  -- From 3ρ² ≤ 1, get ρ² ≤ 1/3
  have hρ2 : ρ^2 ≤ 1/3 := by linarith
  have hρ4 : ρ^4 ≤ 1 := by
    calc ρ^4 = (ρ^2) * (ρ^2) := by ring
      _ ≤ (1/3) * (ρ^2) := by apply mul_le_mul_of_nonneg_right hρ2; positivity
      _ ≤ (1/3) * (1/3) := by apply mul_le_mul_of_nonneg_left hρ2; norm_num
      _ ≤ 1 := by norm_num
  have h6 : 6 * ρ^2 ≤ 2 := by linarith

  calc a^4 + 6 * ρ^2 * a^2 * b^2 + ρ^4 * b^4
      = a^4 + 6 * ρ^2 * a^2 * b^2 + ρ^4 * b^4 := rfl
    _ ≤ a^4 + 2 * a^2 * b^2 + b^4 := by
        have h1 : ρ^4 * b^4 ≤ b^4 := by
          have : ρ^4 * b^4 ≤ 1 * b^4 := by
            apply mul_le_mul_of_nonneg_right hρ4
            positivity
          linarith
        have h2 : 6 * ρ^2 * a^2 * b^2 ≤ 2 * a^2 * b^2 := by
          have : 6 * ρ^2 * (a^2 * b^2) ≤ 2 * (a^2 * b^2) := by
            apply mul_le_mul_of_nonneg_right h6
            positivity
          linarith
        linarith
    _ = (a^2 + b^2)^2 := by ring

/-- 1D Bonami factor: for a single Rademacher variable `t ∈ {±1}`,
    the inequality `E_t[(a + ρ t b)^4] ≤ (a^2 + b^2)^2` holds for `3ρ² ≤ 1`. -/
lemma bonami_one_dim_factor {ρ : ℝ} (hρ : 3 * ρ^2 ≤ 1) :
  ∀ a b : ℝ, ( ((a + ρ * (1:ℝ) * b)^4 + (a + ρ * (-1:ℝ) * b)^4) / 2 )
              ≤ (a^2 + b^2)^2 := by
  intro a b
  -- expand the average over t = ±1 explicitly
  have h_expand : ((a + ρ * 1 * b)^4 + (a + ρ * (-1) * b)^4) / 2
                 = a^4 + 6 * ρ^2 * a^2 * b^2 + ρ^4 * b^4 := by
    simp only [mul_neg, mul_one]
    ring
  rw [h_expand]
  exact quartic_scalar_bound hρ

/-- The coefficients of the part of a Walsh polynomial not involving coordinate `i`:
`coeffEven i c T = c T` for `i ∉ T`, and `0` for `i ∈ T`. -/
def coeffEven (i : ι) (c : Finset ι → ℝ) : Finset ι → ℝ :=
  fun T => if i ∈ T then 0 else c T

/-- The coefficients of the part of a Walsh polynomial involving coordinate `i`, with `χ {i}`
factored out: `coeffOdd i c T = c (insert i T)` for `i ∉ T`, and `0` for `i ∈ T`. -/
def coeffOdd  (i : ι) (c : Finset ι → ℝ) : Finset ι → ℝ :=
  fun T => if i ∈ T then 0 else c (insert i T)

/-- Rewrite the Walsh polynomial as `A + ρ χ{i} · B` after splitting by `i ∈ S` or not. -/
lemma poly_split_along (ρ : ℝ) (i : ι) (c : Finset ι → ℝ) :
  (fun x : Ω ι =>
      ∑ S : Finset ι, (ρ ^ S.card) * c S * χ S x)
  =
  (fun x =>
     (∑ T : Finset ι, if i ∈ T then 0 else (ρ ^ T.card) * coeffEven i c T * χ T x)
   + ρ * χ ({i} : Finset ι) x *
     (∑ T : Finset ι, if i ∈ T then 0 else (ρ ^ T.card) * coeffOdd  i c T * χ T x)) := by
  classical
  funext x
  unfold coeffEven coeffOdd

  -- Split sum into i ∉ S and i ∈ S parts
  conv_lhs => rw [show (∑ S : Finset ι, ρ ^ S.card * c S * χ S x) =
                       (∑ S ∈ Finset.univ.filter (i ∉ ·), ρ ^ S.card * c S * χ S x) +
                       (∑ S ∈ Finset.univ.filter (i ∈ ·), ρ ^ S.card * c S * χ S x)
                   by rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·)]; ac_rfl]

  congr 1
  · -- Even part: just convert filter to if-then-else
    rw [Finset.sum_filter]
    congr 1; ext T; by_cases hT : i ∈ T <;> simp [hT]

  · -- Odd part: reindex via S ↔ insert i (S.erase i)
    have bij : (∑ S ∈ Finset.univ.filter (i ∈ ·), ρ ^ S.card * c S * χ S x) =
               (∑ T ∈ Finset.univ.filter (i ∉ ·), ρ ^ (insert i T).card * c (insert i T) * χ (insert i T) x) := by
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · -- membership
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact Finset.notMem_erase i S
      · -- injectivity
        intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        calc a₁ = insert i (a₁.erase i) := (Finset.insert_erase ha₁).symm
          _ = insert i (a₂.erase i) := by congr 1
          _ = a₂ := Finset.insert_erase ha₂
      · -- surjectivity
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨insert i b, by simp, ?_⟩
        exact Finset.erase_insert hb
      · -- values agree
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [Finset.insert_erase hS]

    rw [bij, Finset.sum_filter]
    -- Factor `ρ χ_{i}(x)` out of each term.
    conv_lhs => arg 2; ext T; rw [show (if i ∉ T then ρ ^ (insert i T).card * c (insert i T) * χ (insert i T) x else 0) =
                                      (if i ∉ T then ρ * χ {i} x * (ρ ^ T.card * c (insert i T) * χ T x) else 0)
                                 from by by_cases hT : i ∉ T <;> simp [hT]; {
                                         have hchi : χ (insert i T) x = χ {i} x * χ T x := by
                                           have : insert i T = T ∆ {i} := by
                                             ext j
                                             simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
                                             by_cases h : j = i
                                             · simp [h, hT]
                                             · simp [h]
                                           rw [this]
                                           have := congrFun (χ_mul T {i}) x
                                           rw [← this]
                                           ring
                                         rw [hchi, pow_succ]
                                         ring
                                       }]
    conv_lhs => rw [show (∑ T, if i ∉ T then ρ * χ {i} x * (ρ ^ T.card * c (insert i T) * χ T x) else 0) =
                          ρ * χ {i} x * (∑ T, if i ∉ T then ρ ^ T.card * c (insert i T) * χ T x else 0)
                     from by
                       rw [Finset.mul_sum]
                       congr 1
                       ext T
                       by_cases hT : i ∉ T
                       · simp [hT]
                       · simp [hT]]
    congr 2
    ext T
    by_cases hT : i ∈ T <;> simp [hT]

omit [Fintype ι] in
/-- χ T is invariant under C₁ i when i ∉ T -/
lemma C₁_chi_invariant (i : ι) (T : Finset ι) (hi : i ∉ T) :
  C₁ i (χ T) = χ T := by
  funext x
  unfold C₁
  have : χ T (flipAt i x) = χ T x := χ_flipAt_not_mem T i x hi
  rw [this]
  ring

/-- `A` and `B` from the split are `i`-invariant (live on the smaller cube). -/
lemma A_B_i_invariant
  (ρ : ℝ) (i : ι) (c : Finset ι → ℝ) :
  let A := (fun x : Ω ι =>
              ∑ T, if i ∈ T then 0 else (ρ ^ T.card) * coeffEven i c T * χ T x)
  let B := (fun x : Ω ι =>
              ∑ T, if i ∈ T then 0 else (ρ ^ T.card) * coeffOdd  i c T * χ T x)
  C₁ i A = A ∧ C₁ i B = B := by
  classical
  intro A B
  constructor
  · -- `C₁ i A = A`
    funext x
    unfold C₁ A
    conv_lhs => rw [← Finset.sum_add_distrib]
    rw [Finset.sum_div]
    congr 1; ext T
    by_cases hT : i ∈ T
    · simp [hT]
    · simp [hT]
      have : χ T (Function.update x i (!x i)) = χ T x := by
        exact χ_flipAt_not_mem T i x hT
      rw [this]
      ring
  · -- `C₁ i B = B`
    funext x
    unfold C₁ B
    conv_lhs => rw [← Finset.sum_add_distrib]
    rw [Finset.sum_div]
    congr 1; ext T
    by_cases hT : i ∈ T
    · simp [hT]
    · simp [hT]
      have : χ T (Function.update x i (!x i)) = χ T x := by
        exact χ_flipAt_not_mem T i x hT
      rw [this]
      ring

/-- Boolean.Cube.avg equals Probability.avg for the Boolean cube -/
lemma avg_eq_UST_avg (f : Ω ι → ℝ) : avg f = Probability.avg f := by
  unfold avg Probability.avg
  ring

/-- Cauchy-Schwarz for avg: E[fg] ≤ √(E[f²]) √(E[g²]) -/
lemma avg_mul_le_sqrt_mul_sqrt {α : Type*} [Fintype α] [Nonempty α]
  (f g : α → ℝ) :
  Probability.avg (fun x : α => f x * g x) ≤ Real.sqrt (Probability.avg (fun x : α => f x^2)) * Real.sqrt (Probability.avg (fun x : α => g x^2)) := by
  classical
  unfold Probability.avg
  -- Cauchy–Schwarz: (∑ fg)² ≤ (∑ f²)(∑ g²)
  have cs_sum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f g
  have card_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  -- From (∑fg)² ≤ (∑f²)(∑g²), we get |∑fg| ≤ √(∑f²)√(∑g²)
  have abs_ineq : |∑ x : α, f x * g x| ≤ Real.sqrt (∑ x : α, f x^2) * Real.sqrt (∑ x : α, g x^2) := by
    rw [← Real.sqrt_sq (abs_nonneg _)]
    rw [sq_abs]
    rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Real.sqrt_le_sqrt
    exact cs_sum
  calc (∑ x : α, f x * g x) / (Fintype.card α : ℝ)
      ≤ |∑ x : α, f x * g x| / (Fintype.card α : ℝ) := by
        apply div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt card_pos)
    _ ≤ (Real.sqrt (∑ x : α, f x^2) * Real.sqrt (∑ x : α, g x^2)) / (Fintype.card α : ℝ) := by
        apply div_le_div_of_nonneg_right abs_ineq (le_of_lt card_pos)
    _ = Real.sqrt ((∑ x : α, f x^2) / (Fintype.card α : ℝ)) * Real.sqrt ((∑ x : α, g x^2) / (Fintype.card α : ℝ)) := by
        have sum_f_nonneg : 0 ≤ ∑ x : α, f x^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have sum_g_nonneg : 0 ≤ ∑ x : α, g x^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        rw [Real.sqrt_div sum_f_nonneg, Real.sqrt_div sum_g_nonneg]
        rw [div_mul_div_comm]
        congr 1
        rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
        rw [← sq, Real.sqrt_sq (le_of_lt card_pos)]

/-- The inductive step of the tensor Bonami inequality along coordinate `i`: if the Bonami bound
`avg (P⁴) ≤ (∑ c²)²` (for `3ρ² ≤ 1`) holds for the coefficient families `coeffEven i c` and
`coeffOdd i c`, it holds for `c`.

The proof applies the one-bit inequality fiberwise, then Cauchy–Schwarz and the two hypotheses.
Since `coeffEven` and `coeffOdd` vanish when `i ∈ T`, their sums agree with the guarded sums in
the coordinate split. -/
lemma bonami_tensor_q4_inductive_step
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (i : ι)
  (c : Finset ι → ℝ)
  (IH_even : avg (fun x => (∑ T, (ρ ^ T.card) * coeffEven i c T * χ T x)^4)
              ≤ (∑ T, (coeffEven i c T)^2)^2)
  (IH_odd  : avg (fun x => (∑ T, (ρ ^ T.card) * coeffOdd  i c T * χ T x)^4)
              ≤ (∑ T, (coeffOdd  i c T)^2)^2) :
  avg (fun x => (∑ S, (ρ ^ S.card) * c S * χ S x)^4)
  ≤ (∑ S, (c S)^2)^2 := by
  classical
  -- Write P = A + ρ χ{i} B
  set A := (fun x : Ω ι =>
              ∑ T, if i ∈ T then 0 else (ρ ^ T.card) * coeffEven i c T * χ T x)
  set B := (fun x : Ω ι =>
              ∑ T, if i ∈ T then 0 else (ρ ^ T.card) * coeffOdd  i c T * χ T x)
  have split := poly_split_along ρ i c
  have : avg (fun x => (∑ S, (ρ ^ S.card) * c S * χ S x)^4)
           = avg (fun x => (A x + ρ * χ ({i} : Finset ι) x * B x)^4) := by
    congr 1
    funext x
    rw [congrFun split x]
  -- Average over the i-fiber and apply the one-bit quartic step
  have hAB := A_B_i_invariant ρ i c
  rcases hAB with ⟨hAi, hBi⟩
  have fiber_step :
    avg (fun x => (A x + ρ * χ ({i} : Finset ι) x * B x)^4)
    ≤ avg (fun x => (A x^2 + 3 * ρ^2 * B x^2)^2) := by
    apply avg_lift_from_fiber i
    intro x
    -- The right-hand side of `fiber_Bonami_q4` is also invariant under flipping coordinate `i`.
    -- Extract symmetry from C₁ invariance: if C₁ i f = f, then f (flipAt i y) = f y
    have A_sym : ∀ y, A (Function.update y i (!y i)) = A y := by
      intro y
      have h := congrFun hAi y
      unfold C₁ flipAt at h
      linarith
    have B_sym : ∀ y, B (Function.update y i (!y i)) = B y := by
      intro y
      have h := congrFun hBi y
      unfold C₁ flipAt at h
      linarith
    have rhs_inv : C₁ i (fun y => (A y^2 + 3 * ρ^2 * B y^2)^2) = (fun y => (A y^2 + 3 * ρ^2 * B y^2)^2) := by
      funext y
      unfold C₁ flipAt
      simp only [A_sym y, B_sym y]
      ring
    rw [rhs_inv]
    exact fiber_Bonami_q4 i ρ A B hAi hBi x
  -- Control the RHS by CS and the inductive hypotheses.
  -- Expand: E[(A^2 + 3ρ^2 B^2)^2] = EA^4 + 6ρ^2 E[A^2 B^2] + 9ρ^4 EB^4
  have expand :
    avg (fun x => (A x^2 + 3 * ρ^2 * B x^2)^2)
    = avg (fun x => A x^4)
      + 6 * ρ^2 * avg (fun x => (A x^2) * (B x^2))
      + 9 * ρ^4 * avg (fun x => B x^4) := by
    have h_expand : ∀ x, (A x^2 + 3 * ρ^2 * B x^2)^2 = A x^4 + 6 * ρ^2 * (A x^2 * B x^2) + 9 * ρ^4 * B x^4 := by
      intro x
      ring
    simp only [h_expand]
    unfold avg
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  -- Cauchy–Schwarz for the mixed term: E[A²B²] ≤ (E A⁴)^{1/2} (E B⁴)^{1/2}.
  have cs :
    avg (fun x => (A x^2) * (B x^2))
    ≤ Real.sqrt (avg (fun x => A x^4)) * Real.sqrt (avg (fun x => B x^4)) := by
    simp only [avg_eq_UST_avg]
    have := avg_mul_le_sqrt_mul_sqrt (fun x : Ω ι => A x^2) (fun x : Ω ι => B x^2)
    simp only [pow_succ, pow_zero, one_mul] at this
    convert this using 2 <;> ring_nf
  -- E A⁴ ≤ (∑ coeffEven²)² and E B⁴ ≤ (∑ coeffOdd²)² by `IH_even` and `IH_odd`.
  -- The hypotheses are unguarded sums; since `coeffEven` and `coeffOdd` vanish on sets containing
  -- `i`, they agree with the sums over `i ∉ T` appearing in `A` and `B`.
  have EA4_le : avg (fun x => A x^4) ≤ (∑ T, (coeffEven i c T)^2)^2 := by
    unfold A
    have IH_even' : avg (fun x => (∑ T ∈ Finset.univ.filter (i ∉ ·), ρ ^ T.card * coeffEven i c T * χ T x)^4)
                    ≤ (∑ T, (coeffEven i c T)^2)^2 := by
      convert IH_even using 2
      funext x
      congr 1
      -- coeffEven i c T = 0 when i ∈ T, so unfiltered = filtered
      classical
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro T hT hnotin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotin
      unfold coeffEven
      simp [hnotin]
    convert IH_even' using 2
    funext x
    congr 1
    -- Filtered sum = guarded sum (as in `poly_split_along`)
    rw [Finset.sum_filter]
    congr 1
    ext T
    by_cases h : i ∈ T <;> simp [h]
  have EB4_le : avg (fun x => B x^4) ≤ (∑ T, (coeffOdd i c T)^2)^2 := by
    unfold B
    have IH_odd' : avg (fun x => (∑ T ∈ Finset.univ.filter (i ∉ ·), ρ ^ T.card * coeffOdd i c T * χ T x)^4)
                   ≤ (∑ T, (coeffOdd i c T)^2)^2 := by
      convert IH_odd using 2
      funext x
      congr 1
      -- coeffOdd i c T = 0 when i ∈ T, so unfiltered = filtered
      classical
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro T hT hnotin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotin
      unfold coeffOdd
      simp [hnotin]
    convert IH_odd' using 2
    funext x
    congr 1
    rw [Finset.sum_filter]
    congr 1
    ext T
    by_cases h : i ∈ T <;> simp [h]

  -- The mixed term, by Cauchy–Schwarz and the two bounds above.
  have EAB2_le :
    6 * ρ^2 * avg (fun x => (A x^2) * (B x^2))
    ≤ 6 * ρ^2 * ( (∑ T, (coeffEven i c T)^2) * (∑ T, (coeffOdd i c T)^2) ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc avg (fun x => (A x^2) * (B x^2))
        ≤ Real.sqrt (avg (fun x => A x^4)) * Real.sqrt (avg (fun x => B x^4)) := cs
      _ ≤ Real.sqrt ((∑ T, (coeffEven i c T)^2)^2) * Real.sqrt (avg (fun x => B x^4)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Real.sqrt_le_sqrt EA4_le
      _ ≤ Real.sqrt ((∑ T, (coeffEven i c T)^2)^2) * Real.sqrt ((∑ T, (coeffOdd i c T)^2)^2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.sqrt_le_sqrt EB4_le
      _ = (∑ T, (coeffEven i c T)^2) * (∑ T, (coeffOdd i c T)^2) := by
          have sum_even_nonneg : 0 ≤ ∑ T, (coeffEven i c T)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have sum_odd_nonneg : 0 ≤ ∑ T, (coeffOdd i c T)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          rw [Real.sqrt_sq sum_even_nonneg, Real.sqrt_sq sum_odd_nonneg]

  have bound :
    avg (fun x => (A x^2 + 3 * ρ^2 * B x^2)^2)
    ≤ (∑ T, (coeffEven i c T)^2)^2
      + 6 * ρ^2 * ( (∑ T, (coeffEven i c T)^2) * (∑ T, (coeffOdd i c T)^2) )
      + 9 * ρ^4 * (∑ T, (coeffOdd i c T)^2)^2 := by
    calc avg (fun x => (A x^2 + 3 * ρ^2 * B x^2)^2)
        = avg (fun x => A x^4) + 6 * ρ^2 * avg (fun x => (A x^2) * (B x^2)) + 9 * ρ^4 * avg (fun x => B x^4) := expand
      _ ≤ (∑ T, (coeffEven i c T)^2)^2 + 6 * ρ^2 * avg (fun x => (A x^2) * (B x^2)) + 9 * ρ^4 * avg (fun x => B x^4) := by
            linarith [EA4_le]
      _ ≤ (∑ T, (coeffEven i c T)^2)^2 + 6 * ρ^2 * avg (fun x => (A x^2) * (B x^2)) + 9 * ρ^4 * (∑ T, (coeffOdd i c T)^2)^2 := by
            have : 9 * ρ^4 * avg (fun x => B x^4) ≤ 9 * ρ^4 * (∑ T, (coeffOdd i c T)^2)^2 := by
              apply mul_le_mul_of_nonneg_left EB4_le
              positivity
            linarith
      _ ≤ (∑ T, (coeffEven i c T)^2)^2 + 6 * ρ^2 * ((∑ T, (coeffEven i c T)^2) * (∑ T, (coeffOdd i c T)^2)) + 9 * ρ^4 * (∑ T, (coeffOdd i c T)^2)^2 := by
            linarith [EAB2_le]

  -- Final algebra: with a := ∑ coeffEven^2, b := ∑ coeffOdd^2
  -- use 3ρ² ≤ 1 ⇒ 6ρ² ≤ 2 and 9ρ⁴ ≤ 1, to derive
  -- a² + 6ρ² ab + 9ρ⁴ b² ≤ (a + b)².
  have coeff_algebra :
    (∑ T, (coeffEven i c T)^2)^2
    + 6 * ρ^2 * ( (∑ T, (coeffEven i c T)^2) * (∑ T, (coeffOdd i c T)^2) )
    + 9 * ρ^4 * (∑ T, (coeffOdd i c T)^2)^2
    ≤ ( (∑ T, (coeffEven i c T)^2) + (∑ T, (coeffOdd i c T)^2) )^2 := by
    set a := ∑ T, (coeffEven i c T)^2 with ha
    set b := ∑ T, (coeffOdd i c T)^2 with hb
    have a_nonneg : 0 ≤ a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have b_nonneg : 0 ≤ b := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    -- `(a + b)² = a² + 2ab + b²`, so it suffices that `(6ρ² - 2)ab + (9ρ⁴ - 1)b² ≤ 0`.
    suffices h : (6 * ρ^2 - 2) * (a * b) + (9 * ρ^4 - 1) * b^2 ≤ 0 by
      calc a^2 + 6 * ρ^2 * (a * b) + 9 * ρ^4 * b^2
          = a^2 + 2 * (a * b) + b^2 + ((6 * ρ^2 - 2) * (a * b) + (9 * ρ^4 - 1) * b^2) := by ring
        _ ≤ a^2 + 2 * (a * b) + b^2 + 0 := by linarith
        _ = (a + b)^2 := by ring
    have h1 : 6 * ρ^2 - 2 ≤ 0 := by
      have : 6 * ρ^2 ≤ 2 * (3 * ρ^2) := by ring_nf; linarith
      linarith [hρ]
    have h2 : 9 * ρ^4 - 1 ≤ 0 := by
      have : 9 * ρ^4 = (3 * ρ^2)^2 := by ring
      rw [this]
      -- Since 0 ≤ 3ρ² ≤ 1, we have (3ρ²)² ≤ 3ρ² ≤ 1
      have rho2_nonneg : 0 ≤ ρ^2 := sq_nonneg _
      have triple_rho2_nonneg : 0 ≤ 3 * ρ^2 := by linarith
      have sq_le : (3 * ρ^2)^2 ≤ 3 * ρ^2 := by
        have h : 3 * ρ^2 * (3 * ρ^2 - 1) ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos triple_rho2_nonneg
          linarith
        calc (3 * ρ^2)^2
            = 3 * ρ^2 * 3 * ρ^2 := by ring
          _ = 3 * ρ^2 + 3 * ρ^2 * (3 * ρ^2 - 1) := by ring
          _ ≤ 3 * ρ^2 + 0 := by linarith
          _ = 3 * ρ^2 := by ring
      linarith
    have ab_nonneg : 0 ≤ a * b := mul_nonneg a_nonneg b_nonneg
    have b2_nonneg : 0 ≤ b^2 := sq_nonneg _
    have term1 : (6 * ρ^2 - 2) * (a * b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 ab_nonneg
    have term2 : (9 * ρ^4 - 1) * b^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 b2_nonneg
    linarith

  -- Identify a+b = ∑_S c(S)^2 by splitting the S-sum by membership of i.
  have split_coeffs :
    (∑ T, (coeffEven i c T)^2) + (∑ T, (coeffOdd i c T)^2)
      = ∑ S, (c S)^2 := by
    unfold coeffEven coeffOdd
    conv_lhs => arg 1; arg 2; ext T; rw [show (if i ∈ T then (0:ℝ) else c T)^2 = if i ∈ T then 0 else c T^2 by by_cases h : i ∈ T <;> simp [h]]
    conv_lhs => arg 2; arg 2; ext T; rw [show (if i ∈ T then (0:ℝ) else c (insert i T))^2 = if i ∈ T then 0 else c (insert i T)^2 by by_cases h : i ∈ T <;> simp [h]]
    rw [Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·)]
    rw [add_comm]
    congr 1
    · -- ∑ T with i ∉ T, c (insert i T)^2 = ∑ S with i ∈ S, c S^2
      -- via the bijection `T ↦ insert i T`
      refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
      · -- membership
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact Finset.mem_insert_self i T
      · -- injectivity
        intro T hT a₂ ha₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ha₂
        calc T = (insert i T).erase i := (Finset.erase_insert hT).symm
          _ = (insert i a₂).erase i := by congr 1
          _ = a₂ := Finset.erase_insert ha₂
      · -- surjectivity
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        refine ⟨S.erase i, ?_, Finset.insert_erase hS⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.notMem_erase i S
      · -- value preservation
        intro T hT
        rfl

  calc
    avg (fun x => (∑ S, (ρ ^ S.card) * c S * χ S x)^4)
        = avg (fun x => (A x + ρ * χ ({i} : Finset ι) x * B x)^4) := this
    _ ≤ avg (fun x => (A x^2 + 3 * ρ^2 * B x^2)^2) := fiber_step
    _ ≤ ( (∑ T, (coeffEven i c T)^2) + (∑ T, (coeffOdd i c T)^2) )^2 := by
          exact (le_trans bound coeff_algebra)
    _ = (∑ S, (c S)^2)^2 := by simp [split_coeffs]

/-- Parseval identity squared: For coefficients c, the sum of squared coefficients
    squared equals the average of g² squared, where g x = ∑ c(S) χ_S(x). -/
lemma parseval_rhs_squared (c : Finset ι → ℝ) :
    (∑ S : Finset ι, (c S)^2)^2 =
      (avg (fun x => (∑ T : Finset ι, c T * χ T x) ^ 2))^2 := by
  set g := (fun x => ∑ S : Finset ι, c S * χ S x) with hg
  congr 1
  -- The Fourier coefficients of `g` are `c`.
  have fhat_eq : ∀ S, fhat g S = c S := by
    intro S
    unfold fhat ip g
    conv_lhs => arg 1; ext x; rw [Finset.sum_mul]
    rw [avg_sum]
    rw [Finset.sum_eq_single S]
    · have h := χ_orthonormal S S
      rw [ite_eq_left rfl] at h
      calc avg (fun x => c S * χ S x * χ S x)
          = c S * avg (fun x => χ S x * χ S x) := by
              unfold avg
              rw [show (fun x => c S * χ S x * χ S x) = (fun x => c S * (χ S x * χ S x)) by
                  ext x; ring]
              rw [show ∑ x, c S * (χ S x * χ S x) = c S * ∑ x, (χ S x * χ S x) by
                  rw [← Finset.mul_sum]]
              ring
        _ = c S * 1 := by rw [h]
        _ = c S := by ring
    · intro T _ hTS
      have h := χ_orthonormal T S
      rw [ite_eq_right hTS] at h
      calc avg (fun x => c T * χ T x * χ S x)
          = c T * avg (fun x => χ T x * χ S x) := by
              unfold avg
              rw [show (fun x => c T * χ T x * χ S x) = (fun x => c T * (χ T x * χ S x)) by
                  ext x; ring]
              rw [show ∑ x, c T * (χ T x * χ S x) = c T * ∑ x, (χ T x * χ S x) by
                  rw [← Finset.mul_sum]]
              ring
        _ = c T * 0 := by rw [h]
        _ = 0 := by ring
    · intro hS; exfalso; exact hS (Finset.mem_univ S)
  -- Parseval
  calc ∑ S, (c S)^2
      = ∑ S, (fhat g S)^2 := by congr 1; ext S; rw [fhat_eq S]
    _ = ip g g := parseval_coeffs g
    _ = avg (fun x => g x * g x) := rfl
    _ = avg (fun x => g x ^ 2) := by congr 1; ext x; ring

set_option maxHeartbeats 100000

/-- The active variables of a coefficient family `c`: the coordinates that lie in at least one
set `S` with `c S ≠ 0`. Their number is the induction measure for `bonami_tensor_q4_aux`. -/
noncomputable def activeVars {ι : Type*} [DecidableEq ι] [Fintype ι] (c : Finset ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∃ S, i ∈ S ∧ c S ≠ 0)

/-- The tensor Bonami inequality for `q = 4` (for `3ρ² ≤ 1`), for coefficient families with at
most `n` active variables; proved by induction on `n`. -/
lemma bonami_tensor_q4_aux {ι : Type*} [DecidableEq ι] [Fintype ι] (n : ℕ)
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1)
  (c : Finset ι → ℝ)
  (h_card : (activeVars c).card ≤ n) :
  avg (fun x => (∑ S : Finset ι, (ρ^(S.card)) * c S * χ S x)^4)
    ≤ (∑ S : Finset ι, (c S)^2)^2 := by
  classical
  induction n generalizing ι c with
  | zero =>
    -- If no active variables (activeVars c is empty), then c S ≠ 0 only when S = ∅
    have hempty : activeVars c = ∅ := by
      have := Finset.card_eq_zero.mp (Nat.le_zero.mp h_card)
      exact this
    -- When activeVars c = ∅, all c S = 0 except possibly c ∅
    have coeff_zero : ∀ S : Finset ι, S ≠ ∅ → c S = 0 := by
      intro S hS
      by_contra hne
      -- If c S ≠ 0 and S ≠ ∅, then some i ∈ S would be in activeVars c
      have : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      obtain ⟨i, hi⟩ := this
      have : i ∈ activeVars c := by
        unfold activeVars
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨S, hi, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    -- Now the sum reduces to just c ∅
    have sum_eq : ∀ x : Ω ι, (∑ S : Finset ι, (ρ^(S.card)) * c S * χ S x) = c ∅ := by
      intro x
      rw [Finset.sum_eq_single (∅ : Finset ι)]
      · simp only [Finset.card_empty, pow_zero, one_mul]
        unfold χ
        simp only [Finset.prod_empty, mul_one]
      · intro S _ hS
        by_cases h : S = ∅
        · contradiction
        · rw [coeff_zero S h, mul_zero, zero_mul]
      · intro h
        simp only [Finset.mem_univ, not_true_eq_false] at h
    have sum_sq_eq : (∑ S : Finset ι, c S ^ 2) = c ∅ ^ 2 := by
      rw [Finset.sum_eq_single (∅ : Finset ι)]
      · intro S _ hS
        by_cases h : S = ∅
        · contradiction
        · rw [coeff_zero S h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      · intro h
        simp only [Finset.mem_univ, not_true_eq_false] at h
    conv_lhs => arg 1; ext x; rw [sum_eq x]
    rw [sum_sq_eq]
    -- avg (c ∅)^4 ≤ (c ∅^2)^2 = c ∅^4
    have avg_const : avg (fun x : Ω ι => c ∅ ^ 4) = c ∅ ^ 4 := by
      unfold avg
      have card_pos : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
        simp only [ne_eq, Nat.cast_eq_zero]
        exact Fintype.card_ne_zero
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      field_simp [card_pos]
    rw [avg_const]
    show c ∅ ^ 4 ≤ (c ∅ ^ 2) ^ 2
    ring_nf
    rfl
  | succ n ih =>
    -- Either activeVars c is empty (use base case) or pick an active variable i
    by_cases hempty : activeVars c = ∅
    · -- No active variables: as in the case `n = 0`.
      have h_card' : (activeVars c).card ≤ 0 := by simp [hempty]
      -- When activeVars c = ∅, all c S = 0 except possibly c ∅
      have coeff_zero : ∀ S : Finset ι, S ≠ ∅ → c S = 0 := by
        intro S hS
        by_contra hne
        have : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        obtain ⟨i, hi⟩ := this
        have : i ∈ activeVars c := by
          unfold activeVars
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨S, hi, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      have sum_eq : ∀ x : Ω ι, (∑ S : Finset ι, (ρ^(S.card)) * c S * χ S x) = c ∅ := by
        intro x
        rw [Finset.sum_eq_single (∅ : Finset ι)]
        · simp only [Finset.card_empty, pow_zero, one_mul]
          unfold χ
          simp only [Finset.prod_empty, mul_one]
        · intro S _ hS
          by_cases h : S = ∅
          · contradiction
          · rw [coeff_zero S h, mul_zero, zero_mul]
        · intro h
          simp only [Finset.mem_univ, not_true_eq_false] at h
      have sum_sq_eq : (∑ S : Finset ι, c S ^ 2) = c ∅ ^ 2 := by
        rw [Finset.sum_eq_single (∅ : Finset ι)]
        · intro S _ hS
          by_cases h : S = ∅
          · contradiction
          · rw [coeff_zero S h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        · intro h
          simp only [Finset.mem_univ, not_true_eq_false] at h
      conv_lhs => arg 1; ext x; rw [sum_eq x]
      rw [sum_sq_eq]
      have avg_const : avg (fun x : Ω ι => c ∅ ^ 4) = c ∅ ^ 4 := by
        unfold avg
        have card_pos : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
          simp only [ne_eq, Nat.cast_eq_zero]
          exact Fintype.card_ne_zero
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        field_simp [card_pos]
      rw [avg_const]
      show c ∅ ^ 4 ≤ (c ∅ ^ 2) ^ 2
      ring_nf
      rfl
    · -- `activeVars c` nonempty: split along an active variable `i`
      have : (activeVars c).Nonempty := by
        rwa [Finset.nonempty_iff_ne_empty]
      obtain ⟨i, hi⟩ := this
      refine bonami_tensor_q4_inductive_step ρ hρ i c ?IH_even ?IH_odd
      -- `coeffEven i c` and `coeffOdd i c` have fewer active variables than `c`.
      case IH_even =>
        -- activeVars (coeffEven i c) ⊆ activeVars c \ {i}, so card decreases
        have h_smaller : (activeVars (coeffEven i c)).card ≤ n := by
          -- `i ∉ activeVars (coeffEven i c)` because `coeffEven i c T = 0` when `i ∈ T`
          have i_not_active : i ∉ activeVars (coeffEven i c) := by
            intro hi_contra
            unfold activeVars at hi_contra
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_contra
            obtain ⟨T, hT_mem, hT_ne⟩ := hi_contra
            unfold coeffEven at hT_ne
            by_cases h_i_in_T : i ∈ T
            · simp [h_i_in_T] at hT_ne
            · exact absurd hT_mem h_i_in_T
          have subset : activeVars (coeffEven i c) ⊆ activeVars c \ {i} := by
            intro j hj
            simp only [Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · -- `j ∈ activeVars c`
              unfold activeVars at hj ⊢
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              obtain ⟨T, hT_mem, hT_ne⟩ := hj
              unfold coeffEven at hT_ne
              by_cases hi_in_T : i ∈ T
              · simp [hi_in_T] at hT_ne
              · simp [hi_in_T] at hT_ne
                exact Exists.intro T (And.intro hT_mem hT_ne)
            · -- `j ≠ i`
              intro j_eq_i
              subst j_eq_i
              exact i_not_active hj
          have : (activeVars (coeffEven i c)).card ≤ (activeVars c).card - 1 := by
            have card_sdiff : (activeVars c \ {i}).card = (activeVars c).card - 1 := by
              have hsub : {i} ⊆ activeVars c := Finset.singleton_subset_iff.mpr hi
              have : (activeVars c \ {i}).card = (activeVars c).card - ({i} ∩ activeVars c).card := Finset.card_sdiff
              rw [this]
              have : {i} ∩ activeVars c = {i} := Finset.inter_eq_left.mpr hsub
              rw [this, Finset.card_singleton]
            calc (activeVars (coeffEven i c)).card
              _ ≤ (activeVars c \ {i}).card := Finset.card_le_card subset
              _ = (activeVars c).card - 1 := card_sdiff
          omega
        exact @ih ι _ _ (coeffEven i c) h_smaller
      case IH_odd =>
        -- Similarly for coeffOdd
        have h_smaller : (activeVars (coeffOdd i c)).card ≤ n := by
          -- `i ∉ activeVars (coeffOdd i c)` because `coeffOdd i c T = 0` when `i ∈ T`
          have i_not_active : i ∉ activeVars (coeffOdd i c) := by
            intro hi_contra
            unfold activeVars at hi_contra
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_contra
            obtain ⟨T, hT_mem, hT_ne⟩ := hi_contra
            unfold coeffOdd at hT_ne
            by_cases h_i_in_T : i ∈ T
            · simp [h_i_in_T] at hT_ne
            · exact absurd hT_mem h_i_in_T
          have subset : activeVars (coeffOdd i c) ⊆ activeVars c \ {i} := by
            intro j hj
            simp only [Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · -- `j ∈ activeVars c`
              unfold activeVars at hj ⊢
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              obtain ⟨T, hT_mem, hT_ne⟩ := hj
              unfold coeffOdd at hT_ne
              by_cases hi_in_T : i ∈ T
              · simp [hi_in_T] at hT_ne
              · simp [hi_in_T] at hT_ne
                -- j ∈ T and coeffOdd i c T = c (insert i T) ≠ 0
                have j_in_insert : j ∈ insert i T := Finset.mem_insert_of_mem hT_mem
                exact Exists.intro (insert i T) (And.intro j_in_insert hT_ne)
            · -- `j ≠ i`
              intro j_eq_i
              subst j_eq_i
              exact i_not_active hj
          have : (activeVars (coeffOdd i c)).card ≤ (activeVars c).card - 1 := by
            have card_sdiff : (activeVars c \ {i}).card = (activeVars c).card - 1 := by
              have hsub : {i} ⊆ activeVars c := Finset.singleton_subset_iff.mpr hi
              have : (activeVars c \ {i}).card = (activeVars c).card - ({i} ∩ activeVars c).card := Finset.card_sdiff
              rw [this]
              have : {i} ∩ activeVars c = {i} := Finset.inter_eq_left.mpr hsub
              rw [this, Finset.card_singleton]
            calc (activeVars (coeffOdd i c)).card
              _ ≤ (activeVars c \ {i}).card := Finset.card_le_card subset
              _ = (activeVars c).card - 1 := card_sdiff
          omega
        exact @ih ι _ _ (coeffOdd i c) h_smaller

/-- The tensor Bonami inequality for `q = 4`: if `3ρ² ≤ 1`, then for every Walsh polynomial
`P = ∑_S ρ^|S| c(S) χ_S`, `avg (P⁴) ≤ (∑_S c(S)²)²`. It follows from the induction on active
variables in `bonami_tensor_q4_aux`. -/
lemma bonami_tensor_q4
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1)
  (c : Finset ι → ℝ) :
  avg (fun x => (∑ S : Finset ι, (ρ^(S.card)) * c S * χ S x)^4)
    ≤ (∑ S : Finset ι, (c S)^2)^2 := by
  apply bonami_tensor_q4_aux (activeVars c).card ρ hρ c (le_refl _)


/-! ### Hypercontractivity via Fourier -/

/-- The `(2,4)`-hypercontractive inequality on the uniform cube: if `3ρ² ≤ 1`, then
`avg |Tρ f|⁴ ≤ (avg |f|²)²`. The proof applies `bonami_tensor_q4` to the Fourier expansion of
`Tρ ρ f` and identifies the right-hand side with `(avg |f|²)²` by Parseval. -/
lemma hypercontractive_2_4
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (f : Ω ι → ℝ) :
  avg (fun x => |Tρ ρ f x|^4) ≤ (avg (fun x => (|f x|)^2))^2 := by
  classical
  -- Apply the tensor Bonami to Fourier coefficients
  have bon :
    avg (fun x => (∑ S : Finset ι, (ρ^(S.card)) * fhat f S * χ S x)^4)
      ≤ (∑ S : Finset ι, (fhat f S)^2)^2 :=
    bonami_tensor_q4 ρ hρ (fun S => fhat f S)

  -- Identify LHS with avg |Tρ f|^4
  have lhs_id :
    avg (fun x => (∑ S : Finset ι, (ρ^(S.card)) * fhat f S * χ S x)^4)
      = avg (fun x => |Tρ ρ f x|^4) := by
    congr 1
    funext x
    have h := fourier_expand (Tρ ρ f)
    have hcoef : ∀ S, fhat (Tρ ρ f) S = ρ^(S.card) * fhat f S := fhat_Tρ ρ f
    have : Tρ ρ f x = ∑ S : Finset ι, fhat (Tρ ρ f) S * χ S x := congrFun h x
    simp only [hcoef] at this
    rw [← this]
    rw [Even.pow_abs]
    norm_num

  -- Identify RHS with (avg |f|^2)^2 by Parseval
  have rhs_id :
    (∑ S : Finset ι, (fhat f S)^2)^2
      = (avg (fun x => (|f x|)^2))^2 := by
    congr 1
    have h := parseval_coeffs f
    have hip : ip f f = avg (fun x => f x ^ 2) := by
      unfold ip; congr 1; funext x; ring
    calc ∑ S : Finset ι, (fhat f S)^2
        = ip f f := h
      _ = avg (fun x => f x ^ 2) := hip
      _ = avg (fun x => (|f x|)^2) := by congr 1; funext x; exact (sq_abs _).symm

  calc avg (fun x => |Tρ ρ f x|^4)
      = avg (fun x => (∑ S : Finset ι, (ρ^(S.card)) * fhat f S * χ S x)^4) := lhs_id.symm
    _ ≤ (∑ S : Finset ι, (fhat f S)^2)^2 := bon
    _ = (avg (fun x => (|f x|)^2))^2 := rhs_id

end Boolean.Cube
