import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Slice.Influence.Coordinate
import Slice.Harmonic.CharacterNorm.PLike
import Boolean.Cube.Influence
import Boolean.Cube.Completeness
import Invariance.FKMW.L2Invariance.Diagonalization
import Invariance.FKMW.SimilarSlices.StepC
import Slice.Harmonic.NormComparison
import Invariance.FKMW.L2Invariance.PLike
import Slice.Harmonic.Derivative
import ForMathlib.Algebra.Order.AbsSubConvexComb
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Probability Slice Boolean

open BigOperators Real Slice.Fourier

variable {n : ℕ}

/-! # Coupling between adjacent slices

Tools for comparing a function on the `ℓ`-slice with one on the `(ℓ+1)`-slice, used in the
similar-slices argument of Filmus–Kindler–Mossel–Wimmer. Draw `S` uniformly from the
`ℓ`-slice and `i` uniformly from `Sᶜ`; then `S ∪ {i}` is uniform on the `(ℓ+1)`-slice
(`coupling_marginal_avg`). The file also contains:
* insertion and deletion of an element (`sliceInsert`, `sliceErase`) and the 0/1 indicator
  vectors of slices, with the identity expressing `F(1_S) - F(1_{S ∪ {i}})` as minus the
  discrete derivative `discreteDerivative F i` at `1_S` (`coupling_diff_eq_neg_derivative`);
* elementary facts about the averages `avg` and `avgOn` (monotonicity, triangle inequality,
  the Cauchy–Schwarz bound `avg_avgOn_abs_le_sqrt`);
* counting identities for slices avoiding a coordinate (`slice_not_mem_ratio`,
  `sum_slice_compl_swap`).
-/

/-! ### Coupling between adjacent slices

Couple the slices of sizes `ℓ` and `ℓ+1` as follows: sample `X` uniformly from the `ℓ`-subsets,
sample `i` uniformly from the `n - ℓ` elements not in `X`, and set `Y = X ∪ {i}`. Then
`X ~ ν_ℓ` and `Y ~ ν_{ℓ+1}`, and the coupling is used to bound `E[(f(X) - f(Y))²]`. -/

/-- The average of `f` over the `ℓ`-slice; equal to `avg f`. -/
noncomputable def sliceAvgSize (n ℓ : ℕ) (f : Slice n ℓ → ℝ) : ℝ :=
  avg f

/-! ### Generic `avg` monotonicity -/

lemma avg_le_avg_of_forall_le {α : Type*} [Fintype α] [Nonempty α] {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  classical
  unfold avg
  have hsum : (∑ x, f x) ≤ ∑ x, g x := by
    exact Finset.sum_le_sum (fun x _ => hfg x)
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos)
  exact (div_le_div_of_nonneg_right hsum (le_of_lt hcard_pos))


/-- avg is bounded by a constant if all values are bounded by that constant. -/
lemma avg_le_of_forall_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (hfc : ∀ x, f x ≤ c) :
    avg f ≤ c := by
  have h := avg_le_avg_of_forall_le (f := f) (g := fun _ => c) hfc
  have hconst : avg (fun _ : α => c) = c := by
    unfold avg
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos)
    field_simp
  rw [hconst] at h
  exact h

/-! ### Cube-slice evaluation helpers -/

/-- The 0/1 real vector of a Boolean point: `true ↦ 1`, `false ↦ 0`. -/
def boolToReal (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then 1 else 0

/-- The harmonic extension of `f` evaluated at the 0/1 vector of a Boolean point. -/
noncomputable def harmonicExtensionBool {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → Bool) : ℝ :=
  harmonicExtension f (boolToReal x)

/-- Setting coordinate `i` of `boolToReal x` to `1` is `boolToReal` of setting `x i` to `true`. -/
lemma boolToReal_update_one {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Function.update (boolToReal x) i 1 = boolToReal (Function.update x i true) := by
  ext j
  simp only [boolToReal, Function.update]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj]

/-- Setting coordinate `i` of `boolToReal x` to `0` is `boolToReal` of setting `x i` to `false`. -/
lemma boolToReal_update_zero {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Function.update (boolToReal x) i 0 = boolToReal (Function.update x i false) := by
  ext j
  simp only [boolToReal, Function.update]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj]

/-- At a Boolean point, the real discrete derivative `discreteDerivativeFn F i` agrees with
the Boolean discrete derivative of `F ∘ boolToReal`. -/
lemma discreteDerivativeFn_boolToReal_eq {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → Bool) :
    discreteDerivativeFn F i (boolToReal x) = discreteDerivativeBool (fun y => F (boolToReal y)) i x := by
  simp only [discreteDerivativeFn, discreteDerivativeBool]
  rw [boolToReal_update_one, boolToReal_update_zero]

/-- The 0/1 indicator vector `1_S ∈ ℝⁿ` of a slice element `S`. -/
def sliceIndicator {n ℓ : ℕ} (S : Slice n ℓ) : Fin n → ℝ := fun i => if i ∈ S.1 then 1 else 0

/-! ### Function difference under element insertion -/

/-- The `(ℓ+1)`-slice element `S ∪ {i}`, for `S` in the `ℓ`-slice and `i ∉ S`. -/
noncomputable def sliceInsert {n ℓ : ℕ} (S : Slice n ℓ) (i : Fin n) (hi : i ∉ S.1) :
    Slice n (ℓ + 1) :=
  ⟨insert i S.1, by rw [Finset.card_insert_of_notMem hi, S.2]⟩

/-- The `ℓ`-slice element `T \ {j}`, for `T` in the `(ℓ+1)`-slice and `j ∈ T`. -/
noncomputable def sliceErase {n ℓ : ℕ} (T : Slice n (ℓ + 1)) (j : Fin n) (hj : j ∈ T.1) :
    Slice n ℓ :=
  ⟨T.1.erase j, by rw [Finset.card_erase_of_mem hj, T.2]; rfl⟩

/-- The erased element `j` is not in `sliceErase T j hj`. -/
lemma sliceErase_not_mem {n ℓ : ℕ} (T : Slice n (ℓ + 1)) (j : Fin n) (hj : j ∈ T.1) :
    j ∉ (sliceErase T j hj).1 := Finset.notMem_erase j T.1

/-- Inserting `j` back into `T \ {j}` gives `T`. -/
lemma sliceInsert_sliceErase {n ℓ : ℕ} (T : Slice n (ℓ + 1)) (j : Fin n) (hj : j ∈ T.1) :
    sliceInsert (sliceErase T j hj) j (sliceErase_not_mem T j hj) = T := by
  ext1
  simp only [sliceInsert, sliceErase, Finset.insert_erase hj]

/-- Erasing `i` from `S ∪ {i}` gives `S`, for `i ∉ S`. -/
lemma sliceErase_sliceInsert {n ℓ : ℕ} (S : Slice n ℓ) (i : Fin n) (hi : i ∉ S.1) :
    sliceErase (sliceInsert S i hi) i (Finset.mem_insert_self i S.1) = S := by
  ext1
  simp only [sliceErase, sliceInsert, Finset.erase_insert hi]

/-- The 0/1 indicator vector of `S ∪ {i}`, as a function of `S` and `i`. -/
def sliceIndicatorInsert {n ℓ : ℕ} (S : Slice n ℓ) (i : Fin n) : Fin n → ℝ :=
  fun j => if j ∈ S.1 ∨ j = i then 1 else 0

/-- The indicator of `S ∪ {i}` is the indicator of `S` with coordinate `i` set to `1`. -/
lemma sliceIndicatorInsert_eq_update {n ℓ : ℕ} (S : Slice n ℓ) (i : Fin n) :
    sliceIndicatorInsert S i = Function.update (sliceIndicator S) i 1 := by
  ext j
  simp only [sliceIndicatorInsert, sliceIndicator, Function.update]
  by_cases hj : j = i
  · simp [hj]
  · simp only [hj, or_false]
    simp only [dite_eq_right not_false]

/-- For `i ∉ S`, `F(1_S) - F(1_{S ∪ {i}})` equals the difference of `F` at `1_S` with
coordinate `i` set to `0` and set to `1`, where `F` is the harmonic extension of `f`. -/
lemma harmonicExtension_diff_eq_derivative {n r ℓ : ℕ}
    (f : Slice n r → ℝ) (S : Slice n ℓ) (i : Fin n) (hi : i ∉ S.1) :
    harmonicExtension f (sliceIndicator S) - harmonicExtension f (sliceIndicatorInsert S i) =
    harmonicExtension f (Function.update (sliceIndicator S) i 0) -
    harmonicExtension f (Function.update (sliceIndicator S) i 1) := by
  -- `sliceIndicator S` vanishes at `i ∉ S`, so it equals its update at `i` with `0`.
  have h1 : sliceIndicator S = Function.update (sliceIndicator S) i 0 := by
    ext j
    simp only [sliceIndicator, Function.update]
    by_cases hj : j = i
    · simp [hj, hi]
    · simp [dite_eq_right hj]
  have h2 : sliceIndicatorInsert S i = Function.update (sliceIndicator S) i 1 :=
    sliceIndicatorInsert_eq_update S i
  rw [h1, h2]
  simp only [Function.update_idem]

/-! ### Discrete derivative and influence -/

/-- The discrete derivative of `F : (Fin n → ℝ) → ℝ` in direction `i`:
`∂_i F(x) = F(x with x_i = 1) - F(x with x_i = 0)`. -/
noncomputable def discreteDerivative {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  F (Function.update x i 1) - F (Function.update x i 0)

/-- `discreteDerivativeFn` and `discreteDerivative` agree (by definition). -/
lemma discreteDerivativeFn_eq_discreteDerivative {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) :
    discreteDerivativeFn F i x = discreteDerivative F i x := rfl

/-- For `i ∉ S`, the coupling difference `F(1_S) - F(1_{S ∪ {i}})` of the harmonic extension
`F` of `f` is `-∂_i F(1_S)`. -/
lemma coupling_diff_eq_neg_derivative {n r ℓ : ℕ}
    (f : Slice n r → ℝ) (S : Slice n ℓ) (i : Fin n) (hi : i ∉ S.1) :
    harmonicExtension f (sliceIndicator S) - harmonicExtension f (sliceIndicatorInsert S i) =
    -discreteDerivative (harmonicExtension f) i (sliceIndicator S) := by
  rw [harmonicExtension_diff_eq_derivative f S i hi]
  simp only [discreteDerivative, neg_sub]

/-- For `i ∉ S`, `(F(1_S) - F(1_{S ∪ {i}}))² = (∂_i F(1_S))²` for the harmonic extension `F`
of `f`. -/
lemma coupling_diff_sq_eq_derivative_sq {n r ℓ : ℕ}
    (f : Slice n r → ℝ) (S : Slice n ℓ) (i : Fin n) (hi : i ∉ S.1) :
    (harmonicExtension f (sliceIndicator S) - harmonicExtension f (sliceIndicatorInsert S i))^2 =
    (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2 := by
  rw [coupling_diff_eq_neg_derivative f S i hi]
  ring

/-! ### Averages over finite subsets

Elementary properties of `avgOn s f`, the average of `f` over a finite set `s` (defined as `0`
for empty `s`), and a Cauchy–Schwarz bound for an average of such averages. -/

/-- Congruence lemma for avgOn: if f and g agree on s, then avgOn s f = avgOn s g. -/
lemma avgOn_congr' {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (h : ∀ x ∈ s, f x = g x) : avgOn s f = avgOn s g := by
  unfold avgOn
  split_ifs with hc
  · rfl
  · congr 1
    exact Finset.sum_congr rfl h

/-- The average of the constant `c` over a nonempty set is `c`. -/
lemma avgOn_const_of_nonempty {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty) (c : ℝ) :
    avgOn s (fun _ => c) = c := by
  unfold avgOn
  have hne : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  rw [dite_eq_right hne]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm, mul_div_assoc]
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  rw [div_self hpos.ne']
  ring

/-- Triangle inequality for avgOn: |avgOn s f| ≤ avgOn s |f|. -/
lemma abs_avgOn_le_avgOn_abs {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    |avgOn s f| ≤ avgOn s (fun x => |f x|) := by
  unfold avgOn
  split_ifs with hc
  · simp
  · have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [abs_div, abs_of_nonneg (le_of_lt hs_pos)]
    apply div_le_div_of_nonneg_right _ (le_of_lt hs_pos)
    exact Finset.abs_sum_le_sum_abs _ _

/-- Linearity of avgOn: avgOn s (c * f) = c * avgOn s f. -/
lemma avgOn_const_mul {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) (f : α → ℝ) :
    avgOn s (fun x => c * f x) = c * avgOn s f := by
  unfold avgOn
  split_ifs with hc
  · ring
  · rw [← Finset.mul_sum]
    ring

/-- avgOn is monotone: if f ≤ g pointwise on s, then avgOn s f ≤ avgOn s g. -/
lemma avgOn_mono {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (h : ∀ x ∈ s, f x ≤ g x) : avgOn s f ≤ avgOn s g := by
  unfold avgOn
  split_ifs with hc
  · rfl
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum h

/-- Triangle inequality for an average of averages:
`|avg_a avgOn_{s a} f a| ≤ avg_a avgOn_{s a} |f a|`. -/
lemma abs_avg_avgOn_le {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (s : α → Finset β) (f : α → β → ℝ) :
    |avg (fun a => avgOn (s a) (f a))| ≤ avg (fun a => avgOn (s a) (fun b => |f a b|)) := by
  calc |avg (fun a => avgOn (s a) (f a))|
      ≤ avg (fun a => |avgOn (s a) (f a)|) := by
          unfold avg
          have hN : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
          rw [abs_div, abs_of_nonneg hN]
          apply div_le_div_of_nonneg_right _ hN
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ avg (fun a => avgOn (s a) (fun b => |f a b|)) := by
          apply avg_le_avg_of_mono
          intro a _
          exact abs_avgOn_le_avgOn_abs (s a) (f a)

/-- `avg_a avgOn_{s a} |f a| ≤ √(avg_a avgOn_{s a} (f a)²)`. -/
lemma avg_avgOn_abs_le_sqrt {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (s : α → Finset β) (f : α → β → ℝ) :
    avg (fun a => avgOn (s a) (fun b => |f a b|)) ≤
    Real.sqrt (avg (fun a => avgOn (s a) (fun b => (f a b)^2))) := by
  -- Apply Cauchy–Schwarz twice: first `avgOn_{s a} |f a| ≤ √(avgOn_{s a} (f a)²)` for each `a`,
  -- then `avg_a √X_a ≤ √(avg_a X_a)`.
  have h1 : ∀ a, avgOn (s a) (fun b => |f a b|) ≤
      Real.sqrt (avgOn (s a) (fun b => (f a b)^2)) := by
    intro a
    unfold avgOn
    split_ifs with hc
    · simp
    · have hs_pos : (0 : ℝ) < (s a).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have h_sum_nonneg : 0 ≤ ∑ b ∈ s a, |f a b| :=
        Finset.sum_nonneg (fun b _ => abs_nonneg _)
      have h_sq_nonneg : 0 ≤ ∑ b ∈ s a, (f a b)^2 :=
        Finset.sum_nonneg (fun b _ => sq_nonneg _)
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (s a) (fun b => |f a b|) (fun _ => (1 : ℝ))
      simp only [one_pow, Finset.sum_const, mul_one, nsmul_eq_mul] at hCS
      have h_abs_sq : ∀ b, |f a b| ^ 2 = (f a b) ^ 2 := fun b => sq_abs _
      simp only [h_abs_sq] at hCS
      rw [Real.le_sqrt (div_nonneg h_sum_nonneg (le_of_lt hs_pos))
          (div_nonneg h_sq_nonneg (le_of_lt hs_pos))]
      rw [div_pow, div_le_div_iff₀ (pow_pos hs_pos 2) hs_pos]
      calc (∑ b ∈ s a, |f a b|) ^ 2 * (s a).card
          ≤ (∑ b ∈ s a, (f a b) ^ 2) * (s a).card * (s a).card := by
              have := mul_le_mul_of_nonneg_right hCS (le_of_lt hs_pos)
              linarith
        _ = (∑ b ∈ s a, (f a b) ^ 2) * (s a).card ^ 2 := by ring
  have h2 : avg (fun a => avgOn (s a) (fun b => |f a b|)) ≤
      avg (fun a => Real.sqrt (avgOn (s a) (fun b => (f a b)^2))) := by
    apply avg_le_avg_of_mono
    intro a _
    exact h1 a
  calc avg (fun a => avgOn (s a) (fun b => |f a b|))
      ≤ avg (fun a => Real.sqrt (avgOn (s a) (fun b => (f a b)^2))) := h2
    _ ≤ Real.sqrt (avg (fun a => avgOn (s a) (fun b => (f a b)^2))) := by
        -- Cauchy–Schwarz: `(∑ √X_a)² ≤ N · ∑ X_a`.
        unfold avg
        have hN_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
        have hN_ne : (Fintype.card α : ℝ) ≠ 0 := hN_pos.ne'
        have h_sum_sqrt_nonneg : 0 ≤ ∑ a : α, Real.sqrt (avgOn (s a) (fun b => (f a b)^2)) :=
          Finset.sum_nonneg (fun a _ => Real.sqrt_nonneg _)
        have h_sum_nonneg : 0 ≤ ∑ a : α, avgOn (s a) (fun b => (f a b)^2) := by
          apply Finset.sum_nonneg
          intro a _
          apply avgOn_nonneg_of_nonneg
          intro b _
          exact sq_nonneg _
        rw [Real.le_sqrt (div_nonneg h_sum_sqrt_nonneg (le_of_lt hN_pos))
            (div_nonneg h_sum_nonneg (le_of_lt hN_pos))]
        rw [div_pow, div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
        have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
          (fun a => Real.sqrt (avgOn (s a) (fun b => (f a b)^2)))
          (fun _ => (1 : ℝ))
        simp only [one_pow, Finset.sum_const, Finset.card_univ, mul_one, nsmul_eq_mul] at hCS
        have h_sq_sqrt : ∀ a, Real.sqrt (avgOn (s a) (fun b => (f a b)^2)) ^ 2 =
            avgOn (s a) (fun b => (f a b)^2) := by
          intro a
          rw [sq_sqrt]
          apply avgOn_nonneg_of_nonneg
          intro b _
          exact sq_nonneg _
        simp only [h_sq_sqrt] at hCS
        calc (∑ a : α, Real.sqrt (avgOn (s a) (fun b => (f a b)^2))) ^ 2 * Fintype.card α
            ≤ (∑ a : α, avgOn (s a) (fun b => (f a b)^2)) * Fintype.card α * Fintype.card α := by
                have := mul_le_mul_of_nonneg_right hCS (le_of_lt hN_pos)
                linarith
          _ = (∑ a : α, avgOn (s a) (fun b => (f a b)^2)) * (Fintype.card α : ℝ) ^ 2 := by ring

/-- The complement of a slice S has cardinality n - ℓ. -/
lemma slice_compl_card {n ℓ : ℕ} (S : Slice n ℓ) :
    (S.1ᶜ : Finset (Fin n)).card = n - ℓ := by
  rw [Finset.card_compl, Fintype.card_fin, S.2]

/-- The complement of a slice is nonempty when ℓ < n. -/
lemma slice_compl_nonempty {n ℓ : ℕ} (S : Slice n ℓ) (hℓn : ℓ < n) :
    (S.1ᶜ : Finset (Fin n)).Nonempty := by
  rw [← Finset.card_pos, slice_compl_card]
  omega

/-! ### Coupling marginal identity

The pair `(S, i)` with `S` uniform on the `ℓ`-slice and `i` uniform on `Sᶜ` makes `T = S ∪ {i}`
uniform on the `(ℓ+1)`-slice:
  `avg_T f(T) = avg_S avgOn_{i ∈ Sᶜ} f(S ∪ {i})`.
Each `(ℓ+1)`-slice element `T` arises from exactly `ℓ+1` pairs (`S = T \ {j}`, `i = j` for
`j ∈ T`), and `(ℓ+1) / (C(n,ℓ) · (n-ℓ)) = 1/C(n,ℓ+1)`. -/

/-- The indicator vector of `sliceInsert S i hi` is `sliceIndicatorInsert S i`. -/
lemma sliceInsert_indicator_eq {n ℓ : ℕ} (S : Slice n ℓ) (i : Fin n) (hi : i ∉ S.1) :
    sliceIndicator (sliceInsert S i hi) = sliceIndicatorInsert S i := by
  ext j
  simp only [sliceIndicator, sliceInsert, sliceIndicatorInsert, Finset.mem_insert]
  by_cases hji : j = i
  · simp [hji]
  · simp [hji]

/-- Double counting: `∑_S ∑_{i ∉ S} f(S ∪ {i}) = (ℓ+1) · ∑_T f(T)`, the sums over the `ℓ`-slice
and the `(ℓ+1)`-slice.

Each `T` arises from exactly `ℓ+1` pairs `(S, i)`: for each `j ∈ T`, take `S = T \ {j}`,
`i = j`. -/
lemma sum_sliceInsert_eq_mul_sum {n ℓ : ℕ}
    (f : Slice n (ℓ + 1) → ℝ) :
    ∑ S : Slice n ℓ, ∑ i ∈ (S.1ᶜ : Finset (Fin n)),
      (if hi : i ∉ S.1 then f (sliceInsert S i hi) else 0) =
    (ℓ + 1) * ∑ T : Slice n (ℓ + 1), f T := by
  -- RHS = (ℓ+1) * ∑_T f(T) = ∑_T ∑_{j∈T} f(T)
  have hrhs_eq : (ℓ + 1) * ∑ T : Slice n (ℓ + 1), f T =
      ∑ T : Slice n (ℓ + 1), ∑ _j ∈ T.1, f T := by
    rw [mul_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.sum_const, T.2]
    ring
  rw [hrhs_eq]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  -- Bijection between pairs `(S, i ∈ Sᶜ)` and pairs `(T, j ∈ T)`: `(S, i) ↦ (S ∪ {i}, i)`, with
  -- inverse `(T, j) ↦ (T \ {j}, j)`.
  refine Finset.sum_bij'
    (fun x hx =>
      have hi : x.2 ∉ x.1.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hx).2
      ⟨sliceInsert x.1 x.2 hi, x.2⟩)
    (fun y hy =>
      have hj : y.2 ∈ y.1.1 := (Finset.mem_sigma.mp hy).2
      ⟨sliceErase y.1 y.2 hj, y.2⟩)
    (fun x hx => by
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
      exact Finset.mem_insert_self x.2 x.1.1)
    (fun y hy => by
      have hj : y.2 ∈ y.1.1 := (Finset.mem_sigma.mp hy).2
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and]
      exact sliceErase_not_mem y.1 y.2 hj)
    (fun x hx => by
      have hi : x.2 ∉ x.1.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hx).2
      ext1
      · exact sliceErase_sliceInsert x.1 x.2 hi
      · rfl)
    (fun y hy => by
      have hj : y.2 ∈ y.1.1 := (Finset.mem_sigma.mp hy).2
      ext1
      · exact sliceInsert_sliceErase y.1 y.2 hj
      · rfl)
    (fun x hx => by
      have hi : x.2 ∉ x.1.1 := Finset.mem_compl.mp (Finset.mem_sigma.mp hx).2
      simp only [dite_eq_left hi])

/-- Coupling marginal identity, for `ℓ < n`: the average of `f` over the `(ℓ+1)`-slice equals
`avg_S avgOn_{i ∈ Sᶜ} f(S ∪ {i})`, the average over the coupling. -/
lemma coupling_marginal_avg {n ℓ : ℕ} (hℓn : ℓ < n)
    (f : Slice n (ℓ + 1) → ℝ) :
    avg f = avg (fun S : Slice n ℓ =>
      avgOn (S.1ᶜ : Finset (Fin n)) (fun i =>
        if hi : i ∉ S.1 then f (sliceInsert S i hi) else 0)) := by
  -- Double counting (`sum_sliceInsert_eq_mul_sum`): each `T` is counted `ℓ+1` times on the right.
  -- Left side: `(∑_T f(T)) / C(n,ℓ+1)`. Right side:
  -- `(1/C(n,ℓ)) · ∑_S (1/(n-ℓ)) · ∑_{i∈Sᶜ} f(S∪{i}) = (ℓ+1) · ∑_T f(T) / (C(n,ℓ)·(n-ℓ))`,
  -- and `C(n,ℓ+1)·(ℓ+1) = C(n,ℓ)·(n-ℓ)`.
  classical
  have hℓ_le : ℓ ≤ n := Nat.le_of_lt hℓn
  have hℓ1_le : ℓ + 1 ≤ n := hℓn
  have hcard_ℓ_pos : 0 < Fintype.card (Slice n ℓ) := card_slice_pos hℓ_le
  have hcard_ℓ1_pos : 0 < Fintype.card (Slice n (ℓ + 1)) := card_slice_pos hℓ1_le
  have hcard_ℓ_ne : (Fintype.card (Slice n ℓ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_ℓ_pos)
  have hcard_ℓ1_ne : (Fintype.card (Slice n (ℓ + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_ℓ1_pos)
  have hnmℓ_pos : 0 < n - ℓ := Nat.sub_pos_of_lt hℓn
  have hnmℓ_ne : (n - ℓ : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp hnmℓ_pos
  have hnmℓ_ne' : ((n - ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnmℓ_ne
  have hℓ1_ne : (ℓ + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero ℓ
  have hℓ1_ne' : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ1_ne
  have hcompl_card : ∀ S : Slice n ℓ, (S.1ᶜ : Finset (Fin n)).card = n - ℓ := by
    intro S; rw [Finset.card_compl]; simp only [Fintype.card_fin, S.2]
  have hcompl_ne : ∀ S : Slice n ℓ, (S.1ᶜ : Finset (Fin n)).card ≠ 0 := by
    intro S; rw [hcompl_card S]; exact hnmℓ_ne
  have havgOn_expand : ∀ S : Slice n ℓ,
      avgOn (S.1ᶜ : Finset (Fin n)) (fun i => if hi : i ∉ S.1 then f (sliceInsert S i hi) else 0) =
      (∑ i ∈ S.1ᶜ, if hi : i ∉ S.1 then f (sliceInsert S i hi) else 0) / (n - ℓ) := by
    intro S
    unfold avgOn
    have hne : ¬((S.1ᶜ : Finset (Fin n)).card = 0) := hcompl_ne S
    rw [dite_eq_right hne, hcompl_card S]
    congr 1
    exact (Nat.cast_sub hℓ_le : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ))
  simp_rw [havgOn_expand]
  have hdouble := sum_sliceInsert_eq_mul_sum f
  have hbinom : Nat.choose n (ℓ + 1) * (ℓ + 1) = Nat.choose n ℓ * (n - ℓ) :=
    Nat.choose_succ_right_eq n ℓ
  have hbinom_real : (Nat.choose n (ℓ + 1) : ℝ) * (ℓ + 1) = (Nat.choose n ℓ : ℝ) * (n - ℓ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hbinom
    simp only [Nat.cast_mul] at this
    convert this using 2
    · simp only [Nat.cast_add, Nat.cast_one]
    · exact (Nat.cast_sub hℓ_le).symm
  have hcard_ℓ : Fintype.card (Slice n ℓ) = Nat.choose n ℓ := card_slice n ℓ
  have hcard_ℓ1 : Fintype.card (Slice n (ℓ + 1)) = Nat.choose n (ℓ + 1) := card_slice n (ℓ + 1)
  have hchoose_ℓ_pos : 0 < Nat.choose n ℓ := Nat.choose_pos hℓ_le
  have hchoose_ℓ1_pos : 0 < Nat.choose n (ℓ + 1) := Nat.choose_pos hℓ1_le
  have hchoose_ℓ_ne : (Nat.choose n ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_ℓ_pos.ne'
  have hchoose_ℓ1_ne : (Nat.choose n (ℓ + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_ℓ1_pos.ne'
  have hnmℓ_real_ne : ((n : ℝ) - ℓ) ≠ 0 := by
    rw [← Nat.cast_sub hℓ_le]; exact hnmℓ_ne'
  unfold avg
  rw [hcard_ℓ, hcard_ℓ1]
  have hrhs_eq : (∑ S : Slice n ℓ,
        (∑ i ∈ (S.1ᶜ : Finset (Fin n)), if hi : i ∉ S.1 then f (sliceInsert S i hi) else 0) / (↑n - ↑ℓ)) /
      ↑(Nat.choose n ℓ) =
      (∑ S : Slice n ℓ, ∑ i ∈ (S.1ᶜ : Finset (Fin n)), if hi : i ∉ S.1 then f (sliceInsert S i hi) else 0) /
      ((↑n - ↑ℓ) * ↑(Nat.choose n ℓ)) := by
    rw [← Finset.sum_div]
    rw [div_div]
  rw [hrhs_eq]
  have hℓ1_cast : (↑(ℓ + 1) : ℝ) = (↑ℓ : ℝ) + 1 := by simp [Nat.cast_add]
  have h_key : (∑ T : Slice n (ℓ + 1), f T) / ↑(Nat.choose n (ℓ + 1)) =
      (∑ S : Slice n ℓ, ∑ i ∈ (S.1ᶜ : Finset (Fin n)),
        if hi : i ∉ S.1 then f (sliceInsert S i hi) else 0) /
      ((↑n - ↑ℓ) * ↑(Nat.choose n ℓ)) := by
    have hne : (↑ℓ : ℝ) + 1 ≠ 0 := by rw [← hℓ1_cast]; exact hℓ1_ne'
    have h1 : (∑ T : Slice n (ℓ + 1), f T) / ↑(Nat.choose n (ℓ + 1)) =
        ((↑ℓ + 1) * ∑ T : Slice n (ℓ + 1), f T) / ((↑ℓ + 1) * ↑(Nat.choose n (ℓ + 1))) := by
      rw [← mul_div_mul_left _ _ hne]
    rw [h1]
    have hdenom : ((↑ℓ : ℝ) + 1) * ↑(Nat.choose n (ℓ + 1)) = ((↑n : ℝ) - ↑ℓ) * ↑(Nat.choose n ℓ) := by
      calc ((↑ℓ : ℝ) + 1) * ↑(Nat.choose n (ℓ + 1))
          = (Nat.choose n (ℓ + 1) : ℝ) * ((↑ℓ : ℝ) + 1) := by ring
        _ = ↑(Nat.choose n (ℓ + 1) * (ℓ + 1)) := by simp [Nat.cast_mul]
        _ = ↑(Nat.choose n ℓ * (n - ℓ)) := by rw [hbinom]
        _ = (Nat.choose n ℓ : ℝ) * (n - ℓ : ℕ) := by simp [Nat.cast_mul]
        _ = ((↑n : ℝ) - ↑ℓ) * ↑(Nat.choose n ℓ) := by rw [Nat.cast_sub hℓ_le]; ring
    rw [hdenom]
    congr 1
    rw [← hℓ1_cast]
    convert hdouble.symm using 3
  exact h_key

/-! ### Slices avoiding a coordinate

Counting identities for the slices that do not contain a fixed coordinate `i`: their proportion
is `(n-ℓ)/n`, and summing over `S` and `i ∉ S` is the same as summing over `i` and the slices
avoiding `i`. -/

/-- The binomial identity `C(n-1, ℓ) · n = C(n, ℓ) · (n - ℓ)` for `ℓ < n`. -/
lemma choose_mul_eq (n ℓ : ℕ) (hℓn : ℓ < n) :
    Nat.choose (n - 1) ℓ * n = Nat.choose n ℓ * (n - ℓ) := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt hℓn)
  have := Nat.choose_mul_succ_eq (n - 1) ℓ
  simp only [hn1] at this
  exact this

/-- `C(n-1, ℓ) / C(n, ℓ) = (n-ℓ)/n` for `0 < n` and `ℓ < n`: the proportion of `ℓ`-slices
avoiding a fixed coordinate. -/
lemma slice_not_mem_ratio (n ℓ : ℕ) (hn : 0 < n) (hℓn : ℓ < n) :
    (Nat.choose (n - 1) ℓ : ℝ) / (Nat.choose n ℓ : ℝ) = (n - ℓ : ℝ) / n := by
  have hℓn' : ℓ ≤ n := le_of_lt hℓn
  have hchoose_pos : 0 < Nat.choose n ℓ := Nat.choose_pos hℓn'
  have hchoose_ne : (Nat.choose n ℓ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hchoose_pos)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hformula := choose_mul_eq n ℓ hℓn
  have h : (Nat.choose (n - 1) ℓ : ℝ) * n = (Nat.choose n ℓ : ℝ) * (n - ℓ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hformula
    simp only [Nat.cast_mul] at this
    convert this using 2
    exact (Nat.cast_sub hℓn').symm
  field_simp
  linarith [h]

/-- Exchange of sums: `∑_S ∑_{i ∉ S} g(S, i) = ∑_i ∑_S 1_{i ∉ S} g(S, i)` over the `ℓ`-slice. -/
lemma sum_slice_compl_swap {n ℓ : ℕ} (g : Slice n ℓ → Fin n → ℝ) :
    ∑ S : Slice n ℓ, ∑ i ∈ (S.1ᶜ : Finset (Fin n)), g S i =
    ∑ i : Fin n, ∑ S : Slice n ℓ, if i ∉ S.1 then g S i else 0 := by
  have h1 : ∀ S : Slice n ℓ, ∑ i ∈ (S.1ᶜ : Finset (Fin n)), g S i =
      ∑ i : Fin n, if i ∉ S.1 then g S i else 0 := by
    intro S
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    · intros; rfl
  simp_rw [h1]
  exact Finset.sum_comm

/-- For `0 < ℓ ≤ n`, the number of `ℓ`-slices not containing `i` is `(n-ℓ)/n` times the number
of all `ℓ`-slices (`card_slices_without_coord_eq_prob_times_total`). -/
lemma card_slices_not_mem_real {n ℓ : ℕ} (hℓ_pos : 0 < ℓ) (hℓn : ℓ ≤ n) (i : Fin n) :
    ((Finset.univ.filter (fun S : Slice n ℓ => i ∉ S.1)).card : ℝ) =
    ((n - ℓ : ℕ) : ℝ) / (n : ℝ) * (Fintype.card (Slice n ℓ) : ℝ) :=
  card_slices_without_coord_eq_prob_times_total hℓ_pos hℓn i


end Invariance.FKMW
