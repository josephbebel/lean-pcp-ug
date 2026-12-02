import Boolean.Noise.Coordinate
import Mathlib.Algebra.BigOperators.Field

/-!
# Conditional expectation operators on the Boolean cube

This file defines:
- `C₁ i`: equal-weight averaging along coordinate `i`;
- `C_S`: iterated conditional expectation over the coordinates in `S`;
- `C₁ρ i` and `C_Sρ`: the weighted (noise) versions, `C₁ρ ρ i = Tρ_coord ρ i`;
- `Tρ_on S`: noise applied only to the coordinates in `S`.

Main properties:
- the `C₁ i` commute, so `C_S` is independent of the order of the coordinates;
- `C_S` preserves averages, `avg (C_S f) = avg f`, and `C_univ f` is the constant `avg f`;
- Jensen: `(C_S u)² ≤ C_S (u²)` pointwise, and `avg (C_Sρ u)² ≤ avg (C_S (u²))` for `|ρ| ≤ 1`;
- the two-point `2 → 4` inequality `two_point_2_4` for `3ρ² ≤ 1`, and its conditional and
  global forms along one coordinate (`coord_hc_conditional`, `coord_hc_global`);
- `Tρ_on S = C_Sρ S`.

These are the ingredients for tensorizing the one-coordinate `2 → 4` inequality of
`Boolean.Noise.Coordinate`; the file ends with the per-coordinate step
`fourth_moment_nonincreasing_step`.
-/

namespace Boolean.Cube
noncomputable section
open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equal-weight averaging (conditional expectation) along coordinate `i`:
`(C₁ i f)(x) = (f(x) + f(flip_i x)) / 2`. -/
noncomputable def C₁ (i : ι) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => (f x + f (flipAt i x)) / 2

notation "C[" i "]" => C₁ i

omit [Fintype ι] in
@[simp] lemma C₁_def (i : ι) (f : Ω ι → ℝ) (x : Ω ι) :
  C₁ i f x = (f x + f (flipAt i x)) / 2 := rfl

omit [Fintype ι] in
@[simp] lemma C₁_self (i : ι) (f : Ω ι → ℝ) :
  C₁ i (C₁ i f) = C₁ i f := by
  funext x; simp [C₁, add_comm]

lemma C₁_avg_preserve (i : ι) (f : Ω ι → ℝ) :
  avg (C₁ i f) = avg f := by
  classical
  have sum_eq : ∑ x, C₁ i f x = ∑ x, f x := by
    have h1 := sum_symm_by_involution (flipAt i) (flipAt_involutive i) (fun x => C₁ i f x)
    have h2 : ∀ x, C₁ i f x + C₁ i f (flipAt i x) = f x + f (flipAt i x) := by
      intro x
      simp only [C₁, flipAt_twice]
      ring
    have h3 : ∑ x, (f x + f (flipAt i x)) = 2 * ∑ x, f x := by
      have : ∑ x, f (flipAt i x) = ∑ x, f x := by
        exact Fintype.sum_bijective (flipAt i) (Function.Involutive.bijective (flipAt_involutive i))
          _ _ (fun _ => rfl)
      calc ∑ x, (f x + f (flipAt i x))
          = ∑ x, f x + ∑ x, f (flipAt i x) := by rw [Finset.sum_add_distrib]
        _ = ∑ x, f x + ∑ x, f x := by rw [this]
        _ = 2 * ∑ x, f x := by ring
    calc ∑ x, C₁ i f x
        = (1/2) * ∑ x, (C₁ i f x + C₁ i f (flipAt i x)) := h1
      _ = (1/2) * ∑ x, (f x + f (flipAt i x)) := by simp only [h2]
      _ = (1/2) * (2 * ∑ x, f x) := by rw [h3]
      _ = ∑ x, f x := by ring
  simp only [avg, sum_eq]

omit [Fintype ι] in
lemma C₁_comm (i j : ι) (f : Ω ι → ℝ) :
  C₁ i (C₁ j f) = C₁ j (C₁ i f) := by
  by_cases hij : i = j
  · rw [hij]
  · -- for `i ≠ j` the flips `flipAt i` and `flipAt j` commute
    funext x
    simp only [C₁]
    have comm : flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
      ext k
      simp only [flipAt, Function.update]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki hkj
        contradiction
      · subst hki
        simp [hkj]
      · subst hkj
        simp [hki]
      · simp [hki, hkj]
    rw [comm]
    ring

instance : RightCommutative (fun (g : Ω ι → ℝ) (i : ι) => C₁ i g) where
  right_comm g i j := (C₁_comm i j g).symm

/-- Iterated conditional expectation over a set of coordinates `S`.
The result is independent of the order in which coordinates are processed
since `C₁` operations commute. -/
noncomputable def C_S (S : Finset ι) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  Multiset.foldl (fun g i => C₁ i g) f S.val

omit [Fintype ι] in
@[simp] lemma C_S_empty (f : Ω ι → ℝ) : C_S (∅ : Finset ι) f = f := by
  classical
  simp [C_S]

omit [Fintype ι] in
/-- `C₁ i` commutes with folding over a multiset of other `C₁` operations. -/
lemma C₁_foldl_comm (i : ι) (s : Multiset ι) (g : Ω ι → ℝ) :
  Multiset.foldl (fun (f : Ω ι → ℝ) (j : ι) => C₁ j f) (C₁ i g) s =
  C₁ i (Multiset.foldl (fun (f : Ω ι → ℝ) (j : ι) => C₁ j f) g s) := by
  induction s using Multiset.induction generalizing g with
  | empty => rfl
  | cons a s ih =>
    simp only [Multiset.foldl_cons]
    rw [C₁_comm a i g, ih]

omit [Fintype ι] in
/-- Inserting a fresh coordinate: `C_S (insert i S) = C₁ i ∘ C_S S` when `i ∉ S`. -/
lemma C_insert (S : Finset ι) (i : ι) (hi : i ∉ S) (f : Ω ι → ℝ) :
  C_S (insert i S) f = C₁ i (C_S S f) := by
  classical
  unfold C_S
  rw [Finset.insert_val_of_notMem hi, Multiset.foldl_cons]
  exact C₁_foldl_comm i S.val f

/-- Conditional expectation preserves the global average: `avg (C_S f) = avg f`. -/
lemma C_S_avg_preserve (S : Finset ι) (f : Ω ι → ℝ) :
  avg (C_S S f) = avg f := by
  classical
  refine S.induction_on ?h0 ?hstep
  · simp [C_S, avg]
  · intro i S hi IH
    rw [C_insert S i hi, C₁_avg_preserve, IH]

omit [Fintype ι] in
/-- `C₁ i f` is invariant under flipping coordinate `i`. -/
lemma C₁_flip_invariant (i : ι) (g : Ω ι → ℝ) :
  ∀ x, C₁ i g (flipAt i x) = C₁ i g x := by
  intro x; simp [C₁, add_comm]

/-- Conditioning on all coordinates yields the constant function with value `avg f`. -/
lemma C_univ_const (f : Ω ι → ℝ) :
  C_S (Finset.univ : Finset ι) f = fun _ => avg f := by
  classical
  have inv : ∀ i x,
      C_S (Finset.univ : Finset ι) f (flipAt i x)
        = C_S (Finset.univ : Finset ι) f x := by
    intro i x
    -- commute `C₁ i` to the front via `insert/erase`
    have hi : i ∉ Finset.erase Finset.univ i := by simp
    have heq : Finset.univ = insert i (Finset.univ.erase i) := (Finset.insert_erase (Finset.mem_univ i)).symm
    conv_lhs => rw [heq]
    conv_rhs => rw [heq]
    rw [C_insert _ i hi, C₁_flip_invariant]
  -- flip-invariance in every coordinate makes the function constant on the cube
  have const : ∀ x y, C_S (Finset.univ : Finset ι) f x = C_S (Finset.univ : Finset ι) f y := by
    intro x y
    -- induction on `S`: some `z` has the same value as `x` and agrees with `y` on `S`
    suffices ∀ (S : Finset ι), ∃ z, C_S Finset.univ f x = C_S Finset.univ f z ∧ ∀ i ∈ S, z i = y i by
      obtain ⟨z, hxz, hz⟩ := this Finset.univ
      rw [hxz]
      congr 1
      ext i
      exact hz i (Finset.mem_univ i)
    intro S
    refine S.induction_on ?_ ?_
    · exact ⟨x, rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    · intro a S' ha IH
      obtain ⟨w, hxw, hw⟩ := IH
      -- take `z = w` if `w a = y a`, and `z = flipAt a w` otherwise
      by_cases h : w a = y a
      · use w
        refine ⟨hxw, fun i hi => ?_⟩
        simp only [Finset.mem_insert] at hi
        cases hi with
        | inl heq => subst heq; exact h
        | inr hmem => exact hw i hmem
      · use flipAt a w
        constructor
        · rw [hxw, inv a w]
        · intro i hi
          simp only [Finset.mem_insert] at hi
          cases hi with
          | inl heq =>
            rw [heq]
            simp [flipAt]
            cases hw_val : w a <;> cases hy_val : y a
            · rw [hw_val, hy_val] at h; contradiction
            · rfl
            · rfl
            · rw [hw_val, hy_val] at h; contradiction
          | inr hmem =>
            have hne : i ≠ a := fun heq => ha (heq ▸ hmem)
            simp [flipAt, hne]
            exact hw i hmem
  -- a constant function equals its average
  funext x
  have hx : C_S (Finset.univ : Finset ι) f x = avg (C_S (Finset.univ : Finset ι) f) := by
    rw [avg]
    have : ∀ y, C_S (Finset.univ : Finset ι) f y = C_S (Finset.univ : Finset ι) f x := fun y => (const x y).symm
    simp only [this]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ : Finset (Ω ι)).card = Fintype.card (Ω ι) := Finset.card_univ
    rw [hcard]
    field_simp
  rw [hx, C_S_avg_preserve]

/-- Noise operator restricted to coordinates in `S`: `Tρ_on S = ⊗_{i ∈ S} T_{ρ,i}`. -/
noncomputable def Tρ_on (ρ : ℝ) (S : Finset ι) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  S.toList.foldl (fun g i => Tρ_coord ρ i g) f

@[simp] lemma Tρ_on_univ (ρ : ℝ) (f : Ω ι → ℝ) :
  Tρ_on ρ (Finset.univ : Finset ι) f = Tρ ρ f := rfl

omit [Fintype ι] in
/-- `C₁` is monotone: if `u ≤ v` pointwise, then `C₁ i u ≤ C₁ i v` pointwise. -/
lemma C₁_mono (i : ι) {u v : Ω ι → ℝ}
  (h : ∀ x, u x ≤ v x) : ∀ x, C₁ i u x ≤ C₁ i v x := by
  intro x
  simp only [C₁]
  have hx  := h x
  have hxf := h (flipAt i x)
  have hadd := add_le_add hx hxf
  linarith

/-- Weighted two-point averaging on coordinate `i`:
`(C₁ρ i u)(x) = ((1+ρ)/2) · u(x) + ((1-ρ)/2) · u(flip_i x)`.
It is `Tρ_coord ρ i` by definition (`Tρ_coord_eq_C₁ρ`), viewed as a weighted conditional
expectation. -/
noncomputable def C₁ρ (ρ : ℝ) (i : ι) (u : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => ((1 + ρ) / 2) * u x + ((1 - ρ) / 2) * u (flipAt i x)

omit [Fintype ι] in
/-- **Pointwise Jensen** for the weighted noise on coordinate `i`:
`(T_{ρ,i} h)² ≤ C₁ρ i (h²)` when `|ρ| ≤ 1`. -/
lemma Tρ_coord_sq_le_C₁ρ
  (ρ : ℝ) (hρ : |ρ| ≤ 1) (i : ι) (h : Ω ι → ℝ) :
  ∀ x, (Tρ_coord ρ i h x)^2 ≤ C₁ρ ρ i (fun y => (h y)^2) x := by
  intro x
  set α : ℝ := (1 + ρ) / 2
  set β : ℝ := (1 - ρ) / 2
  have hαβ0 : 0 ≤ α ∧ 0 ≤ β := by
    rcases abs_le.mp hρ with ⟨h₁, h₂⟩
    constructor
    · show 0 ≤ α; unfold α; linarith
    · show 0 ≤ β; unfold β; linarith
  have Tρ_expand : Tρ_coord ρ i h x = α * h x + β * h (flipAt i x) := by
    simp [Tρ_coord, α, β]
  have jensen : (α * h x + β * h (flipAt i x))^2
                 ≤ α * (h x)^2 + β * (h (flipAt i x))^2 := by
    -- the gap `RHS - LHS` is `αβ (a-b)² ≥ 0`
    have : α * (h x)^2 + β * (h (flipAt i x))^2
            - (α * h x + β * h (flipAt i x))^2
          = (α * β) * (h x - h (flipAt i x))^2 := by ring
    have hαβ_nonneg : 0 ≤ α * β := mul_nonneg hαβ0.1 hαβ0.2
    have hsq : 0 ≤ (h x - h (flipAt i x))^2 := sq_nonneg _
    have := mul_nonneg hαβ_nonneg hsq
    linarith
  simpa [Tρ_expand, C₁ρ, α, β]

omit [Fintype ι] in
/-- **Pointwise Jensen** for `C₁`: `(C₁ i u)² ≤ C₁ i (u²)` (convexity of squaring). -/
lemma C₁_pointwise_Jensen (i : ι) (u : Ω ι → ℝ) :
  ∀ x, (C₁ i u x)^2 ≤ C₁ i (fun y => (u y)^2) x := by
  intro x
  have : ((u x + u (flipAt i x)) / 2)^2 ≤ ((u x)^2 + (u (flipAt i x))^2) / 2 := by
    -- ((a+b)/2)^2 ≤ (a^2+b^2)/2
    nlinarith [sq_nonneg (u x - u (flipAt i x))]
  simpa [C₁]

/-- Cauchy-Schwarz with involution symmetry: `avg (g · g ∘ flip_i) ≤ avg (g²)`. -/
lemma avg_cauchy_schwarz_involution (i : ι) (g : Ω ι → ℝ) :
  avg (fun x => g x * g (flipAt i x)) ≤ avg (fun x => (g x)^2) := by
  classical
  -- expand `avg (g - g ∘ flip_i)² ≥ 0`
  have nonneg : 0 ≤ avg (fun x => (g x - g (flipAt i x))^2) := by
    apply mul_nonneg
    · apply div_nonneg; norm_num
      exact Nat.cast_nonneg _
    · apply Finset.sum_nonneg
      intro x _
      exact sq_nonneg _
  have expand : avg (fun x => (g x - g (flipAt i x))^2)
                = avg (fun x => (g x)^2) + avg (fun x => (g (flipAt i x))^2)
                  - 2 * avg (fun x => g x * g (flipAt i x)) := by
    simp only [avg, sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sub_add_eq_add_sub]
    rw [show ∑ x, 2 * g x * g (flipAt i x) = 2 * ∑ x, g x * g (flipAt i x) by
          rw [Finset.mul_sum]; simp [mul_assoc]]
    rw [mul_sub_left_distrib]
    rw [mul_add]
    rw [mul_comm (1 / _) (2 * _), mul_assoc]
    congr 1
    ring
  have symm : avg (fun x => (g (flipAt i x))^2) = avg (fun x => (g x)^2) := by
    simp only [avg]
    congr 1
    exact Fintype.sum_bijective (flipAt i) (Function.Involutive.bijective (flipAt_involutive i))
      _ _ (fun _ => rfl)
  rw [expand, symm] at nonneg
  linarith

/-- **Averaged Jensen inequality**: `avg (C₁ i h)² ≤ avg (C₁ i (h²))`.
The square of the conditional expectation is bounded by the conditional expectation of the square. -/
lemma jensen_pair_sq (i : ι) (h : Ω ι → ℝ) :
  avg (fun x => (C₁ i h x)^2) ≤ avg (fun x => C₁ i (fun y => (h y)^2) x) := by
  classical
  have step : ∀ x, ((h x + h (flipAt i x)) / 2)^2
                   ≤ ( (h x)^2 + (h (flipAt i x))^2 ) / 2 := by
    intro x
    -- `((a+b)/2)² ≤ (a²+b²)/2`, equivalent to `(a-b)² ≥ 0`
    have key : (h x - h (flipAt i x))^2 ≥ 0 := sq_nonneg _
    nlinarith [sq_nonneg (h x), sq_nonneg (h (flipAt i x))]
  have Hsum :
      ∑ x, (C₁ i h x)^2
        ≤ (1/2 : ℝ) * ∑ x, ((h x)^2 + (h (flipAt i x))^2) := by
    have sym := sum_symm_by_involution (flipAt i) (flipAt_involutive i)
      (fun x => (C₁ i h x)^2)
    have ineq : ∑ x : Ω ι, ((h x + h (flipAt i x)) / 2)^2
                ≤ ∑ x : Ω ι, ((h x)^2 + (h (flipAt i x))^2) / 2 :=
      Finset.sum_le_sum (fun x _ => step x)
    simp only [C₁] at sym ⊢
    calc ∑ x, ((h x + h (flipAt i x)) / 2) ^ 2
        ≤ ∑ x, (h x ^ 2 + h (flipAt i x) ^ 2) / 2 := ineq
      _ = (1/2) * ∑ x, (h x ^ 2 + h (flipAt i x) ^ 2) := by rw [← Finset.sum_div]; ring
  have pos : 0 < (Fintype.card (Ω ι) : ℝ) := by
    have : 0 < Fintype.card (Ω ι) := Fintype.card_pos
    exact_mod_cast this
  have scale := (one_div_nonneg.mpr pos.le)
  have result := mul_le_mul_of_nonneg_left Hsum scale
  simp only [avg, C₁]
  calc (1 / ↑(Fintype.card (Ω ι))) * ∑ x, ((h x + h (flipAt i x)) / 2) ^ 2
      ≤ (1 / ↑(Fintype.card (Ω ι))) * (1 / 2 * ∑ x, (h x ^ 2 + h (flipAt i x) ^ 2)) := result
    _ = (1 / ↑(Fintype.card (Ω ι))) * ∑ x, (h x ^ 2 + h (flipAt i x) ^ 2) / 2 := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intros; ring

/-! ## The weighted conditional expectation `C₁ρ`

Nonnegativity, monotonicity, average preservation and the `L²` contraction for `C₁ρ`.
-/

omit [Fintype ι] in
lemma C₁ρ_nonneg (ρ : ℝ) (hρ : |ρ| ≤ 1) (i : ι) {u : Ω ι → ℝ}
  (hu : ∀ x, 0 ≤ u x) : ∀ x, 0 ≤ C₁ρ ρ i u x := by
  intro x
  rcases abs_le.mp hρ with ⟨hL, hU⟩
  have hα : 0 ≤ (1+ρ)/2 := by linarith
  have hβ : 0 ≤ (1-ρ)/2 := by linarith
  have hx := hu x
  have hy := hu (flipAt i x)
  simp only [C₁ρ]
  exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)

omit [Fintype ι] in
lemma C₁ρ_mono (ρ : ℝ) (hρ : |ρ| ≤ 1) (i : ι) {u v : Ω ι → ℝ}
  (h : ∀ x, u x ≤ v x) : ∀ x, C₁ρ ρ i u x ≤ C₁ρ ρ i v x := by
  intro x
  rcases abs_le.mp hρ with ⟨hL, hU⟩
  have hα : 0 ≤ (1+ρ)/2 := by linarith
  have hβ : 0 ≤ (1-ρ)/2 := by linarith
  have hx  := h x
  have hxf := h (flipAt i x)
  simp only [C₁ρ]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hα)
                   (mul_le_mul_of_nonneg_left hxf hβ)

lemma C₁ρ_avg_preserve (ρ : ℝ) (i : ι) (u : Ω ι → ℝ) :
  avg (C₁ρ ρ i u) = avg u := by
  classical
  have symm_sum : ∑ x, u (flipAt i x) = ∑ x, u x :=
    Fintype.sum_bijective (flipAt i)
      (Function.Involutive.bijective (flipAt_involutive i))
      _ _ (fun _ => rfl)
  simp only [avg, C₁ρ]
  congr 1
  simp only [Finset.sum_add_distrib]
  calc ∑ x, (1 + ρ) / 2 * u x + ∑ x, (1 - ρ) / 2 * u (flipAt i x)
      = (1 + ρ) / 2 * ∑ x, u x + (1 - ρ) / 2 * ∑ x, u (flipAt i x) := by
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = (1 + ρ) / 2 * ∑ x, u x + (1 - ρ) / 2 * ∑ x, u x := by rw [symm_sum]
    _ = ∑ x, u x := by ring

lemma C₁ρ_sq_avg_contract (ρ : ℝ) (hρ : |ρ| ≤ 1) (i : ι) (h : Ω ι → ℝ) :
  avg (fun x => (C₁ρ ρ i h x)^2) ≤ avg (fun x => C₁ i (fun y => (h y)^2) x) := by
  classical
  -- pointwise Jensen: (C₁ρ h)^2 ≤ C₁ρ(h^2)
  have ptw : ∀ x, (C₁ρ ρ i h x)^2 ≤ C₁ρ ρ i (fun y => (h y)^2) x := by
    intro x
    set α : ℝ := (1 + ρ) / 2
    set β : ℝ := (1 - ρ) / 2
    rcases abs_le.mp hρ with ⟨hL, hU⟩
    have hα : 0 ≤ α := by unfold α; linarith
    have hβ : 0 ≤ β := by unfold β; linarith
    have key : α * (h x)^2 + β * (h (flipAt i x))^2
               - (α * h x + β * h (flipAt i x))^2
             = (α * β) * (h x - h (flipAt i x))^2 := by ring
    have hαβ_nonneg : 0 ≤ α * β := mul_nonneg hα hβ
    have hsq : 0 ≤ (h x - h (flipAt i x))^2 := sq_nonneg _
    have pos := mul_nonneg hαβ_nonneg hsq
    simp only [C₁ρ]
    calc ((1 + ρ) / 2 * h x + (1 - ρ) / 2 * h (flipAt i x)) ^ 2
        = (α * h x + β * h (flipAt i x)) ^ 2 := by rfl
      _ ≤ α * (h x) ^ 2 + β * (h (flipAt i x)) ^ 2 := by linarith [key]
      _ = (1 + ρ) / 2 * h x ^ 2 + (1 - ρ) / 2 * h (flipAt i x) ^ 2 := by rfl
  have hscale : 0 ≤ (1 : ℝ) / (Fintype.card (Ω ι)) :=
    one_div_nonneg.mpr (Nat.cast_nonneg _)
  calc avg (fun x => (C₁ρ ρ i h x)^2)
      = (1 / Fintype.card (Ω ι)) * ∑ x : Ω ι, (C₁ρ ρ i h x)^2 := rfl
    _ ≤ (1 / Fintype.card (Ω ι)) * ∑ x : Ω ι, C₁ρ ρ i (fun y => (h y)^2) x := by
        apply mul_le_mul_of_nonneg_left _ hscale
        exact Finset.sum_le_sum (fun x _ => ptw x)
    _ = (1 / Fintype.card (Ω ι)) * ∑ x : Ω ι, (h x)^2 := by
        have h_avg := C₁ρ_avg_preserve ρ i (fun y => (h y)^2)
        simp only [avg] at h_avg
        exact h_avg
    _ = avg (fun x => (h x)^2) := rfl
    _ = avg (fun x => C₁ i (fun y => (h y)^2) x) := by
        rw [← C₁_avg_preserve i (fun y => (h y)^2)]

omit [Fintype ι] in
/-- Coordinate flips commute: `flip_i ∘ flip_j = flip_j ∘ flip_i`. -/
lemma flipAt_comm (i j : ι) : ∀ x : Ω ι, flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  intro x
  by_cases hij : i = j
  · rw [hij]
  · funext k
    simp only [flipAt, Function.update]
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp_all
      · simp [hki, hkj]

omit [Fintype ι] in
/-- Weighted conditional expectations commute: `C₁ρ i ∘ C₁ρ j = C₁ρ j ∘ C₁ρ i`. -/
lemma C₁ρ_comm (ρ : ℝ) (i j : ι) (u : Ω ι → ℝ) :
  C₁ρ ρ i (C₁ρ ρ j u) = C₁ρ ρ j (C₁ρ ρ i u) := by
  funext x
  simp only [C₁ρ]
  have hcomm : flipAt i (flipAt j x) = flipAt j (flipAt i x) := flipAt_comm i j x
  rw [hcomm]
  ring

/-- Folding `C₁` operations preserves the global average. -/
lemma avg_foldl_C₁_preserve (L : List ι) (a : Ω ι → ℝ) :
  avg (L.foldl (fun g j => C₁ j g) a) = avg a := by
  classical
  induction L generalizing a with
  | nil => simp [List.foldl]
  | cons i L IH =>
    simp only [List.foldl]
    rw [IH (C₁ i a), C₁_avg_preserve]

/-- Tensorized Jensen bound along a list: for `|ρ| ≤ 1` and any list `L` of coordinates,
`avg (fold C₁ρ u)² ≤ avg (fold C₁ (u²))`. -/
lemma fold_C₁ρ_sq_le_fold_C₁_sq
  (ρ : ℝ) (hρ : |ρ| ≤ 1) (L : List ι) (u : Ω ι → ℝ) :
  avg (fun x => (L.foldl (fun g i => C₁ρ ρ i g) u x)^2)
    ≤ avg (fun x => (L.foldl (fun g i => C₁ i g) (fun y => (u y)^2) x)) := by
  classical
  induction L generalizing u with
  | nil =>
      simp
  | cons i L IH =>
      have ih' :
        avg (fun x =>
          (L.foldl (fun g j => C₁ρ ρ j g) (C₁ρ ρ i u) x)^2)
        ≤
        avg (fun x =>
          (L.foldl (fun g j => C₁ j g) (fun y => (C₁ρ ρ i u y)^2) x)) :=
        IH (C₁ρ ρ i u)
      have rhs1 :
        avg (fun x =>
          (L.foldl (fun g j => C₁ j g) (fun y => (C₁ρ ρ i u y)^2) x))
        = avg (fun x => (C₁ρ ρ i u x)^2) := by
        simpa using (avg_foldl_C₁_preserve (ι:=ι) L (fun y => (C₁ρ ρ i u y)^2))
      -- one-step Jensen contraction for `C₁ρ`
      have step0 :
        avg (fun x => (C₁ρ ρ i u x)^2)
          ≤ avg (fun x => C₁ i (fun y => (u y)^2) x) :=
        C₁ρ_sq_avg_contract (ι:=ι) ρ hρ i u
      have rhs2 :
        avg (fun x =>
          (L.foldl (fun g j => C₁ j g) (C₁ i (fun y => (u y)^2)) x))
        = avg (fun x => C₁ i (fun y => (u y)^2) x) := by
        exact avg_foldl_C₁_preserve (ι:=ι) L (C₁ i (fun y => (u y)^2))
      have bound :
        avg (fun x =>
          (L.foldl (fun g j => C₁ρ ρ j g) (C₁ρ ρ i u) x)^2)
        ≤
        avg (fun x =>
          (L.foldl (fun g j => C₁ j g) (C₁ i (fun y => (u y)^2)) x)) := by
        have : _ ≤ avg (fun x => (C₁ρ ρ i u x)^2) := ih'.trans_eq rhs1
        exact this.trans (by simpa [rhs2] using step0)
      simpa [List.foldl_cons] using bound

instance (ρ : ℝ) : RightCommutative (fun (g : Ω ι → ℝ) (i : ι) => C₁ρ ρ i g) where
  right_comm g i j := (C₁ρ_comm ρ i j g).symm

/-- Weighted conditional expectation over a set `S`: `C_Sρ = ⊗_{i ∈ S} C₁ρ i`.
Order-independent due to commutativity of `C₁ρ`. -/
noncomputable def C_Sρ (ρ : ℝ) (S : Finset ι) (f : Ω ι → ℝ) : Ω ι → ℝ :=
  Multiset.foldl (fun g i => C₁ρ ρ i g) f S.val

omit [Fintype ι] in
@[simp] lemma C_Sρ_empty (ρ : ℝ) (u : Ω ι → ℝ) :
  C_Sρ ρ (∅ : Finset ι) u = u := by
  simp [C_Sρ]

omit [Fintype ι] in
/-- List fold of `C₁ρ` commutes with prepending a single `C₁ρ`. -/
lemma list_foldl_comm (ρ : ℝ) (l : List ι) (i : ι) (u : Ω ι → ℝ) :
  List.foldl (fun g j => C₁ρ ρ j g) (C₁ρ ρ i u) l = C₁ρ ρ i (List.foldl (fun g j => C₁ρ ρ j g) u l) := by
  induction l generalizing u with
  | nil => rfl
  | cons j l' IH =>
    simp only [List.foldl]
    have comm : C₁ρ ρ j (C₁ρ ρ i u) = C₁ρ ρ i (C₁ρ ρ j u) := C₁ρ_comm ρ j i u
    rw [comm, IH (C₁ρ ρ j u)]

omit [Fintype ι] in
/-- Multiset fold of `C₁ρ` commutes with prepending a single `C₁ρ`. -/
lemma multiset_foldl_comm (ρ : ℝ) (s : Multiset ι) (i : ι) (u : Ω ι → ℝ) :
  @Multiset.foldl ι (Ω ι → ℝ) (fun g j => C₁ρ ρ j g) (inferInstance : RightCommutative (fun g j => C₁ρ ρ j g)) (C₁ρ ρ i u) s =
  C₁ρ ρ i (@Multiset.foldl ι (Ω ι → ℝ) (fun g j => C₁ρ ρ j g) (inferInstance : RightCommutative (fun g j => C₁ρ ρ j g)) u s) := by
  induction s using Quot.ind with | _ l =>
    show List.foldl (fun g j => C₁ρ ρ j g) (C₁ρ ρ i u) l = C₁ρ ρ i (List.foldl (fun g j => C₁ρ ρ j g) u l)
    exact list_foldl_comm ρ l i u

omit [Fintype ι] in
lemma C_Sρ_insert (ρ : ℝ) (S : Finset ι) (i : ι) (hi : i ∉ S) (u : Ω ι → ℝ) :
  C_Sρ ρ (insert i S) u = C₁ρ ρ i (C_Sρ ρ S u) := by
  classical
  simp only [C_Sρ, Finset.insert_val_of_notMem hi, Multiset.foldl_cons]
  exact multiset_foldl_comm ρ S.val i u

omit [Fintype ι] in
lemma C_Sρ_singleton (ρ : ℝ) (i : ι) (u : Ω ι → ℝ) :
  C_Sρ ρ {i} u = C₁ρ ρ i u := by
  classical
  simpa [C_Sρ_empty] using C_Sρ_insert ρ (∅ : Finset ι) i (by simp) u

omit [Fintype ι] in
/-- **Pointwise Jensen for `C_S`**: `(C_S u)² ≤ C_S (u²)` pointwise. -/
lemma C_S_pointwise_Jensen (S : Finset ι) (u : Ω ι → ℝ) :
    ∀ x, (C_S S u x)^2 ≤ C_S S (fun y => (u y)^2) x := by
  classical
  refine S.induction_on ?h0 ?hstep
  · intro x; simp [C_S]
  · intro i S hi IH x
    rw [C_insert S i hi, C_insert S i hi]
    have h₁ : (C₁ i (C_S S u) x)^2 ≤ C₁ i (fun y => (C_S S u y)^2) x :=
      C₁_pointwise_Jensen i (C_S S u) x
    have h₂ : C₁ i (fun y => (C_S S u y)^2) x ≤ C₁ i (C_S S (fun y => (u y)^2)) x :=
      C₁_mono i (fun y => IH y) x
    exact le_trans h₁ h₂

/-- Set-indexed form of `fold_C₁ρ_sq_le_fold_C₁_sq`: for `|ρ| ≤ 1`,
`avg (C_Sρ u)² ≤ avg (C_S (u²))`. -/
lemma C_Sρ_sq_avg_le_C_S_sq
  (ρ : ℝ) (hρ : |ρ| ≤ 1) (S : Finset ι) (u : Ω ι → ℝ) :
  avg (fun x => (C_Sρ ρ S u x)^2)
    ≤ avg (fun x => C_S S (fun y => (u y)^2) x) := by
  classical
  refine S.induction_on ?h0 ?hstep
  · simp [C_Sρ_empty, C_S_empty]
  · intro i S hi IH
    have : avg (fun x => (C₁ρ ρ i (C_Sρ ρ S u) x)^2)
          ≤ avg (fun x => C₁ i (fun y => (C_Sρ ρ S u y)^2) x) :=
      C₁ρ_sq_avg_contract (ι:=ι) ρ hρ i (C_Sρ ρ S u)
    have rhs_eq : avg (fun x => C₁ i (fun y => (C_Sρ ρ S u y)^2) x)
                 = avg (fun x => (C_Sρ ρ S u x)^2) := by
      simp only [C₁, avg]
      congr 1
      conv_lhs => rw [← Finset.sum_div]
      rw [Finset.sum_add_distrib]
      -- By involution symmetry: ∑ f(flipAt i x) = ∑ f(x)
      have symm : ∑ x, (C_Sρ ρ S u (flipAt i x))^2 = ∑ x, (C_Sρ ρ S u x)^2 :=
        Fintype.sum_bijective (flipAt i) (Function.Involutive.bijective (flipAt_involutive i)) _ _ (fun _ => rfl)
      rw [symm]
      ring
    calc
      avg (fun x => (C_Sρ ρ (insert i S) u x)^2)
          = avg (fun x => (C₁ρ ρ i (C_Sρ ρ S u) x)^2) := by
              simp [C_Sρ_insert, hi]
      _ ≤ avg (fun x => C₁ i (fun y => (C_Sρ ρ S u y)^2) x) := this
      _ = avg (fun x => (C_Sρ ρ S u x)^2) := rhs_eq
      _ ≤ avg (fun x => C_S S (fun y => (u y)^2) x) := IH
      _ = avg (fun x => C_S (insert i S) (fun y => (u y)^2) x) := by
            rw [← C₁_avg_preserve i]
            congr 1
            funext x
            rw [← C_insert S i hi]

/-! ### Further properties of `C₁`, `C₁ρ` and `C_S`

Commutation and idempotence of the operators, `L²` monotonicity, Jensen for `C_S`, and the
two-point `2 → 4` inequality.
-/

omit [Fintype ι] in
/-- Applying `C₁ i` after `C₁ρ i` on the same coordinate eliminates the `ρ`-dependence. -/
lemma C₁_after_C₁ρ_same (ρ : ℝ) (i : ι) (u : Ω ι → ℝ) :
  C₁ i (C₁ρ ρ i u) = C₁ i u := by
  funext x
  simp only [C₁, C₁ρ, flipAt_twice]
  ring

omit [Fintype ι] in
/-- `C₁ i` and `C₁ρ ρ j` commute, for any coordinates `i` and `j`. -/
lemma C₁_comm_C₁ρ (ρ : ℝ) {i j : ι} (u : Ω ι → ℝ) :
  C₁ i (C₁ρ ρ j u) = C₁ρ ρ j (C₁ i u) := by
  funext x
  simp only [C₁, C₁ρ]
  rw [flipAt_comm i j, flipAt_comm j i, flipAt_comm i j]
  ring

omit [Fintype ι] in
/-- `C₁ i` and `C₁ j` commute. -/
lemma C₁_comm_C₁ {i j : ι} (_hij : i ≠ j) (u : Ω ι → ℝ) :
  C₁ i (C₁ j u) = C₁ j (C₁ i u) := by
  funext x
  simp only [C₁]
  rw [flipAt_comm i j, flipAt_comm j i]
  ring

omit [Fintype ι] in
/-- `C₁ i` is idempotent: `C₁ i ∘ C₁ i = C₁ i`. -/
lemma C₁_idem (i : ι) (u : Ω ι → ℝ) :
  C₁ i (C₁ i u) = C₁ i u := by
  funext x
  simp only [C₁]
  have : flipAt i (flipAt i x) = x := flipAt_twice i x
  rw [this]
  ring

/-- Monotonicity of squared averages: if `0 ≤ u ≤ v`, then `avg (C₁ u)² ≤ avg (C₁ v)²`. -/
lemma avg_sq_after_C₁_mono (i : ι) {u v : Ω ι → ℝ}
  (hu : ∀ x, 0 ≤ u x) (h : ∀ x, u x ≤ v x) :
  avg (fun x => (C₁ i u x)^2) ≤ avg (fun x => (C₁ i v x)^2) := by
  have hpt : ∀ x, C₁ i u x ≤ C₁ i v x := C₁_mono i h
  simp only [avg]
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro x _
    have h_u_nonneg : 0 ≤ C₁ i u x := by
      simp only [C₁]
      apply div_nonneg
      · exact add_nonneg (hu x) (hu (flipAt i x))
      · norm_num
    have h_v_nonneg : 0 ≤ C₁ i v x := by
      simp only [C₁]
      apply div_nonneg
      · have := h x; have := h (flipAt i x)
        exact add_nonneg (le_trans (hu x) ‹_›) (le_trans (hu (flipAt i x)) ‹_›)
      · norm_num
    apply sq_le_sq'
    · linarith
    · exact hpt x
  · have : (0 : ℝ) < Fintype.card (Ω ι) := Nat.cast_pos.mpr Fintype.card_pos
    positivity

/-- `C_S` is an `L²` contraction: `avg (C_S T u)² ≤ avg u²`. -/
lemma avg_sq_after_C_S (T : Finset ι) (u : Ω ι → ℝ) :
  avg (fun x => (C_S T u x)^2) ≤ avg (fun x => (u x)^2) := by
  induction T using Finset.induction with
  | empty => simp [C_S_empty]
  | @insert i S hi IH =>
    have h1 : ∀ x, (C₁ i (C_S S u) x)^2 ≤ C₁ i (fun y => (C_S S u y)^2) x :=
      C₁_pointwise_Jensen i (C_S S u)
    calc avg (fun x => (C_S (insert i S) u x)^2)
        = avg (fun x => (C₁ i (C_S S u) x)^2) := by
            congr 1; ext x; congr 1; rw [C_insert _ _ hi]
      _ ≤ avg (fun x => C₁ i (fun y => (C_S S u y)^2) x) := by
            simp only [avg]
            apply mul_le_mul_of_nonneg_left
            · apply Finset.sum_le_sum
              intro x _
              exact h1 x
            · positivity
      _ = avg (fun x => (C_S S u x)^2) := by
            rw [C₁_avg_preserve]
      _ ≤ avg (fun x => (u x)^2) := IH

/-- Adding a coordinate to `C_S` can only decrease the L² norm. -/
lemma avg_sq_after_CS_step (S : Finset ι) (i : ι) (hi : i ∉ S) (u : Ω ι → ℝ) :
  avg (fun x => (C_S (insert i S) u x)^2) ≤ avg (fun x => (C_S S u x)^2) := by
  classical
  have : ∀ x, (C₁ i (C_S S u) x)^2 ≤ C₁ i (fun y => (C_S S u y)^2) x :=
    C₁_pointwise_Jensen i (C_S S u)
  have eq1 : avg (fun x => (C_S (insert i S) u x)^2)
           = avg (fun x => (C₁ i (C_S S u) x)^2) := by
    congr 1; ext x; congr 1; rw [C_insert _ _ hi]
  have ineq : avg (fun x => (C₁ i (C_S S u) x)^2)
             ≤ avg (fun x => C₁ i (fun y => (C_S S u y)^2) x) := by
    simp only [avg]
    apply mul_le_mul_of_nonneg_left
    · exact Finset.sum_le_sum (fun x _ => this x)
    · positivity
  have eq2 : avg (fun x => C₁ i (fun y => (C_S S u y)^2) x)
           = avg (fun x => (C_S S u x)^2) := by
    rw [C₁_avg_preserve]
  calc avg (fun x => (C_S (insert i S) u x)^2)
      = avg (fun x => (C₁ i (C_S S u) x)^2) := eq1
    _ ≤ avg (fun x => C₁ i (fun y => (C_S S u y)^2) x) := ineq
    _ = avg (fun x => (C_S S u x)^2) := eq2

omit [Fintype ι] in
/-- **Jensen for `C_S`**, stated as a lower bound: `C_S (v²) ≥ (C_S v)²` pointwise. -/
lemma CS_sq_lower_bound (T : Finset ι) (v : Ω ι → ℝ) (x : Ω ι) :
  C_S T (fun y => (v y)^2) x ≥ (C_S T v x)^2 := by
  induction T using Finset.induction generalizing x with
  | empty => simp [C_S]
  | @insert i S hi IH =>
    rw [C_insert S i hi v, C_insert S i hi (fun y => (v y)^2)]
    have step1 : C₁ i (C_S S (fun y => (v y)^2)) x
                ≥ C₁ i (fun y => (C_S S v y)^2) x := by
      apply C₁_mono
      intro y
      exact IH y
    have step2 : C₁ i (fun y => (C_S S v y)^2) x
                ≥ (C₁ i (C_S S v) x)^2 := by
      exact C₁_pointwise_Jensen i (C_S S v) x
    exact le_trans step2 step1

/-- Averaged Jensen for `C_S`: `avg (C_S (v²)) ≥ avg (C_S v)²`. -/
lemma avg_CS_sq_lower_bound (T : Finset ι) (v : Ω ι → ℝ) :
  avg (C_S T (fun y => (v y)^2))
    ≥ avg (fun x => (C_S T v x)^2) := by
  simp only [avg]
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro x _
    exact CS_sq_lower_bound T v x
  · positivity

/-- `C₁ i` preserves the global average: `avg (C₁ i u) = avg u`. -/
lemma avg_preserves_C₁ (i : ι) (u : Ω ι → ℝ) :
  avg (C₁ i u) = avg u := by
  simp only [avg, C₁]
  congr 1
  have : ∑ x, (u x + u (flipAt i x)) / 2 = ∑ x, u x := by
    rw [← Finset.sum_div]
    rw [Finset.sum_add_distrib]
    have flip_bij : (∑ x, u (flipAt i x)) = ∑ x, u x := by
      -- flipAt i is an involution, so summing u ∘ flipAt = summing u
      have inv := flipAt_involutive (ι:=ι) i
      exact Fintype.sum_equiv (Equiv.mk _ _ inv inv) _ _ (fun _ => rfl)
    rw [flip_bij]
    ring
  exact this

/-- `C_S` preserves the global average: `avg (C_S S u) = avg u`. -/
lemma avg_preserves_CS (S : Finset ι) (u : Ω ι → ℝ) :
  avg (C_S S u) = avg u := by
  induction S using Finset.induction with
  | empty =>
    simp [C_S]
  | insert i S hi IH =>
    rw [C_insert]
    rw [avg_preserves_C₁, IH]
    exact hi

omit [Fintype ι] in
/-- `C₁ i` and `C_S S` commute when `i ∉ S`. -/
lemma C₁_C_S_comm (i : ι) (S : Finset ι) (hi : i ∉ S) (u : Ω ι → ℝ) :
  C₁ i (C_S S u) = C_S S (C₁ i u) := by
  induction S using Finset.induction with
  | empty =>
    simp [C_S]
  | insert j T hj IH =>
    have hij : j ≠ i := by
      intro heq
      rw [← heq] at hi
      exact hi (Finset.mem_insert_self j T)
    have hi_T : i ∉ T := by
      intro h_contra
      exact hi (Finset.mem_insert_of_mem h_contra)
    rw [C_insert T j hj, C_insert T j hj]
    rw [C₁_comm_C₁ hij.symm, IH hi_T]

/-- **Two-point 2-to-4 inequality**: for `3ρ² ≤ 1` and real `a, b`, with `α = (1+ρ)/2` and
`β = (1-ρ)/2`, `((αa + βb)⁴ + (αb + βa)⁴)/2 ≤ ((a² + b²)/2)²`. -/
lemma two_point_2_4
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (a b : ℝ) :
  let α := (1 + ρ) / 2
  let β := (1 - ρ) / 2
  (((α * a + β * b)^4 + (α * b + β * a)^4) / 2)
    ≤ ((a^2 + b^2) / 2)^2 :=
by
  classical
  set α := (1 + ρ) / 2 with hα
  set β := (1 - ρ) / 2 with hβ
  -- change variables: s := (a+b)/2, d := (a-b)/2
  set s := (a + b) / 2 with hs
  set d := (a - b) / 2 with hd

  -- `αa + βb = s + ρd` and `αb + βa = s − ρd`
  have h1 : α * a + β * b = s + ρ * d := by
    have ha : a = s + d := by unfold s d; ring
    have hb : b = s - d := by unfold s d; ring
    calc α * a + β * b
        = α * (s + d) + β * (s - d) := by rw [ha, hb]
      _ = ((1 + ρ) / 2) * (s + d) + ((1 - ρ) / 2) * (s - d) := by rw [← hα, ← hβ]
      _ = s + ρ * d := by field_simp; ring
  have h2 : α * b + β * a = s - ρ * d := by
    have ha : a = s + d := by unfold s d; ring
    have hb : b = s - d := by unfold s d; ring
    calc α * b + β * a
        = α * (s - d) + β * (s + d) := by rw [ha, hb]
      _ = ((1 + ρ) / 2) * (s - d) + ((1 - ρ) / 2) * (s + d) := by rw [← hα, ← hβ]
      _ = s - ρ * d := by field_simp; ring

  -- rewrite LHS using (x+y)^4 + (x−y)^4 identity
  have lhs_eq : ((α * a + β * b)^4 + (α * b + β * a)^4) / 2
        = s^4 + 6 * ρ^2 * s^2 * d^2 + ρ^4 * d^4 := by
    have R : (s + ρ * d)^4 + (s - ρ * d)^4
             = 2 * (s^4 + 6 * s^2 * (ρ*d)^2 + (ρ*d)^4) := by ring
    rw [h1, h2]
    calc ((s + ρ * d) ^ 4 + (s - ρ * d) ^ 4) / 2
        = (2 * (s ^ 4 + 6 * s ^ 2 * (ρ * d) ^ 2 + (ρ * d) ^ 4)) / 2 := by rw [R]
      _ = s ^ 4 + 6 * s ^ 2 * (ρ * d) ^ 2 + (ρ * d) ^ 4 := by field_simp
      _ = s ^ 4 + 6 * ρ ^ 2 * s ^ 2 * d ^ 2 + ρ ^ 4 * d ^ 4 := by ring

  -- rewrite RHS: ((a^2+b^2)/2)^2 = (s^2 + d^2)^2
  have rhs_eq : ((a^2 + b^2) / 2)^2 = (s^2 + d^2)^2 := by
    have : a^2 + b^2 = 2 * (s^2 + d^2) := by field_simp [s, d]; ring
    calc ((a ^ 2 + b ^ 2) / 2) ^ 2
        = ((2 * (s ^ 2 + d ^ 2)) / 2) ^ 2 := by rw [this]
      _ = (s ^ 2 + d ^ 2) ^ 2 := by field_simp

  -- it remains to show `(2 − 6ρ²) s² d² + (1 − ρ⁴) d⁴ ≥ 0`
  have hρ2 : ρ^2 ≤ (1 : ℝ) := by
    have : ρ^2 ≤ 1/3 := by nlinarith [hρ]
    nlinarith
  have hA : 0 ≤ 2 - 6 * ρ^2 := by nlinarith [hρ]
  have hB : 0 ≤ 1 - ρ^4 := by
    -- 1 - ρ^4 = (1 - ρ^2)(1 + ρ^2) with 1 - ρ^2 ≥ 0
    have h1 : 0 ≤ 1 - ρ^2 := by nlinarith [hρ2]
    have h2 : 0 ≤ 1 + ρ^2 := by nlinarith [sq_nonneg ρ]
    have : 1 - ρ^4 = (1 - ρ^2) * (1 + ρ^2) := by ring
    rw [this]
    exact mul_nonneg h1 h2
  have key : (2 - 6 * ρ^2) * (s^2 * d^2) + (1 - ρ^4) * d^4 ≥ 0 := by
    have : 0 ≤ s^2 * d^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have d4_nonneg : 0 ≤ d^4 := by
      have : d^4 = (d^2)^2 := by ring
      rw [this]
      exact sq_nonneg _
    nlinarith [mul_nonneg hA (mul_nonneg (sq_nonneg s) (sq_nonneg d)),
               mul_nonneg hB d4_nonneg]
  show ((α * a + β * b) ^ 4 + (α * b + β * a) ^ 4) / 2 ≤ ((a ^ 2 + b ^ 2) / 2) ^ 2
  rw [lhs_eq, rhs_eq]
  have expand_rhs : (s^2 + d^2)^2 = s^4 + 2 * s^2 * d^2 + d^4 := by ring
  rw [expand_rhs]
  nlinarith [key]

omit [Fintype ι] in
/-- `C_S T` is monotone: if `u ≤ v` pointwise, then `C_S T u ≤ C_S T v` pointwise. -/
lemma C_S_mono (T : Finset ι) {u v : Ω ι → ℝ}
  (h : ∀ x, u x ≤ v x) : ∀ x, C_S T u x ≤ C_S T v x := by
  induction T using Finset.induction with
  | empty =>
    intro x
    simp [C_S_empty]
    exact h x
  | @insert i S hi IH =>
    intro x
    rw [C_insert _ _ hi, C_insert _ _ hi]
    exact C₁_mono i IH x

omit [Fintype ι] in
/-- Two-point 2-to-4 inequality along coordinate `i`, pointwise in other coordinates. -/
lemma coord_hc_along_i
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (i : ι) (g : Ω ι → ℝ) :
  ∀ x, C₁ i (fun y => |Tρ_coord ρ i g y|^4) x
      ≤ (C₁ i (fun y => |g y|^2) x)^2 := by
  intro x
  set a := g x
  set b := g (flipAt i x)
  simp only [C₁, Tρ_coord]
  rw [flipAt_involutive]
  have even_four : Even 4 := ⟨2, rfl⟩
  have even_two : Even 2 := ⟨1, rfl⟩
  have abs_four : ∀ r : ℝ, |r|^4 = r^4 := fun r => even_four.pow_abs r
  have abs_two : ∀ r : ℝ, |r|^2 = r^2 := fun r => even_two.pow_abs r
  simp only [abs_four, abs_two]
  exact two_point_2_4 ρ hρ a b

omit [Fintype ι] in
/-- Conditional 2-to-4 inequality: when `i ∉ T`, the 2-to-4 bound holds after
conditioning on the `T`-fiber. -/
lemma coord_hc_conditional
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (i : ι) (T : Finset ι)
  (hi : i ∉ T) (g : Ω ι → ℝ) :
  ∀ x,
    C₁ i (C_S T (fun y => |Tρ_coord ρ i g y|^4)) x
      ≤ C_S T (fun x => (C₁ i (fun y => |g y|^2) x)^2) x := by
  intro x
  have fiber_step : ∀ z, C₁ i (fun y => |Tρ_coord ρ i g y|^4) z
                         ≤ (C₁ i (fun y => |g y|^2) z)^2 := by
    intro z
    exact coord_hc_along_i ρ hρ i g z

  -- apply `C_S T` to both sides (`C_S_mono`)
  have step2 : C_S T (C₁ i (fun y => |Tρ_coord ρ i g y|^4)) x
              ≤ C_S T (fun z => (C₁ i (fun y => |g y|^2) z)^2) x := by
    exact C_S_mono T fiber_step x

  -- commute `C₁ i` past `C_S T`, since `i ∉ T`
  calc C₁ i (C_S T (fun y => |Tρ_coord ρ i g y|^4)) x
      = C_S T (C₁ i (fun y => |Tρ_coord ρ i g y|^4)) x := by rw [C₁_C_S_comm i T hi]
    _ ≤ C_S T (fun z => (C₁ i (fun y => |g y|^2) z)^2) x := step2
    _ = C_S T (fun x => (C₁ i (fun y => |g y|^2) x)^2) x := rfl

omit [Fintype ι] in
/-- `C_S` is idempotent: `C_S T ∘ C_S T = C_S T`. -/
lemma C_S_idem (T : Finset ι) (u : Ω ι → ℝ) :
  C_S T (C_S T u) = C_S T u := by
  classical
  refine T.induction_on ?h0 ?hstep
  · simp [C_S]
  · intro i T hi IH
    simp only [C_insert T i hi]


    calc C₁ i (C_S T (C₁ i (C_S T u)))
        = C_S T (C₁ i (C₁ i (C_S T u))) := C₁_C_S_comm i T hi (C₁ i (C_S T u))
      _ = C_S T (C₁ i (C_S T u)) := by rw [C₁_idem i (C_S T u)]
      _ = C₁ i (C_S T (C_S T u)) := (C₁_C_S_comm i T hi (C_S T u)).symm
      _ = C₁ i (C_S T u) := by rw [IH]

omit [Fintype ι] in
/-- If `v` is invariant under `flip_i`, then `C₁ i v = v`. -/
lemma C₁_fix_of_invariant (i : ι) (v : Ω ι → ℝ)
  (h : ∀ x, v (flipAt i x) = v x) :
  C₁ i v = v := by
  funext x
  simp only [C₁_def]
  rw [h]
  ring

omit [Fintype ι] in
/-- `C_S T u` is invariant under flipping any coordinate in `T`. -/
lemma C_S_invariant (T : Finset ι) (u : Ω ι → ℝ) :
  ∀ {i}, i ∈ T → ∀ x, C_S T u (flipAt i x) = C_S T u x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      intro i hi
      exact (Finset.notMem_empty i hi).elim
  | insert j T hj IH =>
      intro i hi x
      simp only [C_insert T j hj, C₁]
      have hmem : i = j ∨ i ∈ T := Finset.mem_insert.mp hi
      cases hmem with
      | inl hij =>
          subst hij
          rw [flipAt_involutive]
          ring
      | inr hiT =>
          have h1 := IH hiT x
          have h2 := IH hiT (flipAt j x)
          show (C_S T u (flipAt i x) + C_S T u (flipAt j (flipAt i x))) / 2 =
               (C_S T u x + C_S T u (flipAt j x)) / 2
          rw [h1, flipAt_comm, h2]

omit [Fintype ι] in
/-- `C₁ i` is the identity on functions that are constant along coordinate `i`. -/
lemma C₁_of_const_in_coord (i : ι) (v : Ω ι → ℝ) (h : ∀ x, v (flipAt i x) = v x) :
  C₁ i v = v := by
  funext x
  unfold C₁
  rw [h x]
  ring

omit [Fintype ι] in
/-- If `v` is invariant under all flips in `T`, then `C_S T v = v`. -/
lemma C_S_fix_of_invariant (T : Finset ι) (v : Ω ι → ℝ)
  (h : ∀ i ∈ T, ∀ x, v (flipAt i x) = v x) :
  C_S T v = v := by
  classical
  revert v h
  refine Finset.induction_on T
    (fun v _ => by funext x; simp [C_S])  -- base: `T = ∅`
    (fun i T hi IH v h => ?_)             -- step: `T := insert i T`
  have hT : ∀ j ∈ T, ∀ x, v (flipAt j x) = v x := fun j hj => h j (Finset.mem_insert_of_mem hj)
  have hiInv : ∀ x, v (flipAt i x) = v x := h i (Finset.mem_insert_self i T)
  have IH' : C_S T v = v := IH v hT
  -- `C_S (insert i T) v = C₁ i (C_S T v) = C₁ i v = v`
  rw [C_insert T i hi, IH']
  exact C₁_fix_of_invariant i v hiInv

omit [Fintype ι] in
/-- Idempotence on squares: `C_S T ((C_S T u)²) = (C_S T u)²`. -/
lemma CS_idem_square (T : Finset ι) (u : Ω ι → ℝ) :
  C_S T (fun x => (C_S T u x)^2) = fun x => (C_S T u x)^2 := by
  classical
  set h : Ω ι → ℝ := C_S T u with hh
  -- `h` is invariant on all coords in `T`
  have inv_h : ∀ i ∈ T, ∀ x, h (flipAt i x) = h x := by
    intro i hi x; simpa [hh] using (C_S_invariant T u hi x)
  -- then `h^2` is also invariant on `T`
  have inv_h_sq : ∀ i ∈ T, ∀ x, (h (flipAt i x))^2 = (h x)^2 :=
    fun i hi x => by rw [inv_h i hi x]
  exact C_S_fix_of_invariant T (fun x => (h x)^2) inv_h_sq

/-- For `3ρ² ≤ 1`, applying `T_{ρ,i}` does not increase the fourth moment:
`avg |T_{ρ,i} g|⁴ ≤ avg |g|⁴`. -/
lemma avg_fourth_after_Tρ_coord_le
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (i : ι) (g : Ω ι → ℝ) :
  avg (fun x => |Tρ_coord ρ i g x|^4) ≤ avg (fun x => |g x|^4) := by
  have h1_pt :
      ∀ x, C₁ i (fun y => |Tρ_coord ρ i g y|^4) x
            ≤ (C₁ i (fun y => |g y|^2) x)^2 :=
    fun x => coord_hc_along_i ρ hρ i g x
  have h1_sum :
      ∑ x ∈ (Finset.univ : Finset (Ω ι)),
        C₁ i (fun y => |Tρ_coord ρ i g y|^4) x
      ≤
      ∑ x ∈ (Finset.univ : Finset (Ω ι)),
        (C₁ i (fun y => |g y|^2) x)^2 :=
    Finset.sum_le_sum (fun x _ => h1_pt x)

  have h1 :
      avg (fun x => |Tρ_coord ρ i g x|^4)
      ≤
      avg (fun x => (C₁ i (fun y => |g y|^2) x)^2) := by
    have lhs_eq : avg (C₁ i (fun y => |Tρ_coord ρ i g y|^4))
                = avg (fun y => |Tρ_coord ρ i g y|^4) :=
      avg_preserves_C₁ i (fun y => |Tρ_coord ρ i g y|^4)
    rw [← lhs_eq]
    unfold avg
    have nonneg : 0 ≤ (1 / (Fintype.card (Ω ι) : ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_left h1_sum nonneg

  -- Jensen for `C₁ i`: `(C₁ i u)² ≤ C₁ i (u²)`, with `u = |g|²`
  have h2_pt :
      ∀ x, (C₁ i (fun y => |g y|^2) x)^2
            ≤ C₁ i (fun y => |g y|^4) x := by
    intro x
    have jensen := C₁_pointwise_Jensen i (fun y => |g y|^2) x
    have pow_eq : ∀ a : ℝ, (a^2)^2 = a^4 := fun a => by ring
    simpa only [pow_eq] using jensen
  have h2_sum :
      ∑ x ∈ (Finset.univ : Finset (Ω ι)),
        (C₁ i (fun y => |g y|^2) x)^2
      ≤
      ∑ x ∈ (Finset.univ : Finset (Ω ι)),
        C₁ i (fun y => |g y|^4) x :=
    Finset.sum_le_sum (fun x _ => h2_pt x)

  have h2 :
      avg (fun x => (C₁ i (fun y => |g y|^2) x)^2)
      ≤
      avg (fun x => |g x|^4) := by
    have nonneg : 0 ≤ (1 / (Fintype.card (Ω ι) : ℝ)) := by positivity
    have h2' :
        avg (fun x => (C₁ i (fun y => |g y|^2) x)^2)
        ≤
        avg (fun x => C₁ i (fun y => |g y|^4) x) := by
      unfold avg
      exact mul_le_mul_of_nonneg_left h2_sum nonneg
    have rhs_eq : avg (fun x => C₁ i (fun y => |g y|^4) x)
                = avg (fun y => |g y|^4) :=
      avg_preserves_C₁ i (fun y => |g y|^4)
    exact h2'.trans (rhs_eq ▸ le_refl _)

  exact h1.trans h2

omit [Fintype ι] in
/-- If `C_S T h = h`, then `C_S T (h²) = h²`. -/
lemma CS_T_invariant_sq (T : Finset ι) (h : Ω ι → ℝ)
    (h_inv : ∀ x, C_S T h x = h x) :
    ∀ x, C_S T (fun y => (h y)^2) x = (h x)^2 := by
  classical
  have inv_h : ∀ i ∈ T, ∀ x, h (flipAt i x) = h x := by
    intro i hi x
    have : C_S T h (flipAt i x) = C_S T h x := C_S_invariant T h hi x
    rw [h_inv (flipAt i x), h_inv x] at this
    exact this
  -- `h²` is invariant under the flips in `T`
  have inv_h_sq : ∀ i ∈ T, ∀ x, ((fun y => (h y)^2) (flipAt i x)) = (h x)^2 := by
    intro i hi x
    simp only
    rw [inv_h i hi x]
  have : C_S T (fun y => (h y)^2) = fun y => (h y)^2 :=
    C_S_fix_of_invariant T (fun y => (h y)^2) inv_h_sq
  intro x
  rw [this]

/-- Averaged conditional 2→4 along `i` on the `T`-fibers (with `i ∉ T`).
    The right-hand side keeps `C_S T` outside the square. -/
lemma coord_hc_conditional_strong_avg
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (i : ι) (T : Finset ι)
  (hi : i ∉ T) (g : Ω ι → ℝ) :
  avg (fun x => C_S T (fun y => |Tρ_coord ρ i g y|^4) x)
    ≤ avg (fun x => C_S T (fun z => (C₁ i (fun y => |g y|^2) z)^2) x) := by
  classical
  -- Pointwise two–point bound along `i`
  have fiber_step :
      ∀ z, C₁ i (fun y => |Tρ_coord ρ i g y|^4) z
          ≤ (C₁ i (fun y => |g y|^2) z)^2 :=
    coord_hc_along_i ρ hρ i g
  -- Push through C_S T by monotonicity
  have step_CS :
      ∀ x, C_S T (C₁ i (fun y => |Tρ_coord ρ i g y|^4)) x
          ≤ C_S T (fun z => (C₁ i (fun y => |g y|^2) z)^2) x :=
    C_S_mono T fiber_step
  -- Commute C₁ i and C_S T (since i ∉ T)
  have step_comm :
      ∀ x, C₁ i (C_S T (fun y => |Tρ_coord ρ i g y|^4)) x
          ≤ C_S T (fun z => (C₁ i (fun y => |g y|^2) z)^2) x := by
    intro x
    rw [C₁_C_S_comm i T hi]
    exact step_CS x
  have : avg (fun x => C₁ i (C_S T (fun y => |Tρ_coord ρ i g y|^4)) x)
           ≤ avg (fun x => C_S T (fun z => (C₁ i (fun y => |g y|^2) z)^2) x) := by
    simp only [avg]
    apply mul_le_mul_of_nonneg_left
    · exact Finset.sum_le_sum (fun x _ => step_comm x)
    · positivity
  rw [avg_preserves_C₁] at this
  exact this

/-- Averaged conditional `2 → 4` bound along `i`, with `C_S T` dropped from the right-hand side:
`avg (C_S T |T_{ρ,i} g|⁴) ≤ avg (C₁ i (|g|²))²` for `i ∉ T` and `3ρ² ≤ 1`. -/
lemma coord_hc_conditional_strong_avg_pointfree
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (i : ι) (T : Finset ι) (hi : i ∉ T) (g : Ω ι → ℝ) :
  avg (fun x => C_S T (fun y => |Tρ_coord ρ i g y|^4) x)
    ≤ avg (fun x => (C₁ i (fun y => |g y|^2) x)^2) := by
  have := coord_hc_conditional_strong_avg (ι:=ι) ρ hρ i T hi g
  simpa [avg_preserves_CS] using this

/-!
  ## Tensorization

  The noise operator on a set of coordinates, `Tρ_on S`, is related to `C_Sρ`, and the
  one-coordinate `2 → 4` step is combined with the Jensen bounds for `C₁` and `C_S`.
-/

omit [Fintype ι] in
/-- `Tρ_coord ρ i` and `C₁ρ ρ i` are the same operator. -/
lemma Tρ_coord_eq_C₁ρ (ρ : ℝ) (i : ι) : Tρ_coord ρ i = C₁ρ ρ i := rfl

omit [Fintype ι] in
/-- `Tρ_coord` operators on any two coordinates commute. -/
lemma Tρ_coord_comm (ρ : ℝ) (i j : ι) (u : Ω ι → ℝ) :
  Tρ_coord ρ i (Tρ_coord ρ j u) = Tρ_coord ρ j (Tρ_coord ρ i u) := by
  simp only [Tρ_coord_eq_C₁ρ]
  exact C₁ρ_comm ρ i j u

omit [Fintype ι] in
lemma Tρ_on_empty (ρ : ℝ) (f : Ω ι → ℝ) :
  Tρ_on ρ (∅ : Finset ι) f = f := by
  simp [Tρ_on, Finset.toList_empty, List.foldl_nil]

omit [Fintype ι] in
lemma Tρ_coord_comm_of_ne (ρ : ℝ) {i j : ι} (_hij : i ≠ j) :
  Function.Commute (Tρ_coord ρ i) (Tρ_coord ρ j) := by
  intro u
  exact Tρ_coord_comm ρ i j u

omit [Fintype ι] in
/-- A fold of `Tρ_coord` operators commutes with one more `Tρ_coord ρ i`. -/
lemma foldl_Tρ_coord_comm (ρ : ℝ) (i : ι) (L : List ι) (g : Ω ι → ℝ) :
  L.foldl (fun h j => Tρ_coord ρ j h) (Tρ_coord ρ i g) =
  Tρ_coord ρ i (L.foldl (fun h j => Tρ_coord ρ j h) g) := by
  induction L generalizing g with
  | nil => simp [List.foldl_nil]
  | cons j js IH =>
    simp only [List.foldl_cons]
    rw [Tρ_coord_comm ρ j i g, IH]

omit [Fintype ι] in
lemma Tρ_on_insert (ρ : ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) (f : Ω ι → ℝ) :
  Tρ_on ρ (insert i S) f = Tρ_coord ρ i (Tρ_on ρ S f) := by
  classical
  let : RightCommutative (fun (g : Ω ι → ℝ) (j : ι) => Tρ_coord ρ j g) := ⟨fun g j k =>
    (Tρ_coord_comm ρ j k g).symm⟩

  -- `(insert i S).toList` is a permutation of `i :: S.toList`
  have hperm : List.Perm (insert i S).toList (i :: S.toList) :=
    Finset.toList_insert hi

  simp only [Tρ_on]
  rw [hperm.foldl_eq f, List.foldl_cons]

  exact foldl_Tρ_coord_comm ρ i S.toList f

/-!
### Relating `Tρ_on` and `C_Sρ`

`Tρ_on` is defined as a fold of `Tρ_coord` over `S.toList`.
Since `Tρ_coord = C₁ρ` and `C_Sρ` is the order-independent multiset fold of `C₁ρ`,
the two constructions agree.
-/
omit [Fintype ι] in
lemma Tρ_on_eq_C_Sρ (ρ : ℝ) (S : Finset ι) (f : Ω ι → ℝ) :
    Tρ_on (ι := ι) ρ S f = C_Sρ (ι := ι) ρ S f := by
  classical
  refine S.induction_on ?h0 ?hstep
  · simp [Tρ_on, C_Sρ]
  · intro i S hi IH
    have hT : Tρ_on (ι := ι) ρ (insert i S) f = Tρ_coord ρ i (Tρ_on (ι := ι) ρ S f) := by
      simp [Tρ_on_insert, hi]
    have hC : C_Sρ (ι := ι) ρ (insert i S) f = C₁ρ ρ i (C_Sρ (ι := ι) ρ S f) := by
      simp [C_Sρ_insert, hi]
    simp [hT, hC, Tρ_coord_eq_C₁ρ, IH]

lemma Tρ_eq_C_Sρ_univ (ρ : ℝ) (f : Ω ι → ℝ) :
    Tρ (ι := ι) ρ f = C_Sρ (ι := ι) ρ (Finset.univ : Finset ι) f := by
  simpa [Tρ_on_univ] using (Tρ_on_eq_C_Sρ (ι := ι) ρ (Finset.univ : Finset ι) f)

/-- One-coordinate `2 → 4` bound, global form: for `3ρ² ≤ 1`,
`avg |T_{ρ,i} f|⁴ ≤ avg (C₁ i (|f|²))²`. -/
lemma coord_hc_global
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (i : ι) (f : Ω ι → ℝ) :
  avg (fun x => |Tρ_coord ρ i f x|^4)
    ≤ avg (fun x => (C₁ i (fun y => (|f y|)^2) x)^2) := by
  -- the conditional version with `T = univ \ {i}`, then `avg_preserves_CS`
  have hi : i ∉ (Finset.univ \ {i} : Finset ι) := by simp
  have key := coord_hc_conditional_strong_avg ρ hρ i (Finset.univ \ {i}) hi f
  simpa [avg_preserves_CS] using key

/-- Jensen (`L²` contraction) for `C₁`, averaged: `avg (C₁ i u)² ≤ avg u²`. -/
lemma avg_sq_after_C₁ (i : ι) (u : Ω ι → ℝ) :
  avg (fun x => (C₁ i u x)^2) ≤ avg (fun x => (u x)^2) := by
  have hpt : ∀ x, (C₁ i u x)^2 ≤ C₁ i (fun y => (u y)^2) x :=
    C₁_pointwise_Jensen i u
  calc
    avg (fun x => (C₁ i u x)^2)
        ≤ avg (fun x => C₁ i (fun y => (u y)^2) x) := by
            apply avg_le_avg; exact hpt
    _ = avg (fun y => (u y)^2) :=
            avg_preserves_C₁ i (fun y => (u y)^2)

/-- Jensen's inequality for squaring: `(avg |f|²)² ≤ avg |f|⁴`. -/
lemma sq_avg_pow2_le_avg_pow4 (f : Ω ι → ℝ) :
  (avg (fun x => (|f x|)^2))^2 ≤ avg (fun x => |f x|^4) := by
  classical
  -- `C_S univ u` is the constant `avg u`
  have key := avg_sq_after_C_S (Finset.univ : Finset ι) (fun y => |f y|^2)
  rw [C_univ_const] at key
  simp only [pow_two] at key
  have key' : (avg fun y => |f y| ^ 2) ^ 2 ≤ avg (fun y => |f y| ^ 4) := by
    have h1 : (avg fun y => |f y| ^ 2) ^ 2 = (avg fun y => |f y| ^ 2) * (avg fun y => |f y| ^ 2) := by ring
    rw [h1]
    calc (avg fun y => |f y| ^ 2) * (avg fun y => |f y| ^ 2)
        = avg (fun x : Ω ι => (avg fun y => |f y| ^ 2) * (avg fun y => |f y| ^ 2)) := by
          unfold avg; simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ avg (fun x => |f x| ^ 2 * |f x| ^ 2) := by
          convert key using 1
          · congr 1; ext x; ring_nf
          · congr 1; ext x; ring_nf
      _ = avg (fun x => |f x| ^ 4) := by
          congr 1; ext x; ring_nf
  exact key'

/-- Jensen for `C₁`, pushed through `C_S S`:
`avg (C_S S ((C₁ i u)²)) ≤ avg (C_S S (u²))`. -/
lemma avg_sq_after_C₁_under_CS
  (S : Finset ι) (i : ι) (u : Ω ι → ℝ) :
  avg (fun x => C_S S (fun z => (C₁ i u z)^2) x)
    ≤ avg (fun x => C_S S (fun z => (u z)^2) x) := by
  simpa [avg_preserves_CS] using avg_sq_after_C₁ i u

omit [Fintype ι] in
/-- Tower property (right-of-subset): if `S ⊆ T`, then conditioning first on `S`
    and then on `T` is the same as conditioning on `T`.  Here `C_S U`
    averages over the coordinates in `U`. -/
lemma C_S_tower_right_of_subset {S T : Finset ι} (hST : S ⊆ T) (u : Ω ι → ℝ) :
  C_S T (C_S S u) = C_S T u := by
  classical
  induction T using Finset.induction generalizing S with
  | empty =>
    have hSempty : S = (∅ : Finset ι) := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact Finset.notMem_empty x (hST hx)
    simp [hSempty]
  | @insert i T' hi IH =>
    by_cases hiS : i ∈ S
    · -- Case i ∈ S
      have hSdecomp : S = insert i (S.erase i) := (Finset.insert_erase hiS).symm
      have hiSe : i ∉ S.erase i := Finset.notMem_erase _ _
      have hSe_sub_T' : S.erase i ⊆ T' := by
        intro x hx
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have hxT : x ∈ insert i T' := hST hxS
        simp at hxT
        cases hxT with
        | inl eq => subst eq; exact (Finset.ne_of_mem_erase hx rfl).elim
        | inr mem => exact mem
      calc C_S (insert i T') (C_S S u)
          = C₁ i (C_S T' (C_S S u)) := C_insert T' i hi (C_S S u)
        _ = C₁ i (C_S T' (C_S (insert i (S.erase i)) u)) := by
            simp only [← hSdecomp]
        _ = C₁ i (C_S T' (C₁ i (C_S (S.erase i) u))) := by
            simp only [C_insert (S.erase i) i hiSe u]
        _ = C₁ i (C₁ i (C_S T' (C_S (S.erase i) u))) := by
            rw [(C₁_C_S_comm i T' hi (C_S (S.erase i) u)).symm]
        _ = C₁ i (C_S T' (C_S (S.erase i) u)) := C₁_idem i (C_S T' (C_S (S.erase i) u))
        _ = C₁ i (C_S T' u) := by rw [IH hSe_sub_T']
        _ = C_S (insert i T') u := (C_insert T' i hi u).symm
    · -- Case i ∉ S, then S ⊆ T'
      have hST' : S ⊆ T' := by
        intro x hx
        have hxT : x ∈ insert i T' := hST hx
        simp at hxT
        cases hxT with
        | inl eq => subst eq; contradiction
        | inr mem => exact mem
      calc C_S (insert i T') (C_S S u)
          = C₁ i (C_S T' (C_S S u)) := by rw [C_insert T' i hi]
        _ = C₁ i (C_S T' u) := by rw [IH hST']
        _ = C_S (insert i T') u := by rw [← C_insert T' i hi]

/-- `L²` antitonicity of conditional expectation: if `S ⊆ T`, conditioning on the larger set
`T` gives the smaller `L²` norm, `avg (C_S T u)² ≤ avg (C_S S u)²`. -/
lemma avg_sq_C_S_antitone {S T : Finset ι} (hST : S ⊆ T) (u : Ω ι → ℝ) :
  avg (fun x => (C_S T u x)^2) ≤ avg (fun x => (C_S S u x)^2) := by
  have tower : C_S T (C_S S u) = C_S T u := C_S_tower_right_of_subset hST u
  have jensen : avg (fun x => (C_S T (C_S S u) x)^2)
                 ≤ avg (fun x => (C_S S u x)^2) :=
    avg_sq_after_C_S T (C_S S u)
  calc avg (fun x => (C_S T u x)^2)
      = avg (fun x => (C_S T (C_S S u) x)^2) := by rw [← tower]
    _ ≤ avg (fun x => (C_S S u x)^2) := jensen


/-!
  ## Folds along a coordinate list and the per-coordinate fourth-moment step
-/

omit [Fintype ι] in
lemma C₁_nonneg (i : ι) {u : Ω ι → ℝ} (hu : ∀ x, 0 ≤ u x) : ∀ x, 0 ≤ C₁ i u x := by
  intro x
  unfold C₁
  have h1 : 0 ≤ u x := hu x
  have h2 : 0 ≤ u (flipAt i x) := hu (flipAt i x)
  positivity

omit [Fintype ι] in
lemma C_S_nonneg (S : Finset ι) {u : Ω ι → ℝ} (hu : ∀ x, 0 ≤ u x) : ∀ x, 0 ≤ C_S S u x := by
  induction S using Finset.induction with
  | empty => intro x; simp [C_S]; exact hu x
  | insert i T hi IH =>
    intro x
    rw [C_insert T i hi]
    exact C₁_nonneg i IH x

/-- If `S k = univ \ (take k L)` for every `k`, the `k`-th element of `L` is not in
`S (k+1)`. -/
lemma list_elem_not_in_succ_S
  {L : List ι} {S : ℕ → Finset ι}
  (hS : ∀ k, S k = Finset.univ \ (List.take k L).toFinset)
  {k : ℕ} (hk : k < L.length) :
  L[k] ∉ S (k+1) := by
  rw [hS (k+1)]
  simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and, not_not]
  rw [List.take_add_one]
  simp

/-- If `S k = univ \ (take k L)` for every `k` and no `L[k]` occurs in `take k L`, then
`S k = insert L[k] (S (k+1))`. -/
lemma S_decomp_as_insert
  {L : List ι} {S : ℕ → Finset ι}
  (hS : ∀ k, S k = Finset.univ \ (List.take k L).toFinset)
  (get_not_in_take : ∀ {k : ℕ} (hk : k < L.length), L[k] ∉ List.take k L)
  {k : ℕ} (hk : k < L.length) :
  S k = insert L[k] (S (k+1)) := by
  rw [hS k, hS (k+1)]
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, Finset.mem_insert, true_and]
  constructor
  · intro hj
    by_cases h : j = L[k]
    · exact Or.inl h
    · right
      intro h_contra
      have h_take_succ : List.take (k+1) L = List.take k L ++ [L[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]
        simp
      rw [h_take_succ, List.mem_append, List.mem_singleton] at h_contra
      cases h_contra with
      | inl h1 => exact hj h1
      | inr h1 => exact h h1
  · intro hj
    cases hj with
    | inl h =>
      rw [h]
      exact get_not_in_take hk
    | inr h =>
      intro h_contra
      apply h
      have h_take_succ : List.take (k+1) L = List.take k L ++ [L[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]
        simp
      rw [h_take_succ, List.mem_append, List.mem_singleton]
      left
      exact h_contra

/-- If `i ∉ S`, then `C_S` is an L²-contraction even after commuting through `C₁ i`. -/
lemma avg_sq_C₁_comm_C_S_le
  (i : ι) (S : Finset ι) (hi : i ∉ S) (u : Ω ι → ℝ) :
  avg (fun x => (C₁ i (C_S S u) x)^2) ≤ avg (fun x => (C₁ i u x)^2) := by
  have h_comm : C₁ i (C_S S u) = C_S S (C₁ i u) := C₁_C_S_comm i S hi u
  calc
    avg (fun x => (C₁ i (C_S S u) x)^2)
        = avg (fun x => (C_S S (C₁ i u) x)^2) := by
            congr 1; ext x; rw [h_comm]
      _ ≤ avg (fun x => (C₁ i u x)^2) :=
            avg_sq_after_C_S S (C₁ i u)

/-- In a list without duplicates, `L[k]` does not occur in `take k L`. -/
lemma get_not_in_take_of_nodup {α} [DecidableEq α]
    {L : List α} (hL : L.Nodup) :
    ∀ {k} (hk : k < L.length), L[k] ∉ L.take k := by
  intro k hk hmem
  obtain ⟨n, hn_len, hn_eq⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_take] at hn_len
  have ⟨hn_lt_k, hn_lt_len⟩ := Nat.lt_min.mp hn_len
  have h_eq : L[n] = L[k] := by
    have : (List.take k L)[n] = L[n] := by
      simp [List.getElem_take]
    rw [← this, hn_eq]
  have : n ≠ k := ne_of_lt hn_lt_k
  exact absurd (hL.getElem_inj_iff.mp h_eq) this

/-- For `L = univ.toList`, `univ \ take k L = insert L[k] (univ \ take (k+1) L)`. -/
lemma S_decomp_of_univ_toList {ι} [Fintype ι] [DecidableEq ι]
    {k} (hk : k < (Finset.univ : Finset ι).toList.length) :
    let L := (Finset.univ : Finset ι).toList
    let i_k := L.get ⟨k, hk⟩
    Finset.univ \ (List.take k L).toFinset
      = insert i_k (Finset.univ \ (List.take (k+1) L).toFinset) := by
  classical
  intro L i_k
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_toFinset]
  constructor
  · intro hj
    by_cases h : j = i_k
    · exact Or.inl h
    · right
      intro hmem
      apply hj
      have h_take_succ : List.take (k+1) L = List.take k L ++ [L.get ⟨k, hk⟩] :=
        (List.take_concat_get' L k hk).symm
      rw [h_take_succ, List.mem_append, List.mem_singleton] at hmem
      cases hmem with
      | inl h1 => exact h1
      | inr h1 =>
        exfalso
        apply h
        rw [h1]
  · intro hj
    cases hj with
    | inl h =>
      rw [h]
      show L.get ⟨k, hk⟩ ∉ List.take k L
      simp only [List.get_eq_getElem]
      exact get_not_in_take_of_nodup (Finset.nodup_toList Finset.univ) hk
    | inr h =>
      intro hmem
      apply h
      have h_take_succ : List.take (k+1) L = List.take k L ++ [L.get ⟨k, hk⟩] :=
        (List.take_concat_get' L k hk).symm
      rw [h_take_succ, List.mem_append, List.mem_singleton]
      exact Or.inl hmem

omit [Fintype ι] in
/-- One more step of the coordinate-by-coordinate fold defining `Tρ`: the fold over
`take (k+1) L` is `Tρ_coord ρ L[k]` applied to the fold over `take k L`. -/
lemma fk_succ (L : List ι) (ρ : ℝ) (f : Ω ι → ℝ)
    {k} (hk : k < L.length) :
  let i_k := L.get ⟨k, hk⟩
  ( (List.take (k+1) L).foldl (fun g i => Tρ_coord ρ i g) f
  = Tρ_coord ρ i_k ((List.take k L).foldl (fun g i => Tρ_coord ρ i g) f) ) := by
  classical
  intro i_k
  have : List.take (k+1) L = List.take k L ++ [L.get ⟨k, hk⟩] :=
    (List.take_concat_get' L k hk).symm
  rw [this, List.foldl_append]
  rfl

/-- The fold of `Tρ_coord` over all of `L = univ.toList` is `Tρ ρ f`. -/
lemma fk_final (L : List ι) (ρ : ℝ) (f : Ω ι → ℝ)
    (hL : (Finset.univ : Finset ι).toList = L) :
  (List.take L.length L).foldl (fun g i => Tρ_coord ρ i g) f = Tρ ρ f := by
  classical
  simp [hL, Tρ]

/-- For `3ρ² ≤ 1`, one coordinate of noise does not increase the fourth moment:
`avg |T_{ρ,i} g|⁴ ≤ avg |g|⁴` (the same statement as `avg_fourth_after_Tρ_coord_le`). -/
lemma fourth_moment_nonincreasing_step
  (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1)
  {ι} [Fintype ι] [DecidableEq ι]
  (i : ι) (g : Ω ι → ℝ) :
  avg (fun x => |Tρ_coord ρ i g x|^4) ≤ avg (fun x => |g x|^4) := by
  have h_ptw := coord_hc_along_i ρ hρ i g
  -- avg(C₁ i |Tρ g|^4) ≤ avg((C₁ i |g|^2)^2) ≤ avg(C₁ i |g|^4) = avg |g|^4
  have : avg (fun x => C₁ i (fun y => |Tρ_coord ρ i g y|^4) x)
           ≤ avg (fun x => C₁ i (fun y => |g y|^4) x) := by
    -- Jensen: (C₁ i u)^2 ≤ C₁ i (u^2)
    have J : ∀ x, (C₁ i (fun y => |g y|^2) x)^2
                    ≤ C₁ i (fun y => |g y|^4) x := by
      intro x
      have := C₁_pointwise_Jensen i (fun y => |g y|^2) x
      have : C₁ i (fun y => (|g y|^2)^2) x = C₁ i (fun y => |g y|^4) x := by
        congr 1; ext y; ring
      linarith
    simp only [avg]
    gcongr with x _
    exact (h_ptw x).trans (J x)
  rw [avg_preserves_C₁, avg_preserves_C₁] at this
  exact this
