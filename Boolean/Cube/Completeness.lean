import Boolean.Cube.Character
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
open Finset

namespace Boolean

open BigOperators Real

namespace MultilinearPoly

open scoped BigOperators

noncomputable section

/-!
# Completeness of the biased-cube characters

The kernel identity `∑_S χ_S(x) χ_S(y) = [x = y] / w(x)` for the `p`-biased characters
`cubeCharacter n p S` on `{0,1}^n`, where `w = cubeWeight n p` is the product weight
(`sum_cubeCharacter_mul_cubeCharacter`). This is the completeness statement behind biased-cube
Fourier inversion and Parseval. The file also records that `cubeWeight` is positive for
`0 < p < 1`.

The proof is a finite sum identity over `{0,1}^n`: the kernel factors into a product of
per-coordinate factors `1 + stdBit p (x i) * stdBit p (y i)`, each of which vanishes when
`x i ≠ y i`.
-/

/-- The standardized bit `(b - p) / √(p (1 - p))`, a coordinate factor of `cubeCharacter`. -/
private noncomputable def stdBit (p : ℝ) (b : Bool) : ℝ :=
  (((if b then 1 else 0) : ℝ) - p) / Real.sqrt (p * (1 - p))

/-- `∑_{S ⊆ [n]} ∏_{i ∈ S} a_i = ∏_i (1 + a_i)`. -/
lemma sum_all_finsets_prod_eq_prod_one_add (n : ℕ) (a : Fin n → ℝ) :
    (∑ S : Finset (Fin n), ∏ i ∈ S, a i) = ∏ i : Fin n, (1 + a i) := by
  classical
  have huniv :
      (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
    ext S
    constructor
    · intro _
      -- Every finset is a subset of `univ`.
      simp only [Finset.powerset_univ, Finset.mem_univ]
    · intro _
      -- Membership in `Finset.univ` is trivial.
      simp only [Finset.mem_univ]
  -- Rewrite the universal finset-of-finsets as the powerset, then use `prod_one_add`.
  rw [huniv]
  -- `∏ i : Fin n` is definitionally `∏ i ∈ (Finset.univ : Finset (Fin n))`.
  simpa using (Finset.prod_one_add (s := (Finset.univ : Finset (Fin n))) (f := a)).symm

/-- The one-coordinate kernel: `1 + stdBit p b₁ * stdBit p b₂` is `1 / p` or `1 / (1 - p)` when
`b₁ = b₂` (according as the bit is `true` or `false`), and `0` otherwise. -/
lemma one_add_stdBit_mul_stdBit_eq (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (b₁ b₂ : Bool) :
    1 + stdBit p b₁ * stdBit p b₂ =
      if b₁ = b₂ then (if b₁ then (1 / p) else (1 / (1 - p))) else 0 := by
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hp1_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
  have hp1_ne : (1 - p : ℝ) ≠ 0 := ne_of_gt hp1_pos
  have hz_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hsqrt_ne : Real.sqrt (p * (1 - p)) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 hz_pos)
  have hsqrt_sq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) := by
    simpa using (Real.sq_sqrt (le_of_lt hz_pos))
  -- After case-splitting, everything is a concrete rational identity.
  cases b₁ <;> cases b₂ <;>
    simp [stdBit, div_eq_mul_inv] <;>
    field_simp [hp_ne, hp1_ne, hsqrt_ne] <;>
    -- Avoid `simp` canceling a common factor and producing `A = B ∨ p = 0`.
    simp only [hsqrt_sq] <;>
    ring_nf

/-- Completeness of the biased characters: `∑_S χ_S(x) χ_S(y)` equals `1 / cubeWeight n p x` if
`x = y` and `0` otherwise, for `0 < p < 1`. -/
lemma sum_cubeCharacter_mul_cubeCharacter (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), cubeCharacter n p S x * cubeCharacter n p S y) =
      if x = y then 1 / cubeWeight n p x else 0 := by
  classical
  -- Expand each term as a product over `S` of per-coordinate factors.
  have hterm :
      ∀ S : Finset (Fin n),
        cubeCharacter n p S x * cubeCharacter n p S y =
          ∏ i ∈ S, (stdBit p (x i) * stdBit p (y i)) := by
    intro S
    -- `cubeCharacter` is a product over `S` of standardized bits.
    simp [cubeCharacter, stdBit, Finset.prod_mul_distrib]
  -- Sum over all subsets using the general `∑_{S} ∏_{i∈S} a_i = ∏_i (1+a_i)` identity.
  have hsum :
      (∑ S : Finset (Fin n), cubeCharacter n p S x * cubeCharacter n p S y) =
        ∏ i : Fin n, (1 + (stdBit p (x i) * stdBit p (y i))) := by
    simp_rw [hterm]
    simpa using (sum_all_finsets_prod_eq_prod_one_add (n := n) (a := fun i => stdBit p (x i) * stdBit p (y i)))
  -- Evaluate the kernel product: it is `0` unless `x=y`, and in that case it is `1/weight`.
  by_cases hxy : x = y
  · subst hxy
    have ha_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    have hp1_ne : (1 - p : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hp_lt_one)
    -- Pointwise, `1 + stdBit(b)^2` equals `1/p` if `b=true` and `1/(1-p)` if `b=false`.
    have hcoord :
        (fun i : Fin n => (1 + stdBit p (x i) * stdBit p (x i))) =
          fun i : Fin n => if x i then (1 / p) else (1 / (1 - p)) := by
      funext i
      simpa using (one_add_stdBit_mul_stdBit_eq (p := p) hp_pos hp_lt_one (b₁ := x i) (b₂ := x i))
    -- Combine across coordinates and simplify to `1 / cubeWeight`.
    rw [hsum]
    simp [hcoord, cubeWeight, Finset.prod_ite, div_eq_mul_inv, mul_comm]
  · -- If `x ≠ y`, pick a coordinate where they differ; its factor is `0`, so the whole product is `0`.
    have hex : ∃ i : Fin n, x i ≠ y i := by
      classical
      -- If all coordinates were equal, we would have `x=y`.
      by_contra h
      apply hxy
      funext i
      have : ¬ x i ≠ y i := by
        intro hne
        exact h ⟨i, hne⟩
      exact (not_ne_iff.mp this)
    rcases hex with ⟨i0, hi0⟩
    rw [hsum]
    have h0 :
        (1 + (stdBit p (x i0) * stdBit p (y i0))) = 0 := by
      -- `b₁ ≠ b₂` forces this factor to be `0` by the explicit formula.
      by_cases hEq : x i0 = y i0
      · exact (hi0 hEq).elim
      · simpa [hEq] using (one_add_stdBit_mul_stdBit_eq (p := p) hp_pos hp_lt_one (b₁ := x i0) (b₂ := y i0))
    -- One zero factor forces the whole product to be zero.
    have hprod :
        (∏ i : Fin n, (1 + stdBit p (x i) * stdBit p (y i))) = 0 := by
      classical
      have hi0' : i0 ∈ (Finset.univ : Finset (Fin n)) := by simp
      have :
          (∏ i ∈ (Finset.univ : Finset (Fin n)),
              (1 + stdBit p (x i) * stdBit p (y i))) = 0 :=
        Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin n))) (f := fun i : Fin n =>
          (1 + stdBit p (x i) * stdBit p (y i))) hi0' h0
      simpa using this
    simp [hxy, hprod]

lemma cubeWeight_pos (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (x : Fin n → Bool) :
    0 < cubeWeight n p x := by
  classical
  unfold cubeWeight
  refine Finset.prod_pos ?_
  intro i hi
  by_cases hx : x i
  · simpa [hx] using hp_pos
  · simpa [hx] using (sub_pos.mpr hp_lt_one)

lemma cubeWeight_ne_zero (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (x : Fin n → Bool) :
    cubeWeight n p x ≠ 0 := by
  exact ne_of_gt (cubeWeight_pos (n := n) (p := p) hp_pos hp_lt_one x)

end

end MultilinearPoly

end Boolean
