import Boolean.Cube.Character
import Slice.Harmonic.DegreeProjection
open Finset

namespace Boolean

open BigOperators Real

namespace MultilinearPoly
open Slice

open scoped BigOperators

noncomputable section

/-!
# The derivative-norm inequality on the biased cube

Lemma 5.4 ("derivative-norm") of Filmus–Kindler–Mossel–Wimmer, *Invariance Principle on the
Slice* (CCC 2016), on the biased cube, proved in the basis `ω_S` of biased characters
(`cubeInfluenceBool_le_of_degree_le`): for `f` of degree at most `d < n`, the influence of
coordinate `i` is bounded by `2d / (p(1-p)(n-d)) · Var f` plus `2n / (p(1-p)(n-d))` times the
slice influence of `i`.

We work directly with the biased-cube characters `cubeCharacter n p S` and the Fourier
coefficients `cubeFourierCoeff n p f S := ⟪f, ω_S⟫`. The proof follows the paper's argument:

* express the influence as a sum of squared coefficients;
* average over a second index `j` and use the degree cutoff `|S| ≤ d`;
* apply the elementary inequality `a^2 ≤ 2 b^2 + 2 (a-b)^2`;
* bound the sum of coefficient differences by the swap-difference `L²` quantity, using
  orthonormality (Bessel's inequality);
* bound the remaining sum `∑_{i ∉ S} |S| ω̂(S)²` by `d · Var f`.

The statements here are on the cube only; transfer to the slice goes through `L²` invariance.
-/

/-- The permutation of `{0,1}^n` induced by a permutation `σ` of the coordinates:
`x ↦ x ∘ σ`. -/
noncomputable def permuteBool {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := fun i => x (σ i)
  invFun x := fun i => x (σ⁻¹ i)
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext i
    simp

/-- The map on `{0,1}^n` that exchanges coordinates `i` and `j`. -/
noncomputable def swapBool {n : ℕ} (i j : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  permuteBool (Equiv.swap i j)

/-- `f` with coordinates `i` and `j` exchanged: `x ↦ f (x ∘ (i j))`. -/
noncomputable def swapFn {n : ℕ} (f : (Fin n → Bool) → ℝ) (i j : Fin n) : (Fin n → Bool) → ℝ :=
  fun x => f (swapBool i j x)

/-- The swap influence `‖f - f^{(i j)}‖²` in `L²` of the `p`-biased measure. -/
noncomputable def cubeSwapInfluenceBool (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (i j : Fin n) : ℝ :=
  cubeL2Sq n p (fun x => f x - swapFn f i j x)

/-- The slice influence of coordinate `i`: the average over `j` of the swap influence
`‖f - f^{(i j)}‖²`. -/
noncomputable def cubeSliceInfluenceBool (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  (1 / n) * ∑ j : Fin n, cubeSwapInfluenceBool n p f i j

/-- The `p`-biased influence of coordinate `i`: `(1/(p(1-p))) ∑_{S ∋ i} ω̂(S)²`. -/
noncomputable def cubeInfluenceBool (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  (1 / (p * (1 - p))) *
    ∑ S : Finset (Fin n), (if i ∈ S then (cubeFourierCoeff n p f S) ^ 2 else 0)

/-- The `p`-biased mean of `f`, its Fourier coefficient at `∅`. -/
noncomputable def cubeMeanBool (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  cubeFourierCoeff n p f ∅

/-- The `p`-biased variance of `f`: `‖f‖² - (mean f)²`. -/
noncomputable def cubeVarBool (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  cubeL2Sq n p f - (cubeMeanBool n p f) ^ 2

lemma cubeFourierCoeff_sub (n : ℕ) (p : ℝ) (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    cubeFourierCoeff n p (fun x => f x - g x) S =
      cubeFourierCoeff n p f S - cubeFourierCoeff n p g S := by
  simp [cubeFourierCoeff, cubeInner_sub_left]

lemma cubeWeight_swap (n : ℕ) (p : ℝ) (i j : Fin n) (x : Fin n → Bool) :
    cubeWeight n p (swapBool i j x) = cubeWeight n p x := by
  classical
  -- Invariance under permuting coordinates: `∏_k g(σ k) = ∏_k g(k)`.
  have h :=
    (Fintype.prod_equiv (Equiv.swap i j)
      (fun k : Fin n => if x ((Equiv.swap i j) k) then p else (1 - p))
      (fun k : Fin n => if x k then p else (1 - p))
      (by intro k; simp))
  show (∏ k, if x ((Equiv.swap i j) k) = true then p else 1 - p) =
      ∏ k, if x k = true then p else 1 - p
  exact h

lemma cubeCharacter_swap (n : ℕ) (p : ℝ) (i j : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    cubeCharacter n p S (swapBool i j x) = cubeCharacter n p (S.image (Equiv.swap i j)) x := by
  classical
  -- Unfold to products over `S` and transport along the bijection `k ↦ swap i j k`.
  unfold cubeCharacter swapBool permuteBool
  -- Use `prod_bij` to rewrite the product over `S` as one over `S.image swap`.
  refine (Finset.prod_bij (s := S) (t := S.image (Equiv.swap i j))
    (f := fun k : Fin n =>
      ((if x ((Equiv.swap i j) k) then 1 else 0) - p) / Real.sqrt (p * (1 - p)))
    (g := fun k : Fin n =>
      ((if x k then 1 else 0) - p) / Real.sqrt (p * (1 - p)))
    (i := fun k _ => (Equiv.swap i j) k) ?_ ?_ ?_ ?_)
  · intro k hk
    exact Finset.mem_image_of_mem (Equiv.swap i j) hk
  · intro a₁ _ a₂ _ h
    exact (Equiv.swap i j).injective h
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · intro k hk
    simp

lemma cubeFourierCoeff_swap (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (i j : Fin n)
    (S : Finset (Fin n)) :
    cubeFourierCoeff n p (swapFn f i j) S =
      cubeFourierCoeff n p f (S.image (Equiv.swap i j)) := by
  classical
  unfold cubeFourierCoeff cubeInner swapFn
  -- Change variables `x ↦ swapBool i j x` in the cube sum.
  have hchange :
      (∑ x : Fin n → Bool,
          f (swapBool i j x) * cubeCharacter n p S x * cubeWeight n p x) =
        ∑ x : Fin n → Bool,
          f x * cubeCharacter n p S (swapBool i j x) * cubeWeight n p (swapBool i j x) := by
    refine (Fintype.sum_equiv (swapBool i j)
      (fun x : Fin n → Bool => f (swapBool i j x) * cubeCharacter n p S x * cubeWeight n p x)
      (fun x : Fin n → Bool => f x * cubeCharacter n p S (swapBool i j x) * cubeWeight n p (swapBool i j x))
      ?_)
    intro x
    -- `swapBool` is an involution.
    have : swapBool i j (swapBool i j x) = x := by
      ext k
      simp [swapBool, permuteBool]
    simp [this, mul_left_comm, mul_comm]
  -- Rewrite the character and the weight after the change of variables.
  calc
    cubeFourierCoeff n p (swapFn f i j) S
        = ∑ x : Fin n → Bool, f (swapBool i j x) * cubeCharacter n p S x * cubeWeight n p x := by
            rfl
    _ = ∑ x : Fin n → Bool, f x * cubeCharacter n p S (swapBool i j x) * cubeWeight n p (swapBool i j x) := hchange
    _ = ∑ x : Fin n → Bool, f x * cubeCharacter n p (S.image (Equiv.swap i j)) x * cubeWeight n p x := by
          refine Finset.sum_congr rfl ?_
          intro x _
          simp [cubeCharacter_swap, cubeWeight_swap, mul_left_comm, mul_comm]

lemma sq_le_two_mul_sq_add_two_mul_sq_sub (a b : ℝ) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * (a - b) ^ 2 := by
  have hxy : 2 * (a - b) * b ≤ (a - b) ^ 2 + b ^ 2 := two_mul_le_add_sq (a - b) b
  nlinarith [hxy]

/-- Bessel's inequality for a finite collection of biased-cube Fourier coefficients. -/
lemma sum_cubeFourierCoeff_sq_le_cubeL2Sq
    (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → Bool) → ℝ) (s : Finset (Finset (Fin n))) :
    (∑ S ∈ s, (cubeFourierCoeff n p f S) ^ 2) ≤ cubeL2Sq n p f := by
  classical
  let hat : Finset (Fin n) → ℝ := cubeFourierCoeff n p f
  let g : (Fin n → Bool) → ℝ := fun x =>
    ∑ S ∈ s, (hat S) * cubeCharacter n p S x
  have hfg :
      ⟪f, g⟫cube[n,p] = ∑ S ∈ s, (hat S) ^ 2 := by
    unfold g
    have hsum := cubeInner_sum_right (n := n) (p := p) (s := s) (f := f)
      (G := fun S x => (hat S) * cubeCharacter n p S x)
    rw [hsum]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [cubeInner_smul_right, pow_two]
    rfl
  have hg :
      cubeL2Sq n p g = ∑ S ∈ s, (hat S) ^ 2 := by
    simpa [g, pow_two] using
      (cubeL2Sq_sum_cubeCharacter (n := n) (p := p) hp_pos hp_lt_one s (fun S => hat S))
  have hnonneg : 0 ≤ cubeL2Sq n p (fun x => f x - g x) := by
    unfold cubeL2Sq
    refine Finset.sum_nonneg ?_
    intro x _
    have hw : 0 ≤ cubeWeight n p x := cubeWeight_nonneg (n := n) (p := p)
      (hp0 := le_of_lt hp_pos) (hp1 := le_of_lt hp_lt_one) x
    exact mul_nonneg (sq_nonneg (f x - g x)) hw
  have hdiff :
      cubeL2Sq n p (fun x => f x - g x) =
        cubeL2Sq n p f - ∑ S ∈ s, (hat S) ^ 2 := by
    have hsub := cubeL2Sq_sub_eq (n := n) (p := p) (f := f) (g := g)
    linarith [hsub, hg, hfg]
  have hcoeff_bound :
      (∑ S ∈ s, (hat S) ^ 2) ≤ cubeL2Sq n p f := by
    linarith [hnonneg, hdiff]
  simpa [hat] using hcoeff_bound

/-! ### Main inequality (CCC2016 Lemma 5.4, cube-side) -/

set_option maxHeartbeats 100000 in
/-- Lemma 5.4 of FKMW on the biased cube: if `0 < p < 1`, `d < n` and `f` has no Fourier weight
above degree `d`, then for every coordinate `i`,
`Inf_i f ≤ 2d / (p(1-p)(n-d)) · Var f + 2n / (p(1-p)(n-d)) · Inf^slice_i f`. -/
lemma cubeInfluenceBool_le_of_degree_le (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → Bool) → ℝ) (d : ℕ) (hd_lt_n : d < n)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → cubeFourierCoeff n p f S = 0)
    (i : Fin n) :
    cubeInfluenceBool n p f i ≤
      (2 * (d : ℝ) / (p * (1 - p) * (n - d))) * cubeVarBool n p f +
      (2 * (n : ℝ) / (p * (1 - p) * (n - d))) * cubeSliceInfluenceBool n p f i := by
  classical
  have hp1_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hp1_ne : (1 - p : ℝ) ≠ 0 := ne_of_gt hp1_pos
  have hnd_pos : 0 < (n - d : ℕ) := Nat.sub_pos_of_lt hd_lt_n
  have hnd_posR : 0 < (n - d : ℝ) := by
    have : (n - d : ℝ) = ((n - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hd_lt_n)]
    rw [this]
    exact Nat.cast_pos.mpr hnd_pos
  have hn_pos : 0 < (n : ℝ) := by
    have : 0 < n := Nat.pos_of_ne_zero (by
      intro hn0
      subst hn0
      exact Fin.elim0 i)
    exact_mod_cast this

  let hat : Finset (Fin n) → ℝ := cubeFourierCoeff n p f

  -- The "moved" sum `∑_{i ∉ S} |S| ω̂(S)²` of the paper's argument.
  let movedSum : ℝ :=
    ∑ S : Finset (Fin n), if i ∈ S then 0 else (S.card : ℝ) * (hat S) ^ 2
  -- The sum of squared coefficient differences between `S ∋ i` and `S` with `i` replaced by `j`.
  let diffSum : ℝ :=
    ∑ S : Finset (Fin n),
      if hi : i ∈ S then
        ∑ j : Fin n, if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2
      else 0

  -- Step 1: reindex the moved sum.
  have hmove :
      (∑ S : Finset (Fin n),
          if hi : i ∈ S then
            ∑ j : Fin n, if j ∈ S then 0 else (hat (insert j (S.erase i))) ^ 2
          else 0) =
        movedSum := by
    -- Apply the generic coefficient reindexing lemma to the dummy polynomial with coeff = `hat`.
    let pHat : MultilinearPoly n := ⟨hat⟩
    have :
        (∑ S : Finset (Fin n),
            if hi : i ∈ S then
              ∑ j : Fin n, if j ∈ S then 0 else (pHat.coeff (insert j (S.erase i))) ^ 2
            else 0) =
          ∑ A : Finset (Fin n), if i ∈ A then 0 else (A.card : ℝ) * (pHat.coeff A) ^ 2 := by
      simpa using (MultilinearPoly.sum_swapInSet_coeff_sq_eq_sum_card_coeff_sq (n := n) (p := pHat) i)
    simpa [movedSum, pHat] using this

  -- Step 2: the degree cutoff gives `movedSum ≤ d · ∑_S ω̂(S)²`.
  have hmoved :
      movedSum ≤ (d : ℝ) * (∑ S : Finset (Fin n), (hat S) ^ 2) := by
    let pHat : MultilinearPoly n := ⟨hat⟩
    have hdeg' : ∀ S : Finset (Fin n), d < S.card → pHat.coeff S = 0 := by
      intro S hS
      simpa [pHat, hat] using hdeg S hS
    have :=
      MultilinearPoly.sum_ite_not_mem_mul_coeff_sq_le (n := n) (d := d) (p := pHat) i hdeg'
    simpa [movedSum, pHat, hat, pow_two] using this

  -- Bessel inequality on the cube characters.
  have sum_sq_hat_le_cubeL2Sq (s : Finset (Finset (Fin n))) :
      (∑ S ∈ s, (hat S) ^ 2) ≤ cubeL2Sq n p f := by
    simpa [hat] using
      (sum_cubeFourierCoeff_sq_le_cubeL2Sq
        (n := n) (p := p) hp_pos hp_lt_one f s)

  -- The "variance" bound: nonempty coefficients are controlled by `cubeVarBool`.
  have sum_sq_hat_nonempty_le_cubeVar :
      (∑ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2)) ≤ cubeVarBool n p f := by
    classical
    -- Apply Bessel to `f - cubeMeanBool`.
    let f0 : (Fin n → Bool) → ℝ := fun x => f x - cubeMeanBool n p f
    -- Nonempty coefficients are unchanged by subtracting the mean.
    have hcoeff_nonempty (S : Finset (Fin n)) (hS : S ≠ ∅) : cubeFourierCoeff n p f0 S = hat S := by
      -- `cubeMean` is the ∅-coefficient, and characters of nonempty sets have mean 0.
      have hconst :
          cubeFourierCoeff n p (fun _ : Fin n → Bool => cubeMeanBool n p f) S = 0 := by
        -- Expand constant as `cubeMean * ω_∅` and use orthonormality.
        have :
            cubeFourierCoeff n p (fun _ : Fin n → Bool => cubeMeanBool n p f) S =
              cubeMeanBool n p f * cubeFourierCoeff n p (cubeCharacter n p ∅) S := by
          -- constant = cubeMean * ω_∅
          unfold cubeFourierCoeff cubeInner
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x _
          simp [cubeCharacter, mul_left_comm, mul_comm]
        -- `cubeFourierCoeff ω_∅ S = ⟪ω_∅, ω_S⟫ = 0` for S ≠ ∅.
        have horth : cubeFourierCoeff n p (cubeCharacter n p ∅) S = 0 := by
          have : ⟪cubeCharacter n p ∅, cubeCharacter n p S⟫cube[n,p] = 0 := by
            have h := cubeInner_cubeCharacter (n := n) (p := p) hp_pos hp_lt_one (∅ : Finset (Fin n)) S
            simp only [ite_eq_right hS.symm] at h
            exact h
          simpa [cubeFourierCoeff] using this
        simp [this, horth]
      have : cubeFourierCoeff n p f0 S = cubeFourierCoeff n p f S -
          cubeFourierCoeff n p (fun _ => cubeMeanBool n p f) S := by
        simp [f0, cubeFourierCoeff_sub]
      simpa [hat, hconst] using this
    -- The sum excluding empty set equals total sum minus the empty coefficient squared.
    have hsum_split :
        (∑ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2)) =
          (∑ S : Finset (Fin n), (hat S) ^ 2) - (hat ∅) ^ 2 := by
      have heq : ∀ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2) =
          (hat S) ^ 2 - (if S = ∅ then (hat S) ^ 2 else 0) := by
        intro S
        by_cases hS : S = ∅ <;> simp [hS]
      simp_rw [heq]
      rw [Finset.sum_sub_distrib]
      congr 1
      -- The sum of `if S = ∅ then (hat S)^2 else 0` over univ is just `(hat ∅)^2`
      have : (∑ S : Finset (Fin n), if S = ∅ then (hat S) ^ 2 else 0) = (hat ∅) ^ 2 := by
        rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
        · simp
        · intro S _ hSne
          simp [hSne]
        · intro h
          exact absurd (Finset.mem_univ ∅) h
      exact this
    have hhat_empty : hat ∅ = cubeMeanBool n p f := by
      simp [hat, cubeMeanBool]
    have hBessel_full : (∑ S : Finset (Fin n), (hat S) ^ 2) ≤ cubeL2Sq n p f :=
      sum_sq_hat_le_cubeL2Sq Finset.univ
    have : (∑ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2)) ≤ cubeVarBool n p f := by
      rw [hsum_split, hhat_empty]
      unfold cubeVarBool
      linarith
    exact this

  -- Step 3: the averaging inequality with `∑_S ω̂(S)²` in place of `Var f`.
  have hfac1 : 0 ≤ 2 * (d : ℝ) / (n - d) := by
    have : 0 ≤ 2 * (d : ℝ) := by nlinarith
    exact div_nonneg this (le_of_lt hnd_posR)
  have hfac2 : 0 ≤ 2 * (n : ℝ) / (n - d) := by
    have : 0 ≤ 2 * (n : ℝ) := by nlinarith [le_of_lt hn_pos]
    exact div_nonneg this (le_of_lt hnd_posR)
  have hsum_nonneg : 0 ≤ ∑ S : Finset (Fin n), (hat S) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro S _
    exact sq_nonneg (hat S)
  have hslice_nonneg : 0 ≤ cubeSliceInfluenceBool n p f i := by
    unfold cubeSliceInfluenceBool cubeSwapInfluenceBool
    have hsum_nonneg' : 0 ≤ ∑ j : Fin n, cubeL2Sq n p (fun x => f x - swapFn f i j x) := by
      refine Finset.sum_nonneg ?_
      intro j _
      unfold cubeL2Sq
      refine Finset.sum_nonneg ?_
      intro x _
      have hw : 0 ≤ cubeWeight n p x := cubeWeight_nonneg (n := n) (p := p)
        (hp0 := le_of_lt hp_pos) (hp1 := le_of_lt hp_lt_one) x
      exact mul_nonneg (sq_nonneg (f x - swapFn f i j x)) hw
    have hn_nonneg : 0 ≤ (1 : ℝ) / n := by
      apply div_nonneg
      · linarith
      · linarith
    exact mul_nonneg hn_nonneg hsum_nonneg'
  have hsum :
      (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤
        (2 * (d : ℝ) / (n - d)) * (∑ S : Finset (Fin n), (hat S) ^ 2) +
          (2 * (n : ℝ) / (n - d)) * cubeSliceInfluenceBool n p f i := by
    have hlhs_le_sum : (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤
        ∑ S : Finset (Fin n), (hat S) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro S _
      by_cases hiS : i ∈ S
      · simp [hiS]
      · simp [hiS]
        exact sq_nonneg (hat S)
    -- If `3d ≥ n` then `2d/(n-d) ≥ 1` and the bound is immediate; otherwise follow the paper.
    by_cases h3d : 3 * d ≥ n
    · -- Case `3d ≥ n`
      calc (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0)
          ≤ ∑ S : Finset (Fin n), (hat S) ^ 2 := hlhs_le_sum
        _ ≤ (2 * (d : ℝ) / (n - d)) * (∑ S : Finset (Fin n), (hat S) ^ 2) +
            (2 * (n : ℝ) / (n - d)) * cubeSliceInfluenceBool n p f i := by
          -- since `3d ≥ n`, the coefficient `1 - 2d/(n-d) = (n-3d)/(n-d)` is `≤ 0`
          have hcoeff_nonpos : (n - d : ℝ) - 2 * d ≤ 0 := by
            have : (n : ℝ) ≤ 3 * d := by exact_mod_cast h3d
            linarith
          have h1m2d : 1 - 2 * (d : ℝ) / (n - d) = (n - d - 2 * d) / (n - d) := by
            field_simp
          have hcoeff_le : (1 - 2 * (d : ℝ) / (n - d)) * (∑ S : Finset (Fin n), (hat S) ^ 2) ≤ 0 := by
            rw [h1m2d]
            apply mul_nonpos_of_nonpos_of_nonneg
            · exact div_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (le_of_lt hnd_posR)
            · exact hsum_nonneg
          have hrhs_nonneg : 0 ≤ (2 * (n : ℝ) / (n - d)) * cubeSliceInfluenceBool n p f i :=
            mul_nonneg hfac2 hslice_nonneg
          linarith
    · -- Case `3d < n`: the argument of the proof of Lemma 5.4 of FKMW.
          -- 1. (n-d) · LHS ≤ ∑_{S ∋ i} (n-|S|) ω̂(S)²   (since |S| ≤ d)
          -- 2. ∑_{S ∋ i} (n-|S|) ω̂(S)² = ∑_{S ∋ i} ∑_{j ∉ S} ω̂(S)²
          -- 3. ω̂(S)² ≤ 2 ω̂(S')² + 2 (ω̂(S) - ω̂(S'))², where S' = insert j (S.erase i)
          -- 4. ∑_{S ∋ i} ∑_{j ∉ S} ω̂(S')² = movedSum   (`hmove`)
          -- 5. ∑_{S ∋ i} ∑_{j ∉ S} (ω̂(S) - ω̂(S'))² = diffSum ≤ n · Inf^slice_i f   (Bessel)
          -- Together: (n-d) · LHS ≤ 2 movedSum + 2 diffSum ≤ 2d ∑_S ω̂(S)² + 2n Inf^slice_i f.
          push Not at h3d
          -- Step 1: `(n-d) · LHS ≤ wsum`
          let wsum := ∑ S : Finset (Fin n), if i ∈ S then ((n : ℝ) - S.card) * (hat S) ^ 2 else 0
          have hwsum_ge_lhs : (n - d : ℝ) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤ wsum := by
            show (n - d : ℝ) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤
                ∑ S : Finset (Fin n), if i ∈ S then ((n : ℝ) - S.card) * (hat S) ^ 2 else 0
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum ?_
            intro S _
            by_cases hiS : i ∈ S
            · simp only [hiS, ↓reduceIte]
              -- Either |S| ≤ d (and we use the bound), or |S| > d (and hat(S) = 0).
              by_cases hSd : S.card ≤ d
              · have hle : (n - d : ℝ) ≤ (n : ℝ) - S.card := by
                  have : (S.card : ℝ) ≤ d := by exact_mod_cast hSd
                  linarith
                exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
              · push Not at hSd
                have hzero : hat S = 0 := hdeg S hSd
                simp [hzero]
            · simp [hiS]
          -- Steps 2–4: `wsum ≤ 2 · movedSum + 2 · diffSum`.
          have hwsum_le : wsum ≤ 2 * movedSum + 2 * diffSum := by
            show (∑ S : Finset (Fin n), if i ∈ S then ((n : ℝ) - S.card) * (hat S) ^ 2 else 0) ≤
                2 * (∑ S : Finset (Fin n), if i ∈ S then 0 else (S.card : ℝ) * (hat S) ^ 2) +
                2 * (∑ S : Finset (Fin n), if hi : i ∈ S then
                    ∑ j : Fin n, if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2 else 0)
            -- `wsum = ∑_{S ∋ i} ∑_{j ∉ S} ω̂(S)²`
            have hwsum_eq : (∑ S : Finset (Fin n), if i ∈ S then ((n : ℝ) - S.card) * (hat S) ^ 2 else 0) =
                ∑ S : Finset (Fin n), if i ∈ S then
                  ∑ j : Fin n, if j ∈ S then 0 else (hat S) ^ 2
                else 0 := by
              refine Finset.sum_congr rfl ?_
              intro S _
              by_cases hiS : i ∈ S
              · simp only [hiS, ↓reduceIte]
                -- `(n - |S|) ω̂(S)² = ∑_{j ∉ S} ω̂(S)²`
                have hsum_inner : (∑ j : Fin n, if j ∈ S then 0 else (hat S) ^ 2) =
                    ((n : ℝ) - S.card) * (hat S) ^ 2 := by
                  have hcount : (∑ j : Fin n, if j ∈ S then (0 : ℝ) else 1) = (n : ℝ) - S.card := by
                    have : (∑ j : Fin n, if j ∈ S then (0 : ℝ) else 1) =
                        (∑ j : Fin n, 1) - (∑ j : Fin n, if j ∈ S then (1 : ℝ) else 0) := by
                      simp only [← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl ?_
                      intro j _
                      by_cases hjS : j ∈ S <;> simp [hjS]
                    rw [this]
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                    have hsum_ind : (∑ j : Fin n, if j ∈ S then (1 : ℝ) else 0) = S.card := by
                      have : (∑ j : Fin n, if j ∈ S then (1 : ℝ) else 0) =
                          ∑ j ∈ S, (1 : ℝ) := by
                        rw [← Finset.sum_filter]
                        refine Finset.sum_congr ?_ (fun _ _ => rfl)
                        ext j
                        simp
                      rw [this, Finset.sum_const]
                      simp [nsmul_eq_mul]
                    rw [hsum_ind]
                    simp
                  calc (∑ j : Fin n, if j ∈ S then 0 else (hat S) ^ 2)
                      = (∑ j : Fin n, (if j ∈ S then (0 : ℝ) else 1) * (hat S) ^ 2) := by
                        refine Finset.sum_congr rfl ?_
                        intro j _
                        by_cases hjS : j ∈ S <;> simp [hjS]
                    _ = (∑ j : Fin n, if j ∈ S then (0 : ℝ) else 1) * (hat S) ^ 2 := by
                        rw [← Finset.sum_mul]
                    _ = ((n : ℝ) - S.card) * (hat S) ^ 2 := by rw [hcount]
                rw [hsum_inner]
              · simp [hiS]
            -- The double sum is at most `2 * (first sum) + 2 * (second sum)`,
            -- by `a² ≤ 2b² + 2(a-b)²` term by term.
            have hTriBound : (∑ S : Finset (Fin n), if i ∈ S then
                  ∑ j : Fin n, if j ∈ S then 0 else (hat S) ^ 2
                else 0) ≤
                (∑ S : Finset (Fin n), if i ∈ S then
                  ∑ j : Fin n, if j ∈ S then 0 else
                    2 * (hat (insert j (S.erase i))) ^ 2 + 2 * (hat S - hat (insert j (S.erase i))) ^ 2
                else 0) := by
              refine Finset.sum_le_sum ?_
              intro S _
              by_cases hiS : i ∈ S
              · simp only [hiS, ↓reduceIte]
                refine Finset.sum_le_sum ?_
                intro j _
                by_cases hjS : j ∈ S
                · simp [hjS]
                · simp only [hjS, ↓reduceIte]
                  exact sq_le_two_mul_sq_add_two_mul_sq_sub (hat S) (hat (insert j (S.erase i)))
              · simp [hiS]
            -- The first part is `2 · movedSum` (by `hmove`), the second `2 · diffSum`.
            have hSplit : (∑ S : Finset (Fin n), if i ∈ S then
                  ∑ j : Fin n, if j ∈ S then 0 else
                    2 * (hat (insert j (S.erase i))) ^ 2 + 2 * (hat S - hat (insert j (S.erase i))) ^ 2
                else 0) = 2 * movedSum + 2 * diffSum := by
              have h1 : (∑ S : Finset (Fin n), if i ∈ S then
                    ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat (insert j (S.erase i))) ^ 2
                  else 0) = 2 * movedSum := by
                have hfactor : (∑ S : Finset (Fin n), if i ∈ S then
                      ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat (insert j (S.erase i))) ^ 2
                    else 0) = 2 * (∑ S : Finset (Fin n), if hi : i ∈ S then
                      ∑ j : Fin n, if j ∈ S then (0 : ℝ) else (hat (insert j (S.erase i))) ^ 2
                    else 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro S _
                  by_cases hiS : i ∈ S
                  · simp only [hiS, ↓reduceIte, dite_true, Finset.mul_sum]
                    refine Finset.sum_congr rfl ?_
                    intro j _
                    by_cases hjS : j ∈ S <;> simp [hjS]
                  · simp [hiS]
                rw [hfactor, hmove]
              have h2 : (∑ S : Finset (Fin n), if i ∈ S then
                    ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat S - hat (insert j (S.erase i))) ^ 2
                  else 0) = 2 * diffSum := by
                show _ = 2 * (∑ S : Finset (Fin n), if hi : i ∈ S then
                    ∑ j : Fin n, if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2 else 0)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro S _
                by_cases hiS : i ∈ S
                · simp only [hiS, ↓reduceIte, dite_true, Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  by_cases hjS : j ∈ S <;> simp [hjS]
                · simp [hiS]
              calc (∑ S : Finset (Fin n), if i ∈ S then
                    ∑ j : Fin n, if j ∈ S then 0 else
                      2 * (hat (insert j (S.erase i))) ^ 2 + 2 * (hat S - hat (insert j (S.erase i))) ^ 2
                  else 0)
                  = (∑ S : Finset (Fin n), if i ∈ S then
                      ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat (insert j (S.erase i))) ^ 2 else 0) +
                    (∑ S : Finset (Fin n), if i ∈ S then
                      ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat S - hat (insert j (S.erase i))) ^ 2 else 0) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl ?_
                    intro S _
                    by_cases hiS : i ∈ S
                    · simp only [hiS, ↓reduceIte, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl ?_
                      intro j _
                      by_cases hjS : j ∈ S <;> simp [hjS]
                    · simp [hiS]
                _ = 2 * movedSum + 2 * diffSum := by rw [h1, h2]
            rw [hwsum_eq]
            exact le_trans hTriBound (le_of_eq hSplit)
          have hmovedSum_le : movedSum ≤ (d : ℝ) * (∑ S : Finset (Fin n), (hat S) ^ 2) := hmoved
          -- Step 5: `diffSum ≤ ∑_j ‖f - swapFn f i j‖² = n · Inf^slice_i f` (Bessel).
          have hdiffSum_le : diffSum ≤ (n : ℝ) * cubeSliceInfluenceBool n p f i := by
            show (∑ S : Finset (Fin n), if hi : i ∈ S then
                ∑ j : Fin n, if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2
              else 0) ≤ (n : ℝ) * cubeSliceInfluenceBool n p f i
            unfold cubeSliceInfluenceBool cubeSwapInfluenceBool
            -- Bessel: `∑_S (ω̂(S) - ω̂(S'))² ≤ ‖f - swapFn f i j‖²`, where `S' = S.image (swap i j)`
            -- for `i ∈ S`, `j ∉ S`.
            have hBessel_each (j : Fin n) :
                (∑ S : Finset (Fin n), if i ∈ S then
                  if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2
                else 0) ≤ cubeL2Sq n p (fun x => f x - swapFn f i j x) := by
              -- The coefficient difference equals the Fourier coefficient of the difference.
              have hcoeff_diff (S : Finset (Fin n)) (hiS : i ∈ S) (hjS : j ∉ S) :
                  hat S - hat (insert j (S.erase i)) =
                    cubeFourierCoeff n p (fun x => f x - swapFn f i j x) S := by
                -- `ω̂(S') = (swapFn f i j)^(S)` by `cubeFourierCoeff_swap`
                have hswap : hat (insert j (S.erase i)) = cubeFourierCoeff n p (swapFn f i j) S := by
                  have himg : insert j (S.erase i) = S.image (Equiv.swap i j) := by
                    ext k
                    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
                    constructor
                    · intro hk
                      rcases hk with rfl | ⟨hki, hkS⟩
                      · use i, hiS
                        simp [Equiv.swap_apply_left]
                      · use k, hkS
                        simp [Equiv.swap_apply_of_ne_of_ne hki (ne_of_mem_of_not_mem hkS hjS)]
                    · intro ⟨l, hlS, hlk⟩
                      by_cases hli : l = i
                      · subst hli
                        simp at hlk
                        left; exact hlk.symm
                      · right
                        have : (Equiv.swap i j) l = l := Equiv.swap_apply_of_ne_of_ne hli
                            (ne_of_mem_of_not_mem hlS hjS)
                        rw [this] at hlk
                        exact ⟨hlk ▸ hli, hlk ▸ hlS⟩
                  rw [himg]
                  exact (cubeFourierCoeff_swap n p f i j S).symm
                rw [hswap]
                simp [hat, cubeFourierCoeff_sub]
              -- Bessel
              calc (∑ S : Finset (Fin n), if i ∈ S then
                      if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2 else 0)
                  ≤ ∑ S : Finset (Fin n), (cubeFourierCoeff n p (fun x => f x - swapFn f i j x) S) ^ 2 := by
                    refine Finset.sum_le_sum ?_
                    intro S _
                    by_cases hiS : i ∈ S
                    · by_cases hjS : j ∈ S
                      · simp [hiS, hjS]
                        exact sq_nonneg (cubeFourierCoeff n p (fun x => f x - swapFn f i j x) S)
                      · simp only [hiS, hjS, ↓reduceIte]
                        rw [hcoeff_diff S hiS hjS]
                    · simp [hiS]
                      exact sq_nonneg (cubeFourierCoeff n p (fun x => f x - swapFn f i j x) S)
                _ ≤ cubeL2Sq n p (fun x => f x - swapFn f i j x) := by
                    exact sum_cubeFourierCoeff_sq_le_cubeL2Sq
                      (n := n) (p := p) hp_pos hp_lt_one
                      (fun x => f x - swapFn f i j x) Finset.univ
            -- sum over `j` and unfold `cubeSliceInfluenceBool`
            calc (∑ S : Finset (Fin n), if hi : i ∈ S then
                    ∑ j : Fin n, if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2
                  else 0)
                = ∑ j : Fin n, ∑ S : Finset (Fin n), if i ∈ S then
                    if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2 else 0 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl ?_
                  intro S _
                  by_cases hiS : i ∈ S
                  · simp [hiS]
                  · simp [hiS]
              _ ≤ ∑ j : Fin n, cubeL2Sq n p (fun x => f x - swapFn f i j x) :=
                  Finset.sum_le_sum (fun j _ => hBessel_each j)
              _ = (n : ℝ) * ((1 / n) * ∑ j : Fin n, cubeL2Sq n p (fun x => f x - swapFn f i j x)) := by
                  field_simp
          have hcombine : (n - d : ℝ) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤
              2 * (d : ℝ) * (∑ S : Finset (Fin n), (hat S) ^ 2) +
                2 * (n : ℝ) * cubeSliceInfluenceBool n p f i := by
            calc (n - d : ℝ) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0)
                ≤ wsum := hwsum_ge_lhs
              _ ≤ 2 * movedSum + 2 * diffSum := hwsum_le
              _ ≤ 2 * ((d : ℝ) * (∑ S : Finset (Fin n), (hat S) ^ 2)) +
                  2 * ((n : ℝ) * cubeSliceInfluenceBool n p f i) := by
                    have h1 : 2 * movedSum ≤ 2 * ((d : ℝ) * (∑ S : Finset (Fin n), (hat S) ^ 2)) := by
                      linarith [hmovedSum_le]
                    have h2 : 2 * diffSum ≤ 2 * ((n : ℝ) * cubeSliceInfluenceBool n p f i) := by
                      linarith [hdiffSum_le]
                    linarith
              _ = 2 * (d : ℝ) * (∑ S : Finset (Fin n), (hat S) ^ 2) +
                  2 * (n : ℝ) * cubeSliceInfluenceBool n p f i := by ring
          have hdiv : (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤
              (2 * (d : ℝ) / (n - d)) * (∑ S : Finset (Fin n), (hat S) ^ 2) +
                (2 * (n : ℝ) / (n - d)) * cubeSliceInfluenceBool n p f i := by
            have h := hcombine
            have hnd_pos' : 0 < (n - d : ℝ) := hnd_posR
            calc (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0)
                = (1 / (n - d : ℝ)) * ((n - d : ℝ) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0)) := by
                  field_simp
              _ ≤ (1 / (n - d : ℝ)) * (2 * (d : ℝ) * (∑ S : Finset (Fin n), (hat S) ^ 2) +
                  2 * (n : ℝ) * cubeSliceInfluenceBool n p f i) := by
                    apply mul_le_mul_of_nonneg_left h
                    exact one_div_nonneg.mpr (le_of_lt hnd_pos')
              _ = (2 * (d : ℝ) / (n - d)) * (∑ S : Finset (Fin n), (hat S) ^ 2) +
                  (2 * (n : ℝ) / (n - d)) * cubeSliceInfluenceBool n p f i := by
                    field_simp
          exact hdiv

  -- The sum `movedSum = ∑_{i ∉ S} |S| ω̂(S)²` only involves `S ≠ ∅`, so it is at most `d · Var f`
  -- (not only `d · ∑_S ω̂(S)²`). This gives `cubeVarBool` on the right-hand side.
  have hmovedSum_le_var : movedSum ≤ d * cubeVarBool n p f := by
    -- `movedSum = ∑_{S ≠ ∅, i ∉ S} |S| ω̂(S)² ≤ d · ∑_{S ≠ ∅} ω̂(S)² = d · Var f`
    have h1 : movedSum = ∑ S : Finset (Fin n), if i ∈ S then 0 else if S = ∅ then 0 else (S.card : ℝ) * hat S ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro S _
      by_cases hiS : i ∈ S
      · simp [hiS]
      · by_cases hS : S = ∅
        · simp [hS]
        · simp [hiS, hS]
    have h2 : (∑ S : Finset (Fin n), if i ∈ S then 0 else if S = ∅ then 0 else (S.card : ℝ) * hat S ^ 2)
        ≤ ∑ S : Finset (Fin n), if S = ∅ then 0 else (d : ℝ) * hat S ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro S _
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte]
        by_cases hS : S = ∅
        · simp [hS]
        · simp only [hS, ↓reduceIte]
          have := sq_nonneg (hat S)
          have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
          exact mul_nonneg hd_nonneg this
      · by_cases hS : S = ∅
        · simp [hS]
        · simp only [hiS, hS, ↓reduceIte]
          -- if `|S| > d` then `ω̂(S) = 0` by the degree hypothesis
          by_cases hSd : S.card ≤ d
          · have hle : (S.card : ℝ) ≤ d := by exact_mod_cast hSd
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          · push Not at hSd
            have hzero : hat S = 0 := hdeg S hSd
            simp [hzero]
    have h3 : (∑ S : Finset (Fin n), if S = ∅ then 0 else (d : ℝ) * hat S ^ 2) =
        (d : ℝ) * (∑ S : Finset (Fin n), if S = ∅ then 0 else hat S ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro S _
      by_cases hS : S = ∅ <;> simp [hS]
    calc movedSum = ∑ S : Finset (Fin n), if i ∈ S then 0 else if S = ∅ then 0 else (S.card : ℝ) * hat S ^ 2 := h1
      _ ≤ ∑ S : Finset (Fin n), if S = ∅ then 0 else (d : ℝ) * hat S ^ 2 := h2
      _ = (d : ℝ) * (∑ S : Finset (Fin n), if S = ∅ then 0 else hat S ^ 2) := h3
      _ ≤ (d : ℝ) * cubeVarBool n p f := by
          have := sum_sq_hat_nonempty_le_cubeVar
          have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
          exact mul_le_mul_of_nonneg_left this hd_nonneg
  -- The argument of FKMW gives `(n-d) * LHS ≤ wsum ≤ 2 * movedSum + 2 * diffSum`, with
  -- `movedSum ≤ d * cubeVarBool` and `diffSum ≤ n * cubeSliceInfluence`.

  -- The `diffSum` bound (Bessel's inequality on swap functions).
  have hdiffSum_le' : diffSum ≤ (n : ℝ) * cubeSliceInfluenceBool n p f i := by
    unfold cubeSliceInfluenceBool cubeSwapInfluenceBool
    -- Each inner sum bounded by Bessel: ∑_S (hat(S) - hat(S'))² ≤ cubeL2Sq(f - swapFn)
    have hBessel_each (j : Fin n) :
        (∑ S : Finset (Fin n), if i ∈ S then
          if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2
        else 0) ≤ cubeL2Sq n p (fun x => f x - swapFn f i j x) := by
      -- Coefficient difference equals Fourier coefficient of the difference function.
      have hcoeff_diff (S : Finset (Fin n)) (hiS : i ∈ S) (hjS : j ∉ S) :
          hat S - hat (insert j (S.erase i)) =
            cubeFourierCoeff n p (fun x => f x - swapFn f i j x) S := by
        have hswap : hat (insert j (S.erase i)) = cubeFourierCoeff n p (swapFn f i j) S := by
          have himg : insert j (S.erase i) = S.image (Equiv.swap i j) := by
            ext k
            simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
            constructor
            · intro hk
              rcases hk with rfl | ⟨hki, hkS⟩
              · use i, hiS; simp [Equiv.swap_apply_left]
              · use k, hkS; simp [Equiv.swap_apply_of_ne_of_ne hki (ne_of_mem_of_not_mem hkS hjS)]
            · intro ⟨l, hlS, hlk⟩
              by_cases hli : l = i
              · subst hli; simp at hlk; left; exact hlk.symm
              · right
                have : (Equiv.swap i j) l = l := Equiv.swap_apply_of_ne_of_ne hli (ne_of_mem_of_not_mem hlS hjS)
                rw [this] at hlk; exact ⟨hlk ▸ hli, hlk ▸ hlS⟩
          rw [himg]; exact (cubeFourierCoeff_swap n p f i j S).symm
        rw [hswap]; simp [hat, cubeFourierCoeff_sub]
      calc (∑ S : Finset (Fin n), if i ∈ S then
              if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2 else 0)
          ≤ ∑ S : Finset (Fin n), (cubeFourierCoeff n p (fun x => f x - swapFn f i j x) S) ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro S _
            by_cases hiS : i ∈ S
            · by_cases hjS : j ∈ S
              · simp [hiS, hjS]
                exact sq_nonneg (cubeFourierCoeff n p (fun x => f x - swapFn f i j x) S)
              · simp only [hiS, hjS, ↓reduceIte]; rw [hcoeff_diff S hiS hjS]
            · simp [hiS]
              exact sq_nonneg (cubeFourierCoeff n p (fun x => f x - swapFn f i j x) S)
        _ ≤ cubeL2Sq n p (fun x => f x - swapFn f i j x) := by
            exact sum_cubeFourierCoeff_sq_le_cubeL2Sq
              (n := n) (p := p) hp_pos hp_lt_one
              (fun x => f x - swapFn f i j x) Finset.univ
    calc (∑ S : Finset (Fin n), if hi : i ∈ S then
            ∑ k : Fin n, if k ∈ S then 0 else (hat S - hat (insert k (S.erase i))) ^ 2
          else 0)
        = ∑ k : Fin n, ∑ S : Finset (Fin n), if i ∈ S then
            if k ∈ S then 0 else (hat S - hat (insert k (S.erase i))) ^ 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro S _
          by_cases hiS : i ∈ S <;> simp [hiS]
      _ ≤ ∑ k : Fin n, cubeL2Sq n p (fun x => f x - swapFn f i k x) :=
          Finset.sum_le_sum (fun k _ => hBessel_each k)
      _ = (n : ℝ) * ((1 / n) * ∑ k : Fin n, cubeL2Sq n p (fun x => f x - swapFn f i k x)) := by
          field_simp

  -- The weighted-sum bound `(n-d) · LHS ≤ 2 · movedSum + 2 · diffSum`.
  have hwsum_bound : (n - d : ℝ) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤
      2 * movedSum + 2 * diffSum := by
    -- Step 1: (n-d) * LHS ≤ wsum via degree bound
    let wsum := ∑ S : Finset (Fin n), if i ∈ S then ((n : ℝ) - S.card) * (hat S) ^ 2 else 0
    have hwsum_ge_lhs : (n - d : ℝ) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤ wsum := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro S _
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte]
        by_cases hSd : S.card ≤ d
        · have hle : (n - d : ℝ) ≤ (n : ℝ) - S.card := by
            have : (S.card : ℝ) ≤ d := by exact_mod_cast hSd
            linarith
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · push Not at hSd
          have hzero : hat S = 0 := hdeg S hSd
          simp [hzero]
      · simp [hiS]
    -- Step 2: wsum ≤ 2*movedSum + 2*diffSum via L2 triangle inequality
    have hwsum_le : wsum ≤ 2 * movedSum + 2 * diffSum := by
      -- wsum = ∑_{i∈S} ∑_{j∉S} hat² and use a² ≤ 2b² + 2(a-b)²
      have hwsum_eq : wsum = ∑ S : Finset (Fin n), if i ∈ S then
          ∑ j : Fin n, if j ∈ S then 0 else (hat S) ^ 2 else 0 := by
        refine Finset.sum_congr rfl ?_
        intro S _
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte]
          have hcount : (∑ j : Fin n, if j ∈ S then (0 : ℝ) else 1) = (n : ℝ) - S.card := by
            have : (∑ j : Fin n, if j ∈ S then (0 : ℝ) else 1) =
                (∑ j : Fin n, 1) - (∑ j : Fin n, if j ∈ S then (1 : ℝ) else 0) := by
              simp only [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_; intro j _; by_cases hjS : j ∈ S <;> simp [hjS]
            rw [this]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            have hsum_ind : (∑ j : Fin n, if j ∈ S then (1 : ℝ) else 0) = S.card := by
              have : (∑ j : Fin n, if j ∈ S then (1 : ℝ) else 0) = ∑ j ∈ S, (1 : ℝ) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp
              rw [this, Finset.sum_const]; simp [nsmul_eq_mul]
            rw [hsum_ind]; simp
          have hinner : (∑ j : Fin n, if j ∈ S then 0 else (hat S) ^ 2) =
              ((n : ℝ) - S.card) * (hat S) ^ 2 := by
            calc (∑ j : Fin n, if j ∈ S then 0 else (hat S) ^ 2)
                = (∑ j : Fin n, (if j ∈ S then (0 : ℝ) else 1) * (hat S) ^ 2) := by
                  refine Finset.sum_congr rfl ?_; intro j _; by_cases hjS : j ∈ S <;> simp [hjS]
              _ = (∑ j : Fin n, if j ∈ S then (0 : ℝ) else 1) * (hat S) ^ 2 := by rw [← Finset.sum_mul]
              _ = ((n : ℝ) - S.card) * (hat S) ^ 2 := by rw [hcount]
          exact hinner.symm
        · simp [hiS]
      -- `a² ≤ 2b² + 2(a-b)²` termwise
      have hTriBound : (∑ S : Finset (Fin n), if i ∈ S then
            ∑ j : Fin n, if j ∈ S then 0 else (hat S) ^ 2 else 0) ≤
          (∑ S : Finset (Fin n), if i ∈ S then
            ∑ j : Fin n, if j ∈ S then 0 else
              2 * (hat (insert j (S.erase i))) ^ 2 + 2 * (hat S - hat (insert j (S.erase i))) ^ 2
          else 0) := by
        refine Finset.sum_le_sum ?_
        intro S _
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte]
          refine Finset.sum_le_sum ?_
          intro j _
          by_cases hjS : j ∈ S
          · simp [hjS]
          · simp only [hjS, ↓reduceIte]
            exact sq_le_two_mul_sq_add_two_mul_sq_sub (hat S) (hat (insert j (S.erase i)))
        · simp [hiS]
      have hSplit : (∑ S : Finset (Fin n), if i ∈ S then
            ∑ j : Fin n, if j ∈ S then 0 else
              2 * (hat (insert j (S.erase i))) ^ 2 + 2 * (hat S - hat (insert j (S.erase i))) ^ 2
          else 0) = 2 * movedSum + 2 * diffSum := by
        have h1 : (∑ S : Finset (Fin n), if i ∈ S then
              ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat (insert j (S.erase i))) ^ 2 else 0) =
            2 * movedSum := by
          have hfactor : (∑ S : Finset (Fin n), if i ∈ S then
                ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat (insert j (S.erase i))) ^ 2
              else 0) = 2 * (∑ S : Finset (Fin n), if hi : i ∈ S then
                ∑ j : Fin n, if j ∈ S then (0 : ℝ) else (hat (insert j (S.erase i))) ^ 2
              else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro S _
            by_cases hiS : i ∈ S
            · simp only [hiS, ↓reduceIte, dite_true, Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              by_cases hjS : j ∈ S <;> simp [hjS]
            · simp [hiS]
          rw [hfactor, hmove]
        have h2 : (∑ S : Finset (Fin n), if i ∈ S then
              ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat S - hat (insert j (S.erase i))) ^ 2 else 0) =
            2 * diffSum := by
          show _ = 2 * (∑ S : Finset (Fin n), if hi : i ∈ S then
              ∑ j : Fin n, if j ∈ S then 0 else (hat S - hat (insert j (S.erase i))) ^ 2 else 0)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro S _
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte, dite_true, Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j _
            by_cases hjS : j ∈ S <;> simp [hjS]
          · simp [hiS]
        calc (∑ S : Finset (Fin n), if i ∈ S then
              ∑ j : Fin n, if j ∈ S then 0 else
                2 * (hat (insert j (S.erase i))) ^ 2 + 2 * (hat S - hat (insert j (S.erase i))) ^ 2
            else 0)
            = (∑ S : Finset (Fin n), if i ∈ S then
                ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat (insert j (S.erase i))) ^ 2 else 0) +
              (∑ S : Finset (Fin n), if i ∈ S then
                ∑ j : Fin n, if j ∈ S then 0 else 2 * (hat S - hat (insert j (S.erase i))) ^ 2 else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl ?_
              intro S _
              by_cases hiS : i ∈ S
              · simp only [hiS, ↓reduceIte, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro j _
                by_cases hjS : j ∈ S <;> simp [hjS]
              · simp [hiS]
          _ = 2 * movedSum + 2 * diffSum := by rw [h1, h2]
      rw [hwsum_eq]; exact le_trans hTriBound (le_of_eq hSplit)
    exact le_trans hwsum_ge_lhs hwsum_le

  -- Divide by `n - d`.
  have hsum_var : (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0) ≤
      (2 * (d : ℝ) / (n - d)) * cubeVarBool n p f +
        (2 * (n : ℝ) / (n - d)) * cubeSliceInfluenceBool n p f i := by
    have hmovedSum_le' : movedSum ≤ (d : ℝ) * cubeVarBool n p f := hmovedSum_le_var
    have h2move : 2 * movedSum ≤ 2 * ((d : ℝ) * cubeVarBool n p f) := by linarith [hmovedSum_le']
    have h2diff : 2 * diffSum ≤ 2 * ((n : ℝ) * cubeSliceInfluenceBool n p f i) := by linarith [hdiffSum_le']
    have hcombined : 2 * movedSum + 2 * diffSum ≤
        2 * ((d : ℝ) * cubeVarBool n p f) + 2 * ((n : ℝ) * cubeSliceInfluenceBool n p f i) := by
      linarith
    calc (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0)
        = (1 / (n - d : ℝ)) * ((n - d : ℝ) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0)) := by
          field_simp
      _ ≤ (1 / (n - d : ℝ)) * (2 * movedSum + 2 * diffSum) := by
          apply mul_le_mul_of_nonneg_left hwsum_bound
          exact one_div_nonneg.mpr (le_of_lt hnd_posR)
      _ ≤ (1 / (n - d : ℝ)) * (2 * ((d : ℝ) * cubeVarBool n p f) +
            2 * ((n : ℝ) * cubeSliceInfluenceBool n p f i)) := by
          apply mul_le_mul_of_nonneg_left hcombined
          exact one_div_nonneg.mpr (le_of_lt hnd_posR)
      _ = (2 * (d : ℝ) / (n - d)) * cubeVarBool n p f +
            (2 * (n : ℝ) / (n - d)) * cubeSliceInfluenceBool n p f i := by
          field_simp

  -- Scale by `1/(p(1-p))`.
  unfold cubeInfluenceBool cubeVarBool cubeSliceInfluenceBool cubeSwapInfluenceBool
  have hden_pos : 0 < (p * (1 - p) : ℝ) := mul_pos hp_pos hp1_pos
  have hscale : 0 ≤ (1 / (p * (1 - p))) := one_div_nonneg.mpr (le_of_lt hden_pos)
  have hscaled_var := mul_le_mul_of_nonneg_left hsum_var hscale
  calc (1 / (p * (1 - p))) * (∑ S : Finset (Fin n), if i ∈ S then (hat S) ^ 2 else 0)
      ≤ (1 / (p * (1 - p))) * ((2 * (d : ℝ) / (n - d)) * cubeVarBool n p f +
          (2 * (n : ℝ) / (n - d)) * cubeSliceInfluenceBool n p f i) := hscaled_var
    _ = (2 * (d : ℝ) / (p * (1 - p) * (n - d))) * (cubeL2Sq n p f - (cubeMeanBool n p f) ^ 2) +
        (2 * (n : ℝ) / (p * (1 - p) * (n - d))) * ((1 / n) * ∑ j : Fin n, cubeL2Sq n p (fun x => f x - swapFn f i j x)) := by
          unfold cubeVarBool cubeSliceInfluenceBool cubeSwapInfluenceBool
          field_simp [hp_ne, hp1_ne, (ne_of_gt hnd_posR)]

end


end MultilinearPoly

/-! ### Discrete Derivative and Influence Identity -/

/-- The discrete derivative on the Boolean cube in direction `i`:
`D_i F(x) = F(x|_{x_i = true}) - F(x|_{x_i = false})`. -/
noncomputable def discreteDerivativeBool {n : ℕ} (F : (Fin n → Bool) → ℝ) (i : Fin n) :
    (Fin n → Bool) → ℝ :=
  fun x => F (Function.update x i true) - F (Function.update x i false)

end Boolean
