import Boolean.Cube.Character
open Finset

namespace Boolean

open BigOperators Real

namespace MultilinearPoly

open scoped BigOperators

noncomputable section

/-!
# Biased-cube Fourier coefficients of monomials

`cubeFourierCoeff` is defined using the orthonormal basis of biased-cube characters
`cubeCharacter n p S`. This file gives an explicit formula for the cube Fourier coefficient of a
raw `{0,1}` monomial, and a consequence for multilinear polynomials whose degree is bounded by
`|S|`, as needed for Lemmas 5.1 and 5.2 of Filmus–Kindler–Mossel–Wimmer, *Invariance Principle
on the Slice*.
-/

/-- The `{0,1}` monomial `x ↦ ∏_{i ∈ T} x_i` on `{0,1}^n`, with `true` read as `1`. -/
noncomputable def monomialBool (n : ℕ) (T : Finset (Fin n)) : (Fin n → Bool) → ℝ :=
  fun x => ∏ i ∈ T, ((if x i then 1 else 0) : ℝ)

/-- One coordinate's contribution to `⟪x^T, χ_S⟫`: the monomial factor (if `inT`) times the
standardized-bit factor (if `inS`) times the bias weight of `b`. -/
noncomputable def monomialCubeCharacterWeighted (p : ℝ) (inT inS : Bool) (b : Bool) : ℝ :=
  let x : ℝ := if b then 1 else 0
  let monoVal : ℝ := if inT then x else 1
  let charVal : ℝ := (x - p) / Real.sqrt (p * (1 - p))
  let weight : ℝ := if b then p else (1 - p)
  monoVal * (if inS then charVal else 1) * weight

/-- The coordinate sum `∑_b monomialCubeCharacterWeighted p inT inS b` in closed form. -/
lemma monomialCubeCharacterWeighted_sum (p : ℝ) (inT inS : Bool) :
    (∑ b : Bool, monomialCubeCharacterWeighted p inT inS b) =
      if inS then
        (if inT then (p * (1 - p)) / Real.sqrt (p * (1 - p)) else 0)
      else
        (if inT then p else 1) := by
  -- 4 cases on membership flags; only the `inS = inT = true` case needs arithmetic.
  cases inS <;> cases inT <;>
    simp [monomialCubeCharacterWeighted, div_eq_mul_inv] <;> ring_nf

lemma monomialCubeCharacterWeighted_sum_of_pos_lt_one (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (inT inS : Bool) :
    (∑ b : Bool, monomialCubeCharacterWeighted p inT inS b) =
      if inS then
        (if inT then Real.sqrt (p * (1 - p)) else 0)
      else
        (if inT then p else 1) := by
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hsqrt_ne : Real.sqrt (p * (1 - p)) ≠ 0 := Real.sqrt_ne_zero'.mpr hp1p_pos
  cases inS <;> cases inT <;> simp [monomialCubeCharacterWeighted]
  · -- inS = true, inT = false: the two terms cancel.
    ring_nf
  · -- inS = true, inT = true: simplify `p*(1-p)/sqrt` to `sqrt`.
    set a : ℝ := p * (1 - p)
    have ha_pos : 0 < a := by simpa [a] using hp1p_pos
    have hsqrt_ne' : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha_pos
    have hdiv : a / Real.sqrt a = Real.sqrt a := by
      field_simp [hsqrt_ne']
      -- `sqrt(a)^2 = a` since `a ≥ 0`
      simpa [pow_two, a, mul_assoc] using (Real.mul_self_sqrt (le_of_lt ha_pos)).symm
    have : (1 - p) / Real.sqrt a * p = a / Real.sqrt a := by
      simp [a, div_eq_mul_inv, mul_assoc, mul_comm]
    simpa [a] using (this.trans hdiv)

lemma monomialBool_eq_prod_all (n : ℕ) (T : Finset (Fin n)) (x : Fin n → Bool) :
    monomialBool n T x = ∏ i : Fin n, (if i ∈ T then ((if x i then 1 else 0) : ℝ) else 1) := by
  classical
  -- Rewrite the product over `T` as a full product with `if`.
  unfold monomialBool
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma monomial_integrand_eq_prod (n : ℕ) (p : ℝ) (S T : Finset (Fin n)) (x : Fin n → Bool) :
    monomialBool n T x * cubeCharacter n p S x * ∏ i : Fin n, (if x i then p else (1 - p)) =
      ∏ i : Fin n, monomialCubeCharacterWeighted p (i ∈ T) (i ∈ S) (x i) := by
  classical
  -- Expand both sides into coordinatewise factors.
  have hmono := monomialBool_eq_prod_all (n := n) T x
  simp only [hmono, cubeCharacter, monomialCubeCharacterWeighted]
  -- Convert the character product to a full product with `if`.
  have hS :
      (∏ i ∈ S, (((if x i then 1 else 0) : ℝ) - p) / Real.sqrt (p * (1 - p))) =
        ∏ i : Fin n, if i ∈ S then (((if x i then 1 else 0) : ℝ) - p) / Real.sqrt (p * (1 - p)) else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hS]
  -- All three factors are now full products over `Fin n`.
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  ext i
  simp only [decide_eq_true_eq]

/-- The `p`-biased Fourier coefficient of a `{0,1}` monomial: `⟪x^T, χ_S⟫ = √(p(1-p))^|S| ·
p^(|T| - |S|)` if `S ⊆ T`, and `0` otherwise. -/
lemma cubeFourierCoeff_monomialBool (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S T : Finset (Fin n)) :
    cubeFourierCoeff n p (monomialBool n T) S =
      if S ⊆ T then (Real.sqrt (p * (1 - p))) ^ S.card * p ^ (T.card - S.card) else 0 := by
  classical
  unfold cubeFourierCoeff cubeInner cubeWeight
  -- Factor the integrand.
  have hfac :
      ∀ x : Fin n → Bool,
        monomialBool n T x * cubeCharacter n p S x *
            ∏ i : Fin n, (if x i then p else (1 - p)) =
          ∏ i : Fin n, monomialCubeCharacterWeighted p (i ∈ T) (i ∈ S) (x i) :=
    monomial_integrand_eq_prod (n := n) (p := p) (S := S) (T := T)
  simp_rw [hfac]
  -- Fubini: sum over `{0,1}^n` of a product factors into a product of per-coordinate sums.
  rw [← Fintype.piFinset_univ]
  rw [Finset.sum_prod_piFinset]
  -- Evaluate each coordinate sum using the 4-case lemma.
  have hcoord :
      (∏ i : Fin n, ∑ b : Bool, monomialCubeCharacterWeighted p (i ∈ T) (i ∈ S) b) =
        ∏ i : Fin n,
          (if i ∈ S then (if i ∈ T then Real.sqrt (p * (1 - p)) else 0) else if i ∈ T then p else 1) := by
    refine Finset.prod_congr rfl ?_
    intro i _
    simpa using
      (monomialCubeCharacterWeighted_sum_of_pos_lt_one (p := p) hp_pos hp_lt_one (inT := (i ∈ T)) (inS := (i ∈ S)))
  rw [hcoord]
  by_cases hST : S ⊆ T
  · -- If `S ⊆ T`, there are no zero factors.
    have hsplit :
        (∏ i : Fin n,
            (if i ∈ S then (if i ∈ T then Real.sqrt (p * (1 - p)) else 0) else if i ∈ T then p else 1)) =
          (Real.sqrt (p * (1 - p))) ^ S.card * p ^ (T.card - S.card) := by
      -- For `i ∈ S`, factor is `sqrt`; for `i ∈ T \ S`, factor is `p`; otherwise `1`.
      have h1 :
          (∏ i : Fin n,
              (if i ∈ S then (if i ∈ T then Real.sqrt (p * (1 - p)) else 0) else if i ∈ T then p else 1)) =
            (∏ i : Fin n, if i ∈ S then Real.sqrt (p * (1 - p)) else if i ∈ T then p else 1) := by
        refine Finset.prod_congr rfl ?_
        intro i _
        by_cases hiS : i ∈ S
        · have hiT : i ∈ T := hST hiS
          simp [hiS, hiT]
        · simp [hiS]
      rw [h1]
      -- Split the product into S and its complement, then simplify.
      have hSprod :
          (∏ i : Fin n, if i ∈ S then Real.sqrt (p * (1 - p)) else 1) =
            (Real.sqrt (p * (1 - p))) ^ S.card := by
        simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      -- Remaining factors are exactly over `T \ S`.
      have hTprod :
          (∏ i : Fin n, if i ∈ S then 1 else if i ∈ T then p else 1) =
            p ^ (T.card - S.card) := by
        -- For `i ∈ T \ S` we get `p`, else `1`.
        have h0 :
            (∏ i : Fin n, if i ∈ S then 1 else if i ∈ T then p else 1) =
              ∏ i : Fin n, if i ∈ T \ S then p else 1 := by
          classical
          refine Finset.prod_congr rfl ?_
          intro i _
          by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
            simp [Finset.mem_sdiff, hiS, hiT]
        rw [h0]
        have h1 :
            (∏ i : Fin n, if i ∈ T \ S then p else 1) = ∏ i ∈ T \ S, p := by
          classical
          rw [← Finset.prod_filter]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h1]
        have hcard : (T \ S).card = T.card - S.card := by
          have hinter : S ∩ T = S := Finset.inter_eq_left.mpr hST
          rw [Finset.card_sdiff, hinter]
        simp [hcard]
      -- Split the product into the factor over `S` and the factor over `T \ S`.
      have :
          (∏ i : Fin n, if i ∈ S then Real.sqrt (p * (1 - p)) else if i ∈ T then p else 1) =
            (∏ i : Fin n, if i ∈ S then Real.sqrt (p * (1 - p)) else 1) *
              (∏ i : Fin n, if i ∈ S then 1 else if i ∈ T then p else 1) := by
        classical
        -- pointwise: `if i∈S then sqrt else if i∈T then p else 1` =
        --            (if i∈S then sqrt else 1) * (if i∈S then 1 else if i∈T then p else 1)
        have hpt :
            (fun i : Fin n => if i ∈ S then Real.sqrt (p * (1 - p)) else if i ∈ T then p else 1) =
              fun i =>
                (if i ∈ S then Real.sqrt (p * (1 - p)) else 1) *
                  (if i ∈ S then 1 else if i ∈ T then p else 1) := by
          funext i
          by_cases hiS : i ∈ S <;> simp [hiS]
        simpa [hpt] using
          (Finset.prod_mul_distrib (s := (Finset.univ : Finset (Fin n)))
            (f := fun i => if i ∈ S then Real.sqrt (p * (1 - p)) else 1)
            (g := fun i => if i ∈ S then 1 else if i ∈ T then p else 1))
      rw [this, hSprod, hTprod]
    simp [hST, hsplit]
  · -- If `S ⊄ T`, pick `i ∈ S \ T`, making the product `0`.
    have hex : ∃ i : Fin n, i ∈ S ∧ i ∉ T := by
      simpa using (Finset.not_subset.mp hST)
    rcases hex with ⟨i, hiS, hiT⟩
    have hzero :
        (∏ i : Fin n,
            (if i ∈ S then (if i ∈ T then Real.sqrt (p * (1 - p)) else 0) else if i ∈ T then p else 1)) = 0 := by
      -- The `i` factor is `0`.
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hiS, hiT]
    simp [hST, hzero]

/-- For a multilinear polynomial `q` of degree at most `|S|`, the `p`-biased Fourier coefficient
of `q` on `{0,1}^n` at `S` is `√(p(1-p))^|S|` times the coefficient of `x^S` in `q`. -/
lemma cubeFourierCoeff_eval_eq_sqrt_pow_mul_coeff_of_hasDegreeAtMost (n : ℕ) (p : ℝ)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (q : MultilinearPoly n) (S : Finset (Fin n))
    (hq : q.hasDegreeAtMost S.card) :
    cubeFourierCoeff n p (fun x : Fin n → Bool => q.eval (fun i => if x i then 1 else 0)) S =
      (Real.sqrt (p * (1 - p))) ^ S.card * q.coeff S := by
  classical
  -- Expand `q.eval` as a sum of `{0,1}` monomials.
  have heval :
      (fun x : Fin n → Bool => q.eval (fun i => if x i then 1 else 0)) =
        fun x =>
          ∑ T : Finset (Fin n), q.coeff T * (monomialBool n T) x := by
    funext x
    simp only [MultilinearPoly.eval, monomialBool]
  rw [heval]
  -- Pull out the finite sum using `cubeFourierCoeff_sum_left`.
  have hsum :
      cubeFourierCoeff n p (fun x => ∑ T : Finset (Fin n), q.coeff T * monomialBool n T x) S =
        ∑ T : Finset (Fin n), cubeFourierCoeff n p (fun x => q.coeff T * monomialBool n T x) S := by
    have := cubeFourierCoeff_sum_left (n := n) (p := p)
      (s := (Finset.univ : Finset (Finset (Fin n))))
      (F := fun T : Finset (Fin n) => fun x : Fin n → Bool => q.coeff T * monomialBool n T x)
      (S := S)
    simpa using this
  rw [hsum]
  -- Move scalars out termwise.
  simp [cubeFourierCoeff_smul]
  -- Compute each monomial coefficient, and show only `T = S` can contribute.
  have hmono (T : Finset (Fin n)) :
      cubeFourierCoeff n p (monomialBool n T) S =
        if S ⊆ T then (Real.sqrt (p * (1 - p))) ^ S.card * p ^ (T.card - S.card) else 0 := by
    simpa using cubeFourierCoeff_monomialBool (n := n) (p := p) hp_pos hp_lt_one (S := S) (T := T)
  simp_rw [hmono]
  -- Use the degree bound to kill all `T ≠ S` with `S ⊆ T` (then `S.card < T.card`), so only `T = S`
  -- contributes to the sum.
  let f : Finset (Fin n) → ℝ := fun T =>
    q.coeff T *
      (if S ⊆ T then (Real.sqrt (p * (1 - p))) ^ S.card * p ^ (T.card - S.card) else 0)
  have hsingle : (∑ T : Finset (Fin n), f T) = f S := by
    classical
    refine Fintype.sum_eq_single S ?_
    intro T hTS
    by_cases hST : S ⊆ T
    · have hcard_lt : S.card < T.card := by
        have hle : S.card ≤ T.card := Finset.card_le_card hST
        have hne : S.card ≠ T.card := by
          intro hEq
          have : S = T := Finset.eq_of_subset_of_card_le hST (le_of_eq hEq.symm)
          exact hTS this.symm
        exact lt_of_le_of_ne hle hne
      have hq0 : q.coeff T = 0 := hq T hcard_lt
      simp [f, hST, hq0]
    · simp [f, hST]
  -- The `T = S` term (`S ⊆ S` and `p^(|S| - |S|) = 1`).
  have : (∑ T : Finset (Fin n), f T) = (Real.sqrt (p * (1 - p))) ^ S.card * q.coeff S := by
    have : f S = (Real.sqrt (p * (1 - p))) ^ S.card * q.coeff S := by
      simp [f, pow_zero, mul_assoc, mul_comm]
    simp [hsingle, this]
  simpa [f] using this

end

end MultilinearPoly

end Boolean
