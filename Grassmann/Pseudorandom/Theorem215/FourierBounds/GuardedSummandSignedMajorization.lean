import Grassmann.Pseudorandom.Theorem215.FourierBounds.CommonAmbientPairSquareExpansion

/-!
# Signed majorization and fiber Cauchy–Schwarz for finite sums

Finite inequalities and identities for the Fourier bounds (Lemmas 7.2 and 7.3) in the proof of
Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006):

* a coefficient times a product of `0/1` indicators, one of them existential, is at most its
  absolute value times the corresponding sum of witness indicators;
* Cauchy–Schwarz for pair sums filtered by equality of two frequency maps, after grouping into
  fibers;
* exact regrouping of such a filtered pair sum as a sum over common frequencies of products of
  fiber sums, with and without a support condition, and a one-sided bound when the left fibers
  are nonnegative and the right fibers are uniformly bounded.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

/--
For `0/1` indicators of `S`, `L` and `∃ a b, P a b`, the product
`x · [S] · [∃ a b, P a b] · [L]` is at most `|x| · [S] · (∑_{a,b} [P a b]) · [L]`.
-/
theorem mul_static_live_exists_indicator_le_abs_mul_witness_sum
    {α β : Type*} [Fintype α] [Fintype β]
    (x : ℝ) (S L : Prop) (P : α → β → Prop)
    [Decidable S] [Decidable L]
    [Decidable (∃ a : α, ∃ b : β, P a b)]
    [∀ a b, Decidable (P a b)] :
    x * ((if S then (1 : ℝ) else 0) *
        ((if ∃ a : α, ∃ b : β, P a b then (1 : ℝ) else 0) *
          (if L then (1 : ℝ) else 0))) ≤
      |x| * ((if S then (1 : ℝ) else 0) *
        ((∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0) *
          (if L then (1 : ℝ) else 0))) := by
  classical
  by_cases hS : S
  · by_cases hL : L
    · simp [hS, hL]
      have hcount := indicator_exists_pair_le_sum_indicator P
      by_cases hE : ∃ a : α, ∃ b : β, P a b
      · have hsum_ge_one :
            (1 : ℝ) ≤ ∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0 := by
          simpa [hE] using hcount
        rw [ite_eq_left hE]
        exact le_trans (le_abs_self x)
          (by
            have hmul :=
              mul_le_mul_of_nonneg_left hsum_ge_one (abs_nonneg x)
            simpa using hmul)
      · rw [ite_eq_right hE]
        apply mul_nonneg (abs_nonneg x)
        apply Finset.sum_nonneg
        intro a _
        exact Nat.cast_nonneg _
    · simp [hL]
  · simp [hS]

/--
The version of `mul_static_live_exists_indicator_le_abs_mul_witness_sum` for a predicate with at
most one witness, in which case the witness sum equals the existential indicator. The conclusion
is the same as that of `mul_static_live_exists_indicator_le_abs_mul_witness_sum`.
-/
theorem mul_static_live_exists_indicator_le_abs_mul_witness_sum_of_unique
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (x : ℝ) (S L : Prop) (P : α → β → Prop)
    [Decidable S] [Decidable L]
    [Decidable (∃ a : α, ∃ b : β, P a b)]
    [∀ a b, Decidable (P a b)]
    (huniq : ∀ a b a' b', P a b → P a' b' → a = a' ∧ b = b') :
    x * ((if S then (1 : ℝ) else 0) *
        ((if ∃ a : α, ∃ b : β, P a b then (1 : ℝ) else 0) *
          (if L then (1 : ℝ) else 0))) ≤
      |x| * ((if S then (1 : ℝ) else 0) *
        ((∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0) *
          (if L then (1 : ℝ) else 0))) := by
  classical
  calc
    x * ((if S then (1 : ℝ) else 0) *
        ((if ∃ a : α, ∃ b : β, P a b then (1 : ℝ) else 0) *
          (if L then (1 : ℝ) else 0)))
        ≤ |x| * ((if S then (1 : ℝ) else 0) *
            ((if ∃ a : α, ∃ b : β, P a b then (1 : ℝ) else 0) *
              (if L then (1 : ℝ) else 0))) := by
          by_cases hS : S
          · by_cases hL : L
            · by_cases hE : ∃ a : α, ∃ b : β, P a b
              · simp [hS, hL, hE, le_abs_self]
              · simp [hS, hL, hE]
            · simp [hL]
          · simp [hS]
    _ = |x| * ((if S then (1 : ℝ) else 0) *
        ((∑ a : α, ∑ b : β, if P a b then (1 : ℝ) else 0) *
          (if L then (1 : ℝ) else 0))) := by
          rw [sum_pair_indicator_eq_exists_indicator_of_unique P huniq]

/--
Shifted-fiber Cauchy–Schwarz: for coefficients grouped by a frequency map `freq` and a
permutation `e` of the frequencies, the pair sum over `s, t` with `freq t = e (freq s)` is bounded
in absolute value by the sum of the squared fiber sums.
-/
theorem abs_sum_pair_coeff_if_freq_eq_equiv_le_sum_sq_fiberSums
    {σ α : Type*} [Fintype σ] [Fintype α] [DecidableEq α]
    (coeff : σ → ℝ) (freq : σ → α) (e : α ≃ α) :
    |∑ s : σ, ∑ t : σ,
        coeff s * coeff t * (if freq t = e (freq s) then 1 else 0)| ≤
      ∑ a : α, (∑ s : σ, coeff s * (if freq s = a then 1 else 0)) ^ 2 := by
  classical
  let fiber : α → ℝ := fun a =>
    ∑ s : σ, coeff s * (if freq s = a then 1 else 0)
  have hindicator : ∀ x y : α,
      (∑ a : α,
        ((if x = a then 1 else 0) * (if y = e a then 1 else 0) : ℝ)) =
        if y = e x then 1 else 0 := by
    intro x y
    by_cases hy : y = e x
    · rw [ite_eq_left hy]
      rw [Finset.sum_eq_single x]
      · simp [hy]
      · intro a _ hax
        rw [ite_eq_right (Ne.symm hax)]
        ring
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    · rw [ite_eq_right hy]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hxa : x = a
      · subst a
        rw [ite_eq_left rfl, ite_eq_right hy]
        ring
      · rw [ite_eq_right hxa]
        ring
  have hregroup :
      (∑ a : α, fiber a * fiber (e a)) =
        ∑ s : σ, ∑ t : σ,
          coeff s * coeff t * (if freq t = e (freq s) then 1 else 0) := by
    calc
      (∑ a : α, fiber a * fiber (e a))
          = ∑ a : α, ∑ p : σ × σ,
              coeff p.1 * coeff p.2 *
                ((if freq p.1 = a then 1 else 0) *
                  (if freq p.2 = e a then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [show fiber a * fiber (e a) =
                (∑ s : σ, coeff s * (if freq s = a then 1 else 0)) *
                  ∑ t : σ, coeff t * (if freq t = e a then 1 else 0) by rfl]
            rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro t _
            ring
      _ = ∑ p : σ × σ, ∑ a : α,
              coeff p.1 * coeff p.2 *
                ((if freq p.1 = a then 1 else 0) *
                  (if freq p.2 = e a then 1 else 0)) := by
            rw [Finset.sum_comm]
      _ = ∑ p : σ × σ,
            coeff p.1 * coeff p.2 *
              (if freq p.2 = e (freq p.1) then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [← Finset.mul_sum]
            rw [hindicator (freq p.1) (freq p.2)]
      _ = ∑ s : σ, ∑ t : σ,
            coeff s * coeff t * (if freq t = e (freq s) then 1 else 0) := by
            rw [Fintype.sum_prod_type]
  have hcs :
      |∑ a : α, fiber a * fiber (e a)| ≤
        √(∑ a : α, fiber a ^ 2) * √(∑ a : α, fiber (e a) ^ 2) :=
    two_factor_sum_mul_abs_le_sqrt_sums fiber (fun a => fiber (e a))
  have hshift :
      (∑ a : α, fiber (e a) ^ 2) = ∑ a : α, fiber a ^ 2 := by
    exact Equiv.sum_comp e (fun a : α => fiber a ^ 2)
  have hmass_nonneg : 0 ≤ ∑ a : α, fiber a ^ 2 := by positivity
  calc
    |∑ s : σ, ∑ t : σ,
        coeff s * coeff t * (if freq t = e (freq s) then 1 else 0)|
        = |∑ a : α, fiber a * fiber (e a)| := by rw [hregroup]
    _ ≤ √(∑ a : α, fiber a ^ 2) * √(∑ a : α, fiber (e a) ^ 2) := hcs
    _ = ∑ a : α, fiber a ^ 2 := by
          rw [hshift, ← pow_two, Real.sq_sqrt hmass_nonneg]

/--
Two-family fiber Cauchy–Schwarz: the pair sum over `s, t` with `freqLeft s = freqRight t` is at
most the product of the square roots of the sums of squared fiber sums of the two families.
-/
theorem sum_pair_coeff_if_freq_eq_le_sqrt_fiberSums
    {σ τ α : Type*} [Fintype σ] [Fintype τ] [Fintype α] [DecidableEq α]
    (coeffLeft : σ → ℝ) (coeffRight : τ → ℝ)
    (freqLeft : σ → α) (freqRight : τ → α) :
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0)) ≤
      √(∑ a : α,
          (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) ^ 2) *
        √(∑ a : α,
          (∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)) ^ 2) := by
  classical
  let leftFiber : α → ℝ := fun a =>
    ∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)
  let rightFiber : α → ℝ := fun a =>
    ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)
  have hindicator : ∀ x y : α,
      (∑ a : α,
        ((if x = a then 1 else 0) * (if y = a then 1 else 0) : ℝ)) =
        if x = y then 1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        have hxa : x ≠ a := fun h => hax h.symm
        simp [hxa]
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    · rw [ite_eq_right hxy]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hxa : x = a
      · subst a
        have hyx : y ≠ x := fun h => hxy h.symm
        simp [hyx]
      · rw [ite_eq_right hxa]
        ring
  have hregroup :
      (∑ a : α, leftFiber a * rightFiber a) =
        ∑ s : σ, ∑ t : τ,
          coeffLeft s * coeffRight t *
            (if freqLeft s = freqRight t then 1 else 0) := by
    calc
      (∑ a : α, leftFiber a * rightFiber a)
          = ∑ a : α, ∑ p : σ × τ,
              coeffLeft p.1 * coeffRight p.2 *
                ((if freqLeft p.1 = a then 1 else 0) *
                  (if freqRight p.2 = a then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [show leftFiber a * rightFiber a =
                (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
                  ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0) by rfl]
            rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro t _
            ring
      _ = ∑ p : σ × τ, ∑ a : α,
              coeffLeft p.1 * coeffRight p.2 *
                ((if freqLeft p.1 = a then 1 else 0) *
                  (if freqRight p.2 = a then 1 else 0)) := by
            rw [Finset.sum_comm]
      _ = ∑ p : σ × τ,
            coeffLeft p.1 * coeffRight p.2 *
              (if freqLeft p.1 = freqRight p.2 then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [← Finset.mul_sum]
            rw [hindicator (freqLeft p.1) (freqRight p.2)]
      _ = ∑ s : σ, ∑ t : τ,
            coeffLeft s * coeffRight t *
              (if freqLeft s = freqRight t then 1 else 0) := by
            rw [Fintype.sum_prod_type]
  have hcs :
      |∑ a : α, leftFiber a * rightFiber a| ≤
        √(∑ a : α, leftFiber a ^ 2) *
          √(∑ a : α, rightFiber a ^ 2) :=
    two_factor_sum_mul_abs_le_sqrt_sums leftFiber rightFiber
  calc
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0))
        = ∑ a : α, leftFiber a * rightFiber a := hregroup.symm
    _ ≤ |∑ a : α, leftFiber a * rightFiber a| := le_abs_self _
    _ ≤ √(∑ a : α, leftFiber a ^ 2) *
        √(∑ a : α, rightFiber a ^ 2) := hcs

/--
Cauchy–Schwarz over a filtered pair relation: `∑_{(x,y) ∈ P} |f x · g y|` is at most
`√(∑_{p ∈ P} f(p₁)²) · √(∑_{p ∈ P} g(p₂)²)`, both sums running over the subtype of pairs
satisfying `P`.
-/
theorem sum_pair_abs_mul_indicator_le_sqrt_filteredPairSums
    {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) (P : X × Y → Prop) [DecidablePred P] :
    (∑ x : X, ∑ y : Y, |f x * g y| * (if P (x, y) then (1 : ℝ) else 0)) ≤
      √(∑ p : {p : X × Y // P p}, (f p.1.1) ^ 2) *
        √(∑ p : {p : X × Y // P p}, (g p.1.2) ^ 2) := by
  classical
  let Pair := {p : X × Y // P p}
  have hpack :
      (∑ x : X, ∑ y : Y, |f x * g y| * (if P (x, y) then (1 : ℝ) else 0)) =
        ∑ p : Pair, |f p.1.1 * g p.1.2| := by
    calc
      (∑ x : X, ∑ y : Y, |f x * g y| * (if P (x, y) then (1 : ℝ) else 0))
          = ∑ p : X × Y, |f p.1 * g p.2| * (if P p then (1 : ℝ) else 0) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ p : Pair, |f p.1.1 * g p.1.2| := by
            simp only [mul_ite, mul_one, mul_zero]
            rw [← Finset.sum_filter]
            rw [← Finset.sum_subtype_eq_sum_filter]
            have hfinset :
                Finset.subtype P (Finset.univ : Finset (X × Y)) =
                  (Finset.univ : Finset Pair) := by
              ext p
              simp [Pair]
            rw [hfinset]
  calc
    (∑ x : X, ∑ y : Y, |f x * g y| * (if P (x, y) then (1 : ℝ) else 0))
        = ∑ p : Pair, |f p.1.1 * g p.1.2| := hpack
    _ ≤ √(∑ p : Pair, (f p.1.1) ^ 2) *
          √(∑ p : Pair, (g p.1.2) ^ 2) := by
        exact two_factor_sum_abs_mul_le_sqrt_sums
          (fun p : Pair => f p.1.1) (fun p : Pair => g p.1.2)

/--
Regrouping of a filtered pair sum: the sum over `s, t` with `freqLeft s = freqRight t` of
`coeffLeft s · coeffRight t` equals the sum over common frequencies `a` of the product of the two
fiber sums at `a`.
-/
theorem sum_pair_coeff_if_freq_eq_eq_sum_fiber_mul
    {σ τ α : Type*} [Fintype σ] [Fintype τ] [Fintype α] [DecidableEq α]
    (coeffLeft : σ → ℝ) (coeffRight : τ → ℝ)
    (freqLeft : σ → α) (freqRight : τ → α) :
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0)) =
      ∑ a : α,
        (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
          ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0) := by
  classical
  let leftFiber : α → ℝ := fun a =>
    ∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)
  let rightFiber : α → ℝ := fun a =>
    ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)
  have hindicator : ∀ x y : α,
      (∑ a : α,
        ((if x = a then 1 else 0) * (if y = a then 1 else 0) : ℝ)) =
        if x = y then 1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        have hxa : x ≠ a := fun h => hax h.symm
        simp [hxa]
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    · rw [ite_eq_right hxy]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hxa : x = a
      · subst a
        have hyx : y ≠ x := fun h => hxy h.symm
        simp [hyx]
      · rw [ite_eq_right hxa]
        ring
  calc
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0))
        = ∑ p : σ × τ,
            coeffLeft p.1 * coeffRight p.2 *
              (if freqLeft p.1 = freqRight p.2 then 1 else 0) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ p : σ × τ, ∑ a : α,
            coeffLeft p.1 * coeffRight p.2 *
              ((if freqLeft p.1 = a then 1 else 0) *
                (if freqRight p.2 = a then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.mul_sum]
          rw [hindicator (freqLeft p.1) (freqRight p.2)]
    _ = ∑ a : α, ∑ p : σ × τ,
            coeffLeft p.1 * coeffRight p.2 *
              ((if freqLeft p.1 = a then 1 else 0) *
                (if freqRight p.2 = a then 1 else 0)) := by
          rw [Finset.sum_comm]
    _ = ∑ a : α, leftFiber a * rightFiber a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [show leftFiber a * rightFiber a =
              (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
                ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0) by rfl]
          rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          ring
    _ = ∑ a : α,
          (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
            ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0) := by
          rfl

/--
Regrouping of a filtered pair sum with a support condition on the left frequency: the condition
moves onto the left fiber sum at each common frequency.
-/
theorem sum_pair_coeff_if_freq_eq_support_eq_sum_fiber_mul
    {σ τ α : Type*} [Fintype σ] [Fintype τ] [Fintype α] [DecidableEq α]
    (support : α → Prop) [DecidablePred support]
    (coeffLeft : σ → ℝ) (coeffRight : τ → ℝ)
    (freqLeft : σ → α) (freqRight : τ → α) :
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0) *
          (if support (freqLeft s) then 1 else 0)) =
      ∑ a : α,
        ((∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
          (if support a then 1 else 0)) *
          ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0) := by
  classical
  let coeffLeftSupported : σ → ℝ := fun s =>
    coeffLeft s * (if support (freqLeft s) then 1 else 0)
  have hfiber : ∀ a : α,
      (∑ s : σ, coeffLeftSupported s * (if freqLeft s = a then 1 else 0)) =
        (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
          (if support a then 1 else 0) := by
    intro a
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : freqLeft s = a
    · simp [coeffLeftSupported, hs]
    · simp [coeffLeftSupported, hs]
  have hmain :=
    sum_pair_coeff_if_freq_eq_eq_sum_fiber_mul
      coeffLeftSupported coeffRight freqLeft freqRight
  have hleft :
      (∑ s : σ, ∑ t : τ,
        coeffLeftSupported s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0)) =
      (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0) *
          (if support (freqLeft s) then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    by_cases hs : support (freqLeft s)
    · simp [coeffLeftSupported, hs]
    · simp [coeffLeftSupported, hs]
  have hright :
      (∑ a : α,
        (∑ s : σ, coeffLeftSupported s * (if freqLeft s = a then 1 else 0)) *
          ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)) =
      ∑ a : α,
        ((∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
          (if support a then 1 else 0)) *
          ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hfiber a]
  rw [hleft, hright] at hmain
  exact hmain

/--
One-sided fiber bound: if every left fiber sum is nonnegative and every right fiber sum is at most
`mass`, the filtered pair sum is at most the total of the left fiber sums times `mass`. The
hypotheses concern fiber sums only; individual coefficients may be negative.
-/
theorem sum_pair_coeff_if_freq_eq_le_sum_fiber_mul_bound
    {σ τ α : Type*} [Fintype σ] [Fintype τ] [Fintype α] [DecidableEq α]
    (coeffLeft : σ → ℝ) (coeffRight : τ → ℝ)
    (freqLeft : σ → α) (freqRight : τ → α) (mass : ℝ)
    (hleft_nonneg :
      ∀ a : α, 0 ≤
        ∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0))
    (hright_le :
      ∀ a : α,
        (∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)) ≤ mass) :
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0)) ≤
      (∑ a : α,
        ∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) * mass := by
  classical
  let leftFiber : α → ℝ := fun a =>
    ∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)
  let rightFiber : α → ℝ := fun a =>
    ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0)
  have hindicator : ∀ x y : α,
      (∑ a : α,
        ((if x = a then 1 else 0) * (if y = a then 1 else 0) : ℝ)) =
        if x = y then 1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        have hxa : x ≠ a := fun h => hax h.symm
        simp [hxa]
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    · rw [ite_eq_right hxy]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hxa : x = a
      · subst a
        have hyx : y ≠ x := fun h => hxy h.symm
        simp [hyx]
      · rw [ite_eq_right hxa]
        ring
  have hregroup :
      (∑ a : α, leftFiber a * rightFiber a) =
        ∑ s : σ, ∑ t : τ,
          coeffLeft s * coeffRight t *
            (if freqLeft s = freqRight t then 1 else 0) := by
    calc
      (∑ a : α, leftFiber a * rightFiber a)
          = ∑ a : α, ∑ p : σ × τ,
              coeffLeft p.1 * coeffRight p.2 *
                ((if freqLeft p.1 = a then 1 else 0) *
                  (if freqRight p.2 = a then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [show leftFiber a * rightFiber a =
                (∑ s : σ, coeffLeft s * (if freqLeft s = a then 1 else 0)) *
                  ∑ t : τ, coeffRight t * (if freqRight t = a then 1 else 0) by rfl]
            rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro t _
            ring
      _ = ∑ p : σ × τ, ∑ a : α,
              coeffLeft p.1 * coeffRight p.2 *
                ((if freqLeft p.1 = a then 1 else 0) *
                  (if freqRight p.2 = a then 1 else 0)) := by
            rw [Finset.sum_comm]
      _ = ∑ p : σ × τ,
            coeffLeft p.1 * coeffRight p.2 *
              (if freqLeft p.1 = freqRight p.2 then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [← Finset.mul_sum]
            rw [hindicator (freqLeft p.1) (freqRight p.2)]
      _ = ∑ s : σ, ∑ t : τ,
            coeffLeft s * coeffRight t *
              (if freqLeft s = freqRight t then 1 else 0) := by
            rw [Fintype.sum_prod_type]
  calc
    (∑ s : σ, ∑ t : τ,
        coeffLeft s * coeffRight t *
          (if freqLeft s = freqRight t then 1 else 0))
        = ∑ a : α, leftFiber a * rightFiber a := hregroup.symm
    _ ≤ ∑ a : α, leftFiber a * mass := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_left (hright_le a) (hleft_nonneg a)
    _ = (∑ a : α, leftFiber a) * mass := by
          rw [Finset.sum_mul]


end Grassmann.Pseudorandom
