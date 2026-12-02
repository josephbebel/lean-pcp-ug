import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Grassmann.Pseudorandom.Average.Bookkeeping
import Probability.Average.Lemmas

/-!
# Appendix inequalities for TR18-006

This file contains finite analytic inequalities from the appendix of
TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*):
the Cauchy–Schwarz estimates of Lemma A.4 (two-factor, three-factor, four-cycle and weighted
forms), the two-pair Cauchy–Schwarz step of Sections 6 and 7, and the bounded-fiber averaging
estimate of Lemma A.5.
-/

noncomputable section

open scoped BigOperators

namespace Grassmann.Pseudorandom

/-- Triangle inequality for a triple finite sum. -/
theorem abs_sum_triple_le_sum_abs {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) :
    |∑ a : A, ∑ b : B, ∑ c : C, f a b c| ≤
      ∑ a : A, ∑ b : B, ∑ c : C, |f a b c| := by
  classical
  have ha :
      |∑ a : A, ∑ b : B, ∑ c : C, f a b c| ≤
        ∑ a : A, |∑ b : B, ∑ c : C, f a b c| := by
    simpa using
      (Finset.abs_sum_le_sum_abs (fun a : A => ∑ b : B, ∑ c : C, f a b c)
        Finset.univ)
  have hb : ∀ a : A,
      |∑ b : B, ∑ c : C, f a b c| ≤ ∑ b : B, |∑ c : C, f a b c| := by
    intro a
    simpa using
      (Finset.abs_sum_le_sum_abs (fun b : B => ∑ c : C, f a b c) Finset.univ)
  have hc : ∀ a : A, ∀ b : B,
      |∑ c : C, f a b c| ≤ ∑ c : C, |f a b c| := by
    intro a b
    simpa using (Finset.abs_sum_le_sum_abs (fun c : C => f a b c) Finset.univ)
  calc
    |∑ a : A, ∑ b : B, ∑ c : C, f a b c|
        ≤ ∑ a : A, |∑ b : B, ∑ c : C, f a b c| := ha
    _ ≤ ∑ a : A, ∑ b : B, |∑ c : C, f a b c| := by
          apply Finset.sum_le_sum
          intro a _
          exact hb a
    _ ≤ ∑ a : A, ∑ b : B, ∑ c : C, |f a b c| := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          exact hc a b

/--
The two-factor Cauchy-Schwarz base case of TR18-006 Lemma A.4.
-/
theorem two_factor_sum_abs_mul_le_sqrt_sums {X : Type*} [Fintype X]
    (f g : X → ℝ) :
    (∑ x : X, |f x * g x|) ≤
      √(∑ x : X, (f x) ^ 2) * √(∑ x : X, (g x) ^ 2) := by
  calc
    (∑ x : X, |f x * g x|) = ∑ x : X, |f x| * |g x| := by
          apply Finset.sum_congr rfl
          intro x _
          rw [abs_mul]
    _ ≤ √(∑ x : X, |f x| ^ 2) * √(∑ x : X, |g x| ^ 2) := by
          exact Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset X)
            (fun x : X => |f x|) (fun x : X => |g x|)
    _ = √(∑ x : X, (f x) ^ 2) * √(∑ x : X, (g x) ^ 2) := by
          simp [sq_abs]

/--
Signed-sum form of the two-factor Cauchy-Schwarz base case of TR18-006
Lemma A.4.
-/
theorem two_factor_sum_mul_abs_le_sqrt_sums {X : Type*} [Fintype X]
    (f g : X → ℝ) :
    |∑ x : X, f x * g x| ≤
      √(∑ x : X, (f x) ^ 2) * √(∑ x : X, (g x) ^ 2) := by
  calc
    |∑ x : X, f x * g x| ≤ ∑ x : X, |f x * g x| := by
          simpa using
            (Finset.abs_sum_le_sum_abs (fun x : X => f x * g x) Finset.univ)
    _ ≤ √(∑ x : X, (f x) ^ 2) * √(∑ x : X, (g x) ^ 2) :=
          two_factor_sum_abs_mul_le_sqrt_sums f g

/--
Normalized expectation form of the two-factor Cauchy-Schwarz base case of
TR18-006 Lemma A.4.
-/
theorem two_factor_avg_abs_mul_le_sqrt_avgs {X : Type*} [Fintype X] [Nonempty X]
    (f g : X → ℝ) :
    Probability.avg (fun x : X => |f x * g x|) ≤
      √(Probability.avg (fun x : X => (f x) ^ 2)) *
        √(Probability.avg (fun x : X => (g x) ^ 2)) := by
  classical
  have hsum := two_factor_sum_abs_mul_le_sqrt_sums f g
  have hcard_pos : 0 < (Fintype.card X : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := hcard_pos.ne'
  have hsum_f_nonneg : 0 ≤ ∑ x : X, (f x) ^ 2 := by positivity
  have hsum_g_nonneg : 0 ≤ ∑ x : X, (g x) ^ 2 := by positivity
  calc
    Probability.avg (fun x : X => |f x * g x|)
        = (∑ x : X, |f x * g x|) / (Fintype.card X : ℝ) := by
          rfl
    _ ≤ (√(∑ x : X, (f x) ^ 2) * √(∑ x : X, (g x) ^ 2)) /
        (Fintype.card X : ℝ) := by
          exact div_le_div_of_nonneg_right hsum (le_of_lt hcard_pos)
    _ = √((∑ x : X, (f x) ^ 2) / (Fintype.card X : ℝ)) *
        √((∑ x : X, (g x) ^ 2) / (Fintype.card X : ℝ)) := by
          rw [Real.sqrt_div hsum_f_nonneg, Real.sqrt_div hsum_g_nonneg]
          have hsqrt_card_sq :
              √(Fintype.card X : ℝ) * √(Fintype.card X : ℝ) =
                (Fintype.card X : ℝ) := by
            rw [← sq]
            exact Real.sq_sqrt (le_of_lt hcard_pos)
          calc
            (√(∑ x : X, (f x) ^ 2) * √(∑ x : X, (g x) ^ 2)) /
                (Fintype.card X : ℝ) =
                (√(∑ x : X, (f x) ^ 2) * √(∑ x : X, (g x) ^ 2)) /
                  (√(Fintype.card X : ℝ) * √(Fintype.card X : ℝ)) := by
                  rw [hsqrt_card_sq]
            _ = √(∑ x : X, (f x) ^ 2) / √(Fintype.card X : ℝ) *
                (√(∑ x : X, (g x) ^ 2) / √(Fintype.card X : ℝ)) := by
                  field_simp [hcard_ne, hsqrt_card_sq]
    _ = √(Probability.avg (fun x : X => (f x) ^ 2)) *
        √(Probability.avg (fun x : X => (g x) ^ 2)) := by
          rfl

/--
Signed normalized expectation form of the two-factor Cauchy-Schwarz base case
of TR18-006 Lemma A.4.
-/
theorem two_factor_abs_avg_mul_le_sqrt_avgs {X : Type*} [Fintype X] [Nonempty X]
    (f g : X → ℝ) :
    |Probability.avg (fun x : X => f x * g x)| ≤
      √(Probability.avg (fun x : X => (f x) ^ 2)) *
        √(Probability.avg (fun x : X => (g x) ^ 2)) := by
  calc
    |Probability.avg (fun x : X => f x * g x)|
        ≤ Probability.avg (fun x : X => |f x * g x|) :=
          Probability.abs_avg_le_avg_abs (fun x : X => f x * g x)
    _ ≤ √(Probability.avg (fun x : X => (f x) ^ 2)) *
        √(Probability.avg (fun x : X => (g x) ^ 2)) :=
          two_factor_avg_abs_mul_le_sqrt_avgs f g

/--
The three-factor Cauchy-Schwarz estimate used as Lemma A.4 in TR18-006.

This is the concrete matrix-shaped instance used in Section 4.2: each variable
appears in exactly two of the three factors.
-/
theorem triple_sum_abs_mul_le_sqrt_sums {W P Q : Type*}
    [Fintype W] [Fintype P] [Fintype Q]
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ) :
    (∑ w : W, ∑ p : P, ∑ q : Q, |a w p * b w q * c p q|) ≤
      √(∑ w : W, ∑ p : P, (a w p) ^ 2) *
        √(∑ w : W, ∑ q : Q, (b w q) ^ 2) *
          √(∑ p : P, ∑ q : Q, (c p q) ^ 2) := by
  classical
  let inner : W → P → ℝ := fun w p => ∑ q : Q, |b w q| * |c p q|
  let rowB : W → ℝ := fun w => ∑ q : Q, (b w q) ^ 2
  let rowC : P → ℝ := fun p => ∑ q : Q, (c p q) ^ 2
  have hinner_sq : ∀ w p, inner w p ^ 2 ≤ rowB w * rowC p := by
    intro w p
    dsimp [inner, rowB, rowC]
    simpa [sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
        (fun q : Q => |b w q|) (fun q : Q => |c p q|))
  have hD :
      (∑ x : W × P, inner x.1 x.2 ^ 2) ≤
        (∑ w : W, rowB w) * (∑ p : P, rowC p) := by
    calc
      (∑ x : W × P, inner x.1 x.2 ^ 2)
          ≤ ∑ x : W × P, rowB x.1 * rowC x.2 := by
            apply Finset.sum_le_sum
            intro x _
            exact hinner_sq x.1 x.2
      _ = (∑ w : W, rowB w) * (∑ p : P, rowC p) := by
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_mul_sum]
  have hB_nonneg : 0 ≤ ∑ w : W, rowB w := by positivity
  calc
    (∑ w : W, ∑ p : P, ∑ q : Q, |a w p * b w q * c p q|)
        = ∑ x : W × P, |a x.1 x.2| * inner x.1 x.2 := by
          dsimp [inner]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro w _
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          rw [abs_mul, abs_mul]
          ring
    _ ≤ √(∑ x : W × P, |a x.1 x.2| ^ 2) *
        √(∑ x : W × P, inner x.1 x.2 ^ 2) := by
          exact Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (W × P))
            (fun x : W × P => |a x.1 x.2|) (fun x : W × P => inner x.1 x.2)
    _ = √(∑ x : W × P, (a x.1 x.2) ^ 2) *
        √(∑ x : W × P, inner x.1 x.2 ^ 2) := by
          simp [sq_abs]
    _ ≤ √(∑ x : W × P, (a x.1 x.2) ^ 2) *
        √((∑ w : W, rowB w) * (∑ p : P, rowC p)) := by
          have hsqrtD := Real.sqrt_le_sqrt hD
          gcongr
    _ = √(∑ x : W × P, (a x.1 x.2) ^ 2) *
        (√(∑ w : W, rowB w) * √(∑ p : P, rowC p)) := by
          rw [Real.sqrt_mul hB_nonneg]
    _ = √(∑ w : W, ∑ p : P, (a w p) ^ 2) *
        √(∑ w : W, ∑ q : Q, (b w q) ^ 2) *
          √(∑ p : P, ∑ q : Q, (c p q) ^ 2) := by
          dsimp [rowB, rowC]
          rw [Fintype.sum_prod_type]
          ring

/--
Signed-sum version of the three-factor Cauchy-Schwarz estimate.
-/
theorem triple_sum_mul_abs_le_sqrt_sums {W P Q : Type*}
    [Fintype W] [Fintype P] [Fintype Q]
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ) :
    |∑ w : W, ∑ p : P, ∑ q : Q, a w p * b w q * c p q| ≤
      √(∑ w : W, ∑ p : P, (a w p) ^ 2) *
        √(∑ w : W, ∑ q : Q, (b w q) ^ 2) *
          √(∑ p : P, ∑ q : Q, (c p q) ^ 2) := by
  calc
    |∑ w : W, ∑ p : P, ∑ q : Q, a w p * b w q * c p q|
        ≤ ∑ w : W, ∑ p : P, ∑ q : Q, |a w p * b w q * c p q| :=
          abs_sum_triple_le_sum_abs (fun w p q => a w p * b w q * c p q)
    _ ≤ √(∑ w : W, ∑ p : P, (a w p) ^ 2) *
        √(∑ w : W, ∑ q : Q, (b w q) ^ 2) *
          √(∑ p : P, ∑ q : Q, (c p q) ^ 2) :=
          triple_sum_abs_mul_le_sqrt_sums a b c

/--
Normalized expectation form of the three-factor instance of TR18-006
Lemma A.4.
-/
theorem triple_avg_abs_mul_le_sqrt_avgs {W P Q : Type*}
    [Fintype W] [Fintype P] [Fintype Q] [Nonempty W] [Nonempty P] [Nonempty Q]
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ) :
    Probability.avg (fun x : W × P × Q => |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2|) ≤
      √(Probability.avg (fun x : W × P => (a x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : W × Q => (b x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : P × Q => (c x.1 x.2) ^ 2)) := by
  classical
  let cardW : ℝ := Fintype.card W
  let cardP : ℝ := Fintype.card P
  let cardQ : ℝ := Fintype.card Q
  let sumA : ℝ := ∑ w : W, ∑ p : P, (a w p) ^ 2
  let sumB : ℝ := ∑ w : W, ∑ q : Q, (b w q) ^ 2
  let sumC : ℝ := ∑ p : P, ∑ q : Q, (c p q) ^ 2
  have hsum := triple_sum_abs_mul_le_sqrt_sums a b c
  have hcardW_pos : 0 < cardW := by
    dsimp [cardW]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcardP_pos : 0 < cardP := by
    dsimp [cardP]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcardQ_pos : 0 < cardQ := by
    dsimp [cardQ]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcardW_ne : cardW ≠ 0 := hcardW_pos.ne'
  have hcardP_ne : cardP ≠ 0 := hcardP_pos.ne'
  have hcardQ_ne : cardQ ≠ 0 := hcardQ_pos.ne'
  have hsumA_nonneg : 0 ≤ sumA := by
    dsimp [sumA]
    positivity
  have hsumB_nonneg : 0 ≤ sumB := by
    dsimp [sumB]
    positivity
  have hsumC_nonneg : 0 ≤ sumC := by
    dsimp [sumC]
    positivity
  have hden :
      √(cardW * cardP) * √(cardW * cardQ) * √(cardP * cardQ) =
        cardW * cardP * cardQ := by
    have hW_nonneg : 0 ≤ cardW := le_of_lt hcardW_pos
    have hP_nonneg : 0 ≤ cardP := le_of_lt hcardP_pos
    have hQ_nonneg : 0 ≤ cardQ := le_of_lt hcardQ_pos
    rw [Real.sqrt_mul hW_nonneg, Real.sqrt_mul hW_nonneg, Real.sqrt_mul hP_nonneg]
    have hW_sq : (√cardW) ^ 2 = cardW :=
      Real.sq_sqrt hW_nonneg
    have hP_sq : (√cardP) ^ 2 = cardP :=
      Real.sq_sqrt hP_nonneg
    have hQ_sq : (√cardQ) ^ 2 = cardQ :=
      Real.sq_sqrt hQ_nonneg
    ring_nf
    rw [hW_sq, hP_sq, hQ_sq]
  have hsum_order :
      (∑ x : W × P × Q, |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2|) =
        ∑ w : W, ∑ p : P, ∑ q : Q, |a w p * b w q * c p q| := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w _
    rw [Fintype.sum_prod_type]
  calc
    Probability.avg (fun x : W × P × Q => |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2|)
        = (∑ x : W × P × Q, |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2|) /
            (Fintype.card (W × P × Q) : ℝ) := by
          rfl
    _ = (∑ w : W, ∑ p : P, ∑ q : Q, |a w p * b w q * c p q|) /
            (cardW * (cardP * cardQ)) := by
          rw [hsum_order, Fintype.card_prod, Fintype.card_prod]
          dsimp [cardW, cardP, cardQ]
          norm_num
    _ ≤ (√sumA * √sumB * √sumC) / (cardW * (cardP * cardQ)) := by
          dsimp [sumA, sumB, sumC]
          exact div_le_div_of_nonneg_right hsum
            (mul_nonneg (le_of_lt hcardW_pos)
              (mul_nonneg (le_of_lt hcardP_pos) (le_of_lt hcardQ_pos)))
    _ = √(sumA / (cardW * cardP)) *
        √(sumB / (cardW * cardQ)) *
          √(sumC / (cardP * cardQ)) := by
          rw [Real.sqrt_div hsumA_nonneg, Real.sqrt_div hsumB_nonneg,
            Real.sqrt_div hsumC_nonneg]
          have hden_ne :
              √(cardW * cardP) * √(cardW * cardQ) * √(cardP * cardQ) ≠ 0 := by
            rw [hden]
            positivity
          field_simp [hden_ne]
          calc
            √sumA * √sumB * √sumC * √(cardW * cardP) *
                √(cardW * cardQ) * √(cardP * cardQ) =
                √sumA * √sumB * √sumC *
                  (√(cardW * cardP) * √(cardW * cardQ) * √(cardP * cardQ)) := by
              ring
            _ = √sumA * √sumB * √sumC * (cardW * cardP * cardQ) := by
              rw [hden]
            _ = √sumA * √sumB * √sumC * cardW * cardP * cardQ := by
              ring
    _ = √(Probability.avg (fun x : W × P => (a x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : W × Q => (b x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : P × Q => (c x.1 x.2) ^ 2)) := by
          unfold Probability.avg
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
          dsimp [sumA, sumB, sumC, cardW, cardP, cardQ]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]

/--
Signed normalized expectation form of the three-factor instance of TR18-006
Lemma A.4.
-/
theorem triple_abs_avg_mul_le_sqrt_avgs {W P Q : Type*}
    [Fintype W] [Fintype P] [Fintype Q] [Nonempty W] [Nonempty P] [Nonempty Q]
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ) :
    |Probability.avg (fun x : W × P × Q => a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2)| ≤
      √(Probability.avg (fun x : W × P => (a x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : W × Q => (b x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : P × Q => (c x.1 x.2) ^ 2)) := by
  calc
    |Probability.avg (fun x : W × P × Q =>
        a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2)|
        ≤ Probability.avg (fun x : W × P × Q =>
            |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2|) :=
          Probability.abs_avg_le_avg_abs
            (fun x : W × P × Q => a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2)
    _ ≤ √(Probability.avg (fun x : W × P => (a x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : W × Q => (b x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : P × Q => (c x.1 x.2) ^ 2)) :=
          triple_avg_abs_mul_le_sqrt_avgs a b c

/--
Weighted three-factor instance of TR18-006 Lemma A.4.

This is the three-wise analogue of the bounded-weight four-cycle estimate:
bounded signs or indicator weights can be discarded before Cauchy-Schwarz.
-/
theorem Appendix.threeFactor_weighted_abs_avg_mul_le_sqrt_avgs
    {W P Q : Type*}
    [Fintype W] [Fintype P] [Fintype Q] [Nonempty W] [Nonempty P] [Nonempty Q]
    (a : W → P → ℝ) (b : W → Q → ℝ) (c : P → Q → ℝ)
    (weight : W × P × Q → ℝ)
    (hweight : ∀ x, |weight x| ≤ 1) :
    |Probability.avg (fun x : W × P × Q =>
      (a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2) * weight x)| ≤
      √(Probability.avg (fun x : W × P => (a x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : W × Q => (b x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : P × Q => (c x.1 x.2) ^ 2)) := by
  have hpoint : ∀ x : W × P × Q,
      |(a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2) * weight x| ≤
        |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2| := by
    intro x
    calc
      |(a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2) * weight x| =
          |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2| * |weight x| := by
            rw [abs_mul]
      _ ≤ |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2| * 1 := by
            exact mul_le_mul_of_nonneg_left (hweight x) (abs_nonneg _)
      _ = |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2| := by
            ring
  calc
    |Probability.avg (fun x : W × P × Q =>
      (a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2) * weight x)|
        ≤ Probability.avg (fun x : W × P × Q =>
            |(a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2) * weight x|) :=
          Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun x : W × P × Q =>
          |a x.1 x.2.1 * b x.1 x.2.2 * c x.2.1 x.2.2|) := by
          exact Probability.avg_le_avg hpoint
    _ ≤ √(Probability.avg (fun x : W × P => (a x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : W × Q => (b x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : P × Q => (c x.1 x.2) ^ 2)) :=
          triple_avg_abs_mul_le_sqrt_avgs a b c

/-- Triangle inequality for a quadruple finite sum. -/
theorem abs_sum_four_le_sum_abs {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    |∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d| ≤
      ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, |f a b c d| := by
  classical
  have ha :
      |∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d| ≤
        ∑ a : A, |∑ b : B, ∑ c : C, ∑ d : D, f a b c d| := by
    simpa using
      (Finset.abs_sum_le_sum_abs
        (fun a : A => ∑ b : B, ∑ c : C, ∑ d : D, f a b c d) Finset.univ)
  have hb : ∀ a : A,
      |∑ b : B, ∑ c : C, ∑ d : D, f a b c d| ≤
        ∑ b : B, |∑ c : C, ∑ d : D, f a b c d| := by
    intro a
    simpa using
      (Finset.abs_sum_le_sum_abs (fun b : B => ∑ c : C, ∑ d : D, f a b c d)
        Finset.univ)
  have hc : ∀ a : A, ∀ b : B,
      |∑ c : C, ∑ d : D, f a b c d| ≤
        ∑ c : C, |∑ d : D, f a b c d| := by
    intro a b
    simpa using
      (Finset.abs_sum_le_sum_abs (fun c : C => ∑ d : D, f a b c d) Finset.univ)
  have hd : ∀ a : A, ∀ b : B, ∀ c : C,
      |∑ d : D, f a b c d| ≤ ∑ d : D, |f a b c d| := by
    intro a b c
    simpa using (Finset.abs_sum_le_sum_abs (fun d : D => f a b c d) Finset.univ)
  calc
    |∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d|
        ≤ ∑ a : A, |∑ b : B, ∑ c : C, ∑ d : D, f a b c d| := ha
    _ ≤ ∑ a : A, ∑ b : B, |∑ c : C, ∑ d : D, f a b c d| := by
          apply Finset.sum_le_sum
          intro a _
          exact hb a
    _ ≤ ∑ a : A, ∑ b : B, ∑ c : C, |∑ d : D, f a b c d| := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          exact hc a b
    _ ≤ ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, |f a b c d| := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          apply Finset.sum_le_sum
          intro c _
          exact hd a b c

/--
Four-cycle instance of TR18-006 Lemma A.4.

The four factors sit on the edges of a cycle, so every summation variable occurs
in exactly two factors.
-/
theorem four_cycle_sum_abs_mul_le_sqrt_sums {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D,
      |fAB a b * fBC b c * fCD c d * fDA d a|) ≤
      √(∑ a : A, ∑ b : B, (fAB a b) ^ 2) *
        √(∑ b : B, ∑ c : C, (fBC b c) ^ 2) *
          √(∑ c : C, ∑ d : D, (fCD c d) ^ 2) *
            √(∑ d : D, ∑ a : A, (fDA d a) ^ 2) := by
  classical
  let left : A → C → ℝ := fun a c => ∑ b : B, |fAB a b| * |fBC b c|
  let right : A → C → ℝ := fun a c => ∑ d : D, |fCD c d| * |fDA d a|
  let rowAB : A → ℝ := fun a => ∑ b : B, (fAB a b) ^ 2
  let colBC : C → ℝ := fun c => ∑ b : B, (fBC b c) ^ 2
  let rowCD : C → ℝ := fun c => ∑ d : D, (fCD c d) ^ 2
  let colDA : A → ℝ := fun a => ∑ d : D, (fDA d a) ^ 2
  have hleft_sq : ∀ a c, left a c ^ 2 ≤ rowAB a * colBC c := by
    intro a c
    dsimp [left, rowAB, colBC]
    simpa [sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset B)
        (fun b : B => |fAB a b|) (fun b : B => |fBC b c|))
  have hright_sq : ∀ a c, right a c ^ 2 ≤ rowCD c * colDA a := by
    intro a c
    dsimp [right, rowCD, colDA]
    simpa [sq_abs] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset D)
        (fun d : D => |fCD c d|) (fun d : D => |fDA d a|))
  have hleft_sum :
      (∑ x : A × C, left x.1 x.2 ^ 2) ≤
        (∑ a : A, rowAB a) * (∑ c : C, colBC c) := by
    calc
      (∑ x : A × C, left x.1 x.2 ^ 2)
          ≤ ∑ x : A × C, rowAB x.1 * colBC x.2 := by
            apply Finset.sum_le_sum
            intro x _
            exact hleft_sq x.1 x.2
      _ = (∑ a : A, rowAB a) * (∑ c : C, colBC c) := by
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_mul_sum]
  have hright_sum :
      (∑ x : A × C, right x.1 x.2 ^ 2) ≤
        (∑ c : C, rowCD c) * (∑ a : A, colDA a) := by
    calc
      (∑ x : A × C, right x.1 x.2 ^ 2)
          ≤ ∑ x : A × C, rowCD x.2 * colDA x.1 := by
            apply Finset.sum_le_sum
            intro x _
            exact hright_sq x.1 x.2
      _ = (∑ c : C, rowCD c) * (∑ a : A, colDA a) := by
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            rw [Finset.sum_mul_sum]
  have hAB_nonneg : 0 ≤ ∑ a : A, rowAB a := by positivity
  have hBC_nonneg : 0 ≤ ∑ c : C, colBC c := by positivity
  have hCD_nonneg : 0 ≤ ∑ c : C, rowCD c := by positivity
  have hDA_nonneg : 0 ≤ ∑ a : A, colDA a := by positivity
  calc
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D,
      |fAB a b * fBC b c * fCD c d * fDA d a|)
        = ∑ x : A × C, left x.1 x.2 * right x.1 x.2 := by
          dsimp [left, right]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _
          calc
            (∑ b : B, ∑ d : D, |fAB a b * fBC b c * fCD c d * fDA d a|)
                = ∑ b : B, ∑ d : D,
                    (|fAB a b| * |fBC b c|) * (|fCD c d| * |fDA d a|) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  apply Finset.sum_congr rfl
                  intro d _
                  rw [abs_mul, abs_mul, abs_mul]
                  ring_nf
            _ = (∑ b : B, |fAB a b| * |fBC b c|) *
                ∑ d : D, |fCD c d| * |fDA d a| := by
                  rw [Finset.sum_mul_sum]
    _ ≤ √(∑ x : A × C, left x.1 x.2 ^ 2) *
        √(∑ x : A × C, right x.1 x.2 ^ 2) := by
          exact Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (A × C))
            (fun x : A × C => left x.1 x.2) (fun x : A × C => right x.1 x.2)
    _ ≤ √((∑ a : A, rowAB a) * (∑ c : C, colBC c)) *
        √((∑ c : C, rowCD c) * (∑ a : A, colDA a)) := by
          gcongr
    _ = √(∑ a : A, rowAB a) * √(∑ c : C, colBC c) *
        (√(∑ c : C, rowCD c) * √(∑ a : A, colDA a)) := by
          rw [Real.sqrt_mul hAB_nonneg, Real.sqrt_mul hCD_nonneg]
    _ = √(∑ a : A, ∑ b : B, (fAB a b) ^ 2) *
        √(∑ b : B, ∑ c : C, (fBC b c) ^ 2) *
          √(∑ c : C, ∑ d : D, (fCD c d) ^ 2) *
            √(∑ d : D, ∑ a : A, (fDA d a) ^ 2) := by
          have hBC_order :
              (∑ c : C, ∑ b : B, (fBC b c) ^ 2) =
                ∑ b : B, ∑ c : C, (fBC b c) ^ 2 := by
            rw [Finset.sum_comm]
          have hDA_order :
              (∑ a : A, ∑ d : D, (fDA d a) ^ 2) =
                ∑ d : D, ∑ a : A, (fDA d a) ^ 2 := by
            rw [Finset.sum_comm]
          dsimp [rowAB, colBC, rowCD, colDA]
          rw [hBC_order, hDA_order]
          ring

/--
Signed-sum version of the four-cycle Cauchy-Schwarz estimate.
-/
theorem four_cycle_sum_mul_abs_le_sqrt_sums {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ) :
    |∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D,
      fAB a b * fBC b c * fCD c d * fDA d a| ≤
      √(∑ a : A, ∑ b : B, (fAB a b) ^ 2) *
        √(∑ b : B, ∑ c : C, (fBC b c) ^ 2) *
          √(∑ c : C, ∑ d : D, (fCD c d) ^ 2) *
            √(∑ d : D, ∑ a : A, (fDA d a) ^ 2) := by
  calc
    |∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D,
      fAB a b * fBC b c * fCD c d * fDA d a|
        ≤ ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D,
            |fAB a b * fBC b c * fCD c d * fDA d a| :=
          abs_sum_four_le_sum_abs
            (fun a b c d => fAB a b * fBC b c * fCD c d * fDA d a)
    _ ≤ √(∑ a : A, ∑ b : B, (fAB a b) ^ 2) *
        √(∑ b : B, ∑ c : C, (fBC b c) ^ 2) *
          √(∑ c : C, ∑ d : D, (fCD c d) ^ 2) *
            √(∑ d : D, ∑ a : A, (fDA d a) ^ 2) :=
          four_cycle_sum_abs_mul_le_sqrt_sums fAB fBC fCD fDA

/--
Normalized expectation form of the four-cycle instance of TR18-006 Lemma A.4.
-/
theorem four_cycle_avg_abs_mul_le_sqrt_avgs {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ) :
    Probability.avg (fun x : A × B × C × D =>
      |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
        fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1|) ≤
      √(Probability.avg (fun x : A × B => (fAB x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : B × C => (fBC x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : C × D => (fCD x.1 x.2) ^ 2)) *
            √(Probability.avg (fun x : D × A => (fDA x.1 x.2) ^ 2)) := by
  classical
  let cardA : ℝ := Fintype.card A
  let cardB : ℝ := Fintype.card B
  let cardC : ℝ := Fintype.card C
  let cardD : ℝ := Fintype.card D
  let sumAB : ℝ := ∑ a : A, ∑ b : B, (fAB a b) ^ 2
  let sumBC : ℝ := ∑ b : B, ∑ c : C, (fBC b c) ^ 2
  let sumCD : ℝ := ∑ c : C, ∑ d : D, (fCD c d) ^ 2
  let sumDA : ℝ := ∑ d : D, ∑ a : A, (fDA d a) ^ 2
  have hsum := four_cycle_sum_abs_mul_le_sqrt_sums fAB fBC fCD fDA
  have hcardA_pos : 0 < cardA := by
    dsimp [cardA]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcardB_pos : 0 < cardB := by
    dsimp [cardB]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcardC_pos : 0 < cardC := by
    dsimp [cardC]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcardD_pos : 0 < cardD := by
    dsimp [cardD]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsumAB_nonneg : 0 ≤ sumAB := by
    dsimp [sumAB]
    positivity
  have hsumBC_nonneg : 0 ≤ sumBC := by
    dsimp [sumBC]
    positivity
  have hsumCD_nonneg : 0 ≤ sumCD := by
    dsimp [sumCD]
    positivity
  have hsumDA_nonneg : 0 ≤ sumDA := by
    dsimp [sumDA]
    positivity
  have hden :
      √(cardA * cardB) * √(cardB * cardC) *
          √(cardC * cardD) * √(cardA * cardD) =
        cardA * cardB * cardC * cardD := by
    have hA_nonneg : 0 ≤ cardA := le_of_lt hcardA_pos
    have hB_nonneg : 0 ≤ cardB := le_of_lt hcardB_pos
    have hC_nonneg : 0 ≤ cardC := le_of_lt hcardC_pos
    have hD_nonneg : 0 ≤ cardD := le_of_lt hcardD_pos
    rw [Real.sqrt_mul hA_nonneg, Real.sqrt_mul hB_nonneg,
      Real.sqrt_mul hC_nonneg, Real.sqrt_mul hA_nonneg]
    have hA_sq : (√cardA) ^ 2 = cardA :=
      Real.sq_sqrt hA_nonneg
    have hB_sq : (√cardB) ^ 2 = cardB :=
      Real.sq_sqrt hB_nonneg
    have hC_sq : (√cardC) ^ 2 = cardC :=
      Real.sq_sqrt hC_nonneg
    have hD_sq : (√cardD) ^ 2 = cardD :=
      Real.sq_sqrt hD_nonneg
    ring_nf
    rw [hA_sq, hB_sq, hC_sq, hD_sq]
  have hsum_order :
      (∑ x : A × B × C × D,
          |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
            fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1|) =
        ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D,
          |fAB a b * fBC b c * fCD c d * fDA d a| := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type]
  calc
    Probability.avg (fun x : A × B × C × D =>
      |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
        fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1|)
        = (∑ x : A × B × C × D,
            |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
              fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1|) /
            (Fintype.card (A × B × C × D) : ℝ) := by
          rfl
    _ = (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D,
            |fAB a b * fBC b c * fCD c d * fDA d a|) /
          (cardA * (cardB * (cardC * cardD))) := by
          rw [hsum_order, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
          dsimp [cardA, cardB, cardC, cardD]
          norm_num
    _ ≤ (√sumAB * √sumBC * √sumCD * √sumDA) /
          (cardA * (cardB * (cardC * cardD))) := by
          dsimp [sumAB, sumBC, sumCD, sumDA]
          exact div_le_div_of_nonneg_right hsum
            (mul_nonneg (le_of_lt hcardA_pos)
              (mul_nonneg (le_of_lt hcardB_pos)
                (mul_nonneg (le_of_lt hcardC_pos) (le_of_lt hcardD_pos))))
    _ = √(sumAB / (cardA * cardB)) *
        √(sumBC / (cardB * cardC)) *
          √(sumCD / (cardC * cardD)) *
            √(sumDA / (cardA * cardD)) := by
          rw [Real.sqrt_div hsumAB_nonneg, Real.sqrt_div hsumBC_nonneg,
            Real.sqrt_div hsumCD_nonneg, Real.sqrt_div hsumDA_nonneg]
          have hden_ne :
              √(cardA * cardB) * √(cardB * cardC) *
                  √(cardC * cardD) * √(cardA * cardD) ≠ 0 := by
            rw [hden]
            positivity
          field_simp [hden_ne]
          calc
            √sumAB * √sumBC * √sumCD * √sumDA *
                √(cardA * cardB) * √(cardB * cardC) *
                  √(cardC * cardD) * √(cardA * cardD) =
                √sumAB * √sumBC * √sumCD * √sumDA *
                  (√(cardA * cardB) * √(cardB * cardC) *
                    √(cardC * cardD) * √(cardA * cardD)) := by
              ring
            _ = √sumAB * √sumBC * √sumCD * √sumDA *
                (cardA * cardB * cardC * cardD) := by
              rw [hden]
            _ = √sumAB * √sumBC * √sumCD * √sumDA *
                cardA * cardB * cardC * cardD := by
              ring
    _ = √(Probability.avg (fun x : A × B => (fAB x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : B × C => (fBC x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : C × D => (fCD x.1 x.2) ^ 2)) *
            √(Probability.avg (fun x : D × A => (fDA x.1 x.2) ^ 2)) := by
          unfold Probability.avg
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_prod]
          dsimp [sumAB, sumBC, sumCD, sumDA, cardA, cardB, cardC, cardD]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
          ring_nf

/--
Signed normalized expectation form of the four-cycle instance of TR18-006
Lemma A.4.
-/
theorem four_cycle_abs_avg_mul_le_sqrt_avgs {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ) :
    |Probability.avg (fun x : A × B × C × D =>
      fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
        fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1)| ≤
      √(Probability.avg (fun x : A × B => (fAB x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : B × C => (fBC x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : C × D => (fCD x.1 x.2) ^ 2)) *
            √(Probability.avg (fun x : D × A => (fDA x.1 x.2) ^ 2)) := by
  calc
    |Probability.avg (fun x : A × B × C × D =>
      fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
        fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1)|
        ≤ Probability.avg (fun x : A × B × C × D =>
            |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
              fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1|) :=
          Probability.abs_avg_le_avg_abs
            (fun x : A × B × C × D =>
              fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
                fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1)
    _ ≤ √(Probability.avg (fun x : A × B => (fAB x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : B × C => (fBC x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : C × D => (fCD x.1 x.2) ^ 2)) *
            √(Probability.avg (fun x : D × A => (fDA x.1 x.2) ^ 2)) :=
          four_cycle_avg_abs_mul_le_sqrt_avgs fAB fBC fCD fDA

/--
Weighted four-cycle instance of TR18-006 Lemma A.4.

Bounded character or indicator weights can be discarded before applying the
four-cycle Cauchy-Schwarz estimate.
-/
theorem Appendix.fourCycle_weighted_abs_avg_mul_le_sqrt_avgs
    {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (fAB : A → B → ℝ) (fBC : B → C → ℝ) (fCD : C → D → ℝ) (fDA : D → A → ℝ)
    (weight : A × B × C × D → ℝ)
    (hweight : ∀ x, |weight x| ≤ 1) :
    |Probability.avg (fun x : A × B × C × D =>
      (fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
        fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1) * weight x)| ≤
      √(Probability.avg (fun x : A × B => (fAB x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : B × C => (fBC x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : C × D => (fCD x.1 x.2) ^ 2)) *
            √(Probability.avg (fun x : D × A => (fDA x.1 x.2) ^ 2)) := by
  have hpoint : ∀ x : A × B × C × D,
      |(fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
          fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1) * weight x| ≤
        |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
          fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1| := by
    intro x
    calc
      |(fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
          fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1) * weight x| =
          |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
            fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1| * |weight x| := by
            rw [abs_mul]
      _ ≤ |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
            fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1| * 1 := by
            exact mul_le_mul_of_nonneg_left (hweight x) (abs_nonneg _)
      _ = |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
            fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1| := by
            ring
  calc
    |Probability.avg (fun x : A × B × C × D =>
      (fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
        fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1) * weight x)|
        ≤ Probability.avg (fun x : A × B × C × D =>
            |(fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
              fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1) * weight x|) :=
          Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun x : A × B × C × D =>
          |fAB x.1 x.2.1 * fBC x.2.1 x.2.2.1 *
            fCD x.2.2.1 x.2.2.2 * fDA x.2.2.2 x.1|) := by
          exact Probability.avg_le_avg hpoint
    _ ≤ √(Probability.avg (fun x : A × B => (fAB x.1 x.2) ^ 2)) *
        √(Probability.avg (fun x : B × C => (fBC x.1 x.2) ^ 2)) *
          √(Probability.avg (fun x : C × D => (fCD x.1 x.2) ^ 2)) *
            √(Probability.avg (fun x : D × A => (fDA x.1 x.2) ^ 2)) :=
          four_cycle_avg_abs_mul_le_sqrt_avgs fAB fBC fCD fDA

/--
The final two-pair Cauchy-Schwarz step used in TR18-006 Sections 6 and 7.

After the repeated Cauchy-Schwarz reductions, the paper pairs the first and
third square-root factors, and the fourth and second factors, producing
`sqrt Term_1 * sqrt Term_2`.
-/
theorem sum_four_sqrt_mul_le_sqrt_pair_sums {I : Type*} [Fintype I]
    {A B C D : I → ℝ}
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hC : ∀ i, 0 ≤ C i) (hD : ∀ i, 0 ≤ D i) :
    (∑ i : I, √(A i) * √(B i) * √(C i) * √(D i)) ≤
      √(∑ i : I, A i * C i) * √(∑ i : I, D i * B i) := by
  classical
  let f : I → ℝ := fun i => √(A i) * √(C i)
  let g : I → ℝ := fun i => √(D i) * √(B i)
  have hf_sq : (∑ i : I, (f i) ^ 2) = ∑ i : I, A i * C i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    rw [mul_pow, Real.sq_sqrt (hA i), Real.sq_sqrt (hC i)]
  have hg_sq : (∑ i : I, (g i) ^ 2) = ∑ i : I, D i * B i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hD i), Real.sq_sqrt (hB i)]
  have hleft :
      (∑ i : I, √(A i) * √(B i) * √(C i) * √(D i)) =
        ∑ i : I, f i * g i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f, g]
    ring
  calc
    (∑ i : I, √(A i) * √(B i) * √(C i) * √(D i))
        = ∑ i : I, f i * g i := hleft
    _ ≤ √(∑ i : I, (f i) ^ 2) * √(∑ i : I, (g i) ^ 2) := by
          exact Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset I) f g
    _ = √(∑ i : I, A i * C i) * √(∑ i : I, D i * B i) := by
          rw [hf_sq, hg_sq]

/--
Outer-average form of the final two-pair Cauchy-Schwarz step from TR18-006
Sections 6 and 7.

This is the direct shape of the paper's post-reduction expression: average
over the outer variables and sum over the Fourier indices, then pair
first-third and fourth-second factors.
-/
theorem avg_sum_four_sqrt_mul_le_sqrt_avg_pair_sums {G T : Type*}
    [Fintype G] [Fintype T] [Nonempty G]
    {A B C D : G → T → ℝ}
    (hA : ∀ g t, 0 ≤ A g t) (hB : ∀ g t, 0 ≤ B g t)
    (hC : ∀ g t, 0 ≤ C g t) (hD : ∀ g t, 0 ≤ D g t) :
    Probability.avg (fun g : G => ∑ t : T,
      √(A g t) * √(B g t) * √(C g t) * √(D g t)) ≤
      √(Probability.avg (fun g : G => ∑ t : T, A g t * C g t)) *
        √(Probability.avg (fun g : G => ∑ t : T, D g t * B g t)) := by
  exact avg_sum_sqrt_four_le_sqrt_avg_sum_mul_mul_sqrt_avg_sum_mul A B C D
    hA hB hC hD

/--
If `A t` is uniformly bounded by `beta`, then the weighted sum of
`sqrt (A t)` is bounded by `sqrt beta` times the total weight.

This is the final scalar step after applying Lemma A.4 in the proof of
TR18-006 Theorem 4.4.
-/
theorem sum_sqrt_mul_le_sqrt_bound_mul_sum {T : Type*} [Fintype T]
    {A B : T → ℝ} {beta : ℝ}
    (hA_le : ∀ t, A t ≤ beta) (hB_nonneg : ∀ t, 0 ≤ B t) :
    (∑ t : T, √(A t) * B t) ≤ √beta * ∑ t : T, B t := by
  classical
  calc
    (∑ t : T, √(A t) * B t) ≤ ∑ t : T, √beta * B t := by
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hA_le t))
            (hB_nonneg t)
    _ = √beta * ∑ t : T, B t := by
          rw [Finset.mul_sum]

/--
Outer-average form of `sum_sqrt_mul_le_sqrt_bound_mul_sum`.

This is the paper's bound
`E_g[sum_T sqrt(A1(g,T)) A2(g,T)] ≤ sqrt(beta) E_g[sum_T A2(g,T)]`
when `beta` bounds every `A1(g,T)`.
-/
theorem avg_sum_sqrt_mul_le_sqrt_bound_mul_avg_sum {G T : Type*}
    [Fintype G] [Fintype T] {A B : G → T → ℝ} {beta : ℝ}
    (hA_le : ∀ g t, A g t ≤ beta) (hB_nonneg : ∀ g t, 0 ≤ B g t) :
    Probability.avg (fun g : G => ∑ t : T, √(A g t) * B g t) ≤
      √beta * Probability.avg (fun g : G => ∑ t : T, B g t) := by
  calc
    Probability.avg (fun g : G => ∑ t : T, √(A g t) * B g t)
        ≤ Probability.avg (fun g : G => √beta * ∑ t : T, B g t) := by
          apply Probability.avg_le_avg
          intro g
          exact sum_sqrt_mul_le_sqrt_bound_mul_sum (hA_le g) (hB_nonneg g)
    _ = √beta * Probability.avg (fun g : G => ∑ t : T, B g t) := by
          rw [Probability.avg_mul_left]

/--
Finite-maximum version of `avg_sum_sqrt_mul_le_sqrt_bound_mul_avg_sum`.

This is the form used when `beta` is instantiated as `max_{g,T} A1(g,T)`.
-/
theorem avg_sum_sqrt_mul_le_sqrt_max_mul_avg_sum {G T : Type*}
    [Fintype G] [Fintype T] [Nonempty G] [Nonempty T]
    {A B : G → T → ℝ} (hB_nonneg : ∀ g t, 0 ≤ B g t) :
    Probability.avg (fun g : G => ∑ t : T, √(A g t) * B g t) ≤
      √(((Finset.univ : Finset (G × T)).image (fun x => A x.1 x.2)).max'
          (by
            obtain ⟨g⟩ := ‹Nonempty G›
            obtain ⟨t⟩ := ‹Nonempty T›
            exact ⟨A g t, by simp⟩)) *
        Probability.avg (fun g : G => ∑ t : T, B g t) := by
  classical
  apply avg_sum_sqrt_mul_le_sqrt_bound_mul_avg_sum
  · intro g t
    apply Finset.le_max'
    simp
  · exact hB_nonneg

/-- The uniform average over a finite product is the corresponding iterated average. -/
theorem avg_pair_eq_avg_avg {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (f : A → B → ℝ) :
    Probability.avg (fun x : A × B => f x.1 x.2) =
      Probability.avg (fun a : A => Probability.avg (fun b : B => f a b)) := by
  classical
  unfold Probability.avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul]
  rw [Finset.sum_div]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  have hB : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
  field_simp [hA, hB]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  field_simp [hA, hB]

/-- The uniform average over a finite triple product is an iterated average. -/
theorem avg_triple_eq_avg_avg_avg {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    (f : A → B → C → ℝ) :
    Probability.avg (fun x : A × B × C => f x.1 x.2.1 x.2.2) =
      Probability.avg (fun a : A => Probability.avg (fun b : B => Probability.avg (fun c : C => f a b c))) := by
  rw [avg_pair_eq_avg_avg (A := A) (B := B × C)
    (f := fun a bc => f a bc.1 bc.2)]
  apply Probability.avg_eq_of_const
  intro a
  rw [avg_pair_eq_avg_avg (A := B) (B := C) (f := fun b c => f a b c)]

/-- Product-coordinate and nested-average presentations of TR18-006 Lemma A.5 agree. -/
theorem Appendix.sharedProduct_avg_eq_avg_avg_avg
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ) :
    Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2) =
      Probability.avg (fun s : Shared =>
        Probability.avg (fun r : Right => Probability.avg (fun l : Left => lam l s * psi s r))) := by
  calc
    Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2)
        = Probability.avg (fun s : Shared =>
            Probability.avg (fun l : Left => Probability.avg (fun r : Right => lam l s * psi s r))) := by
          rw [avg_triple_eq_avg_avg_avg
            (A := Shared) (B := Left) (C := Right)
            (f := fun s l r => lam l s * psi s r)]
    _ = Probability.avg (fun s : Shared =>
          Probability.avg (fun r : Right => Probability.avg (fun l : Left => lam l s * psi s r))) := by
          apply Probability.avg_eq_of_const
          intro s
          rw [Probability.avg_avg_comm (f := fun l : Left => fun r : Right => lam l s * psi s r)]

/-- The shared/right marginal product average is the corresponding iterated average. -/
theorem Appendix.sharedRight_avg_eq_avg_avg
    {Shared Right : Type*} [Fintype Shared] [Fintype Right]
    [Nonempty Shared] [Nonempty Right] (psi : Shared → Right → ℝ) :
    Probability.avg (fun x : Shared × Right => psi x.1 x.2) =
      Probability.avg (fun s : Shared => Probability.avg (fun r : Right => psi s r)) := by
  rw [avg_pair_eq_avg_avg (A := Shared) (B := Right) (f := psi)]

/--
One-fiber frequency-sum normalization for TR18-006 Lemma A.5.

An unnormalized sum over the frequency coordinate can be absorbed into a
uniform average over `Omega × Freq` by scaling the summand by `|Freq|`.
-/
theorem Appendix.avg_sum_eq_product_avg_scaled
    {Omega Freq : Type*}
    [Fintype Omega] [Fintype Freq] [Nonempty Omega] [Nonempty Freq]
    (f : Omega → Freq → ℝ) :
    Probability.avg (fun omega : Omega => ∑ freq : Freq, f omega freq) =
      Probability.avg (fun x : Omega × Freq => (Fintype.card Freq : ℝ) * f x.1 x.2) := by
  classical
  let freqCard : ℝ := Fintype.card Freq
  have hfreqCard_ne : freqCard ≠ 0 := by
    dsimp [freqCard]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Freq ≠ 0)
  have hscaled :
      Probability.avg (fun x : Omega × Freq => freqCard * f x.1 x.2) =
        Probability.avg (fun omega : Omega => ∑ freq : Freq, f omega freq) := by
    calc
      Probability.avg (fun x : Omega × Freq => freqCard * f x.1 x.2)
          = Probability.avg (fun omega : Omega => ∑ freq : Freq,
              freqCard * f omega freq) / freqCard := by
            exact Probability.avg_product_right_eq_avg_sum_div
              (α := Omega) (β := Freq)
              (f := fun omega freq => freqCard * f omega freq)
      _ = Probability.avg (fun omega : Omega => freqCard * ∑ freq : Freq,
              f omega freq) / freqCard := by
            congr 1
            apply Probability.avg_eq_of_const
            intro omega
            rw [← Finset.mul_sum]
      _ = (freqCard * Probability.avg (fun omega : Omega => ∑ freq : Freq,
              f omega freq)) / freqCard := by
            rw [Probability.avg_mul_left]
      _ = Probability.avg (fun omega : Omega => ∑ freq : Freq, f omega freq) := by
            field_simp [hfreqCard_ne]
  simpa [freqCard] using hscaled.symm

/--
Frequency-sum form of TR18-006 Lemma A.5.

The paper often has an unnormalized sum over Fourier-frequency tuples outside
two independent fiber averages.  The formal shared-product API uses a uniform
average over the shared coordinate, so absorbing the frequency tuple into
`Shared := Omega × Freq` requires scaling the left factor by `|Freq|`.
-/
theorem Appendix.avg_sum_fiberProducts_eq_sharedProduct_avg_scaledLeft
    {Omega Freq Left Right : Type*}
    [Fintype Omega] [Fintype Freq] [Fintype Left] [Fintype Right]
    [Nonempty Omega] [Nonempty Freq] [Nonempty Left] [Nonempty Right]
    (lam : Omega → Left → Freq → ℝ) (psi : Omega → Right → Freq → ℝ) :
    Probability.avg (fun omega : Omega => ∑ freq : Freq,
        Probability.avg (fun left : Left => lam omega left freq) *
          Probability.avg (fun right : Right => psi omega right freq)) =
      Probability.avg (fun x : (Omega × Freq) × Left × Right =>
        ((Fintype.card Freq : ℝ) * lam x.1.1 x.2.1 x.1.2) *
          psi x.1.1 x.2.2 x.1.2) := by
  classical
  let freqCard : ℝ := Fintype.card Freq
  let productFiber : Omega × Freq → ℝ := fun os =>
    Probability.avg (fun left : Left => lam os.1 left os.2) *
      Probability.avg (fun right : Right => psi os.1 right os.2)
  have hfreqCard_ne : freqCard ≠ 0 := by
    dsimp [freqCard]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Freq ≠ 0)
  have hscaled :
      Probability.avg (fun os : Omega × Freq => freqCard * productFiber os) =
        Probability.avg (fun omega : Omega => ∑ freq : Freq,
          productFiber (omega, freq)) := by
    calc
      Probability.avg (fun os : Omega × Freq => freqCard * productFiber os)
          = Probability.avg (fun omega : Omega => ∑ freq : Freq,
              freqCard * productFiber (omega, freq)) / freqCard := by
            exact Probability.avg_product_right_eq_avg_sum_div
              (α := Omega) (β := Freq)
              (f := fun omega freq => freqCard * productFiber (omega, freq))
      _ = Probability.avg (fun omega : Omega => freqCard * ∑ freq : Freq,
              productFiber (omega, freq)) / freqCard := by
            congr 1
            apply Probability.avg_eq_of_const
            intro omega
            rw [← Finset.mul_sum]
      _ = (freqCard * Probability.avg (fun omega : Omega => ∑ freq : Freq,
              productFiber (omega, freq))) / freqCard := by
            rw [Probability.avg_mul_left]
      _ = Probability.avg (fun omega : Omega => ∑ freq : Freq,
              productFiber (omega, freq)) := by
            field_simp [hfreqCard_ne]
  have hshared :
      Probability.avg (fun x : (Omega × Freq) × Left × Right =>
        ((Fintype.card Freq : ℝ) * lam x.1.1 x.2.1 x.1.2) *
          psi x.1.1 x.2.2 x.1.2) =
        Probability.avg (fun os : Omega × Freq =>
          Probability.avg (fun right : Right => Probability.avg (fun left : Left =>
            (freqCard * lam os.1 left os.2) * psi os.1 right os.2))) := by
    simpa [freqCard] using
      Appendix.sharedProduct_avg_eq_avg_avg_avg
        (Left := Left) (Shared := Omega × Freq) (Right := Right)
        (lam := fun left os => freqCard * lam os.1 left os.2)
        (psi := fun os right => psi os.1 right os.2)
  have hnested :
      Probability.avg (fun os : Omega × Freq =>
          Probability.avg (fun right : Right => Probability.avg (fun left : Left =>
            (freqCard * lam os.1 left os.2) * psi os.1 right os.2))) =
        Probability.avg (fun os : Omega × Freq => freqCard * productFiber os) := by
    apply Probability.avg_eq_of_const
    intro os
    calc
      Probability.avg (fun right : Right => Probability.avg (fun left : Left =>
          (freqCard * lam os.1 left os.2) * psi os.1 right os.2))
          = Probability.avg (fun right : Right =>
              (freqCard * Probability.avg (fun left : Left => lam os.1 left os.2)) *
                psi os.1 right os.2) := by
            apply Probability.avg_eq_of_const
            intro right
            rw [avg_mul_right, Probability.avg_mul_left]
      _ = (freqCard * Probability.avg (fun left : Left => lam os.1 left os.2)) *
            Probability.avg (fun right : Right => psi os.1 right os.2) := by
            rw [Probability.avg_mul_left]
      _ = freqCard * productFiber os := by
            dsimp [productFiber]
            ring
  calc
    Probability.avg (fun omega : Omega => ∑ freq : Freq,
        Probability.avg (fun left : Left => lam omega left freq) *
          Probability.avg (fun right : Right => psi omega right freq))
        = Probability.avg (fun os : Omega × Freq => freqCard * productFiber os) := by
          simpa [productFiber] using hscaled.symm
    _ = Probability.avg (fun os : Omega × Freq =>
          Probability.avg (fun right : Right => Probability.avg (fun left : Left =>
            (freqCard * lam os.1 left os.2) * psi os.1 right os.2))) := hnested.symm
    _ = Probability.avg (fun x : (Omega × Freq) × Left × Right =>
        ((Fintype.card Freq : ℝ) * lam x.1.1 x.2.1 x.1.2) *
          psi x.1.1 x.2.2 x.1.2) := hshared.symm

/--
Bounded-fiber form of TR18-006 Lemma A.5.

The ambient input is split as `Shared × LeftOnly × RightOnly`.  A left factor
depends on `LeftOnly × Shared`, a nonnegative right factor depends on
`Shared × RightOnly`, and the product average is bounded by any uniform bound
on the left fiber averages times the right average.  The paper assumes both
factors are nonnegative; this formal statement only needs nonnegativity of the
right factor.
-/
theorem Appendix.sharedProduct_avg_le_bound_mul_avg
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ) {beta : ℝ}
    (hleft_bound : ∀ s, Probability.avg (fun l : Left => lam l s) ≤ beta)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r) :
    Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2) ≤
      beta * Probability.avg (fun x : Shared × Right => psi x.1 x.2) := by
  classical
  let leftFiberSum : Shared → ℝ := fun s => ∑ l : Left, lam l s
  let rightFiberSum : Shared → ℝ := fun s => ∑ r : Right, psi s r
  have hLeft_card_pos : 0 < (Fintype.card Left : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hShared_card_pos : 0 < (Fintype.card Shared : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hRight_card_pos : 0 < (Fintype.card Right : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hLeft_card_ne : (Fintype.card Left : ℝ) ≠ 0 := hLeft_card_pos.ne'
  have hShared_card_ne : (Fintype.card Shared : ℝ) ≠ 0 := hShared_card_pos.ne'
  have hRight_card_ne : (Fintype.card Right : ℝ) ≠ 0 := hRight_card_pos.ne'
  have hBeta_bound : ∀ s, leftFiberSum s ≤ (Fintype.card Left : ℝ) * beta := by
    intro s
    have hsum_div : leftFiberSum s / (Fintype.card Left : ℝ) ≤ beta := by
      simpa [Probability.avg, leftFiberSum] using hleft_bound s
    calc
      leftFiberSum s =
          (leftFiberSum s / (Fintype.card Left : ℝ)) *
            (Fintype.card Left : ℝ) := by
            field_simp [hLeft_card_ne]
      _ ≤ beta * (Fintype.card Left : ℝ) := by
            exact mul_le_mul_of_nonneg_right hsum_div (le_of_lt hLeft_card_pos)
      _ = (Fintype.card Left : ℝ) * beta := by
            ring
  have hRight_nonneg : ∀ s, 0 ≤ rightFiberSum s := by
    intro s
    dsimp [rightFiberSum]
    exact Finset.sum_nonneg (fun r _ => hpsi_nonneg s r)
  have hsum_bound :
      (∑ s : Shared, leftFiberSum s * rightFiberSum s) ≤
        ∑ s : Shared, ((Fintype.card Left : ℝ) * beta) * rightFiberSum s := by
    apply Finset.sum_le_sum
    intro s _
    exact mul_le_mul_of_nonneg_right (hBeta_bound s) (hRight_nonneg s)
  have hleft_sum :
      (∑ x : Shared × Left × Right, lam x.2.1 x.1 * psi x.1 x.2.2) =
        ∑ s : Shared, leftFiberSum s * rightFiberSum s := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.sum_prod_type]
    dsimp [leftFiberSum, rightFiberSum]
    rw [Finset.sum_mul_sum]
  have hright_sum :
      (∑ x : Shared × Right, psi x.1 x.2) =
        ∑ s : Shared, rightFiberSum s := by
    rw [Fintype.sum_prod_type]
  calc
    Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2)
        = (∑ x : Shared × Left × Right, lam x.2.1 x.1 * psi x.1 x.2.2) /
            (Fintype.card (Shared × Left × Right) : ℝ) := by
          rfl
    _ = (∑ s : Shared, leftFiberSum s * rightFiberSum s) /
            ((Fintype.card Shared : ℝ) *
              ((Fintype.card Left : ℝ) * (Fintype.card Right : ℝ))) := by
          rw [hleft_sum, Fintype.card_prod, Fintype.card_prod]
          norm_num
    _ ≤ (∑ s : Shared, ((Fintype.card Left : ℝ) * beta) * rightFiberSum s) /
            ((Fintype.card Shared : ℝ) *
              ((Fintype.card Left : ℝ) * (Fintype.card Right : ℝ))) := by
          exact div_le_div_of_nonneg_right hsum_bound
            (mul_nonneg (le_of_lt hShared_card_pos)
              (mul_nonneg (le_of_lt hLeft_card_pos) (le_of_lt hRight_card_pos)))
    _ = beta * ((∑ s : Shared, rightFiberSum s) /
            ((Fintype.card Shared : ℝ) * (Fintype.card Right : ℝ))) := by
          rw [← Finset.mul_sum]
          field_simp [hLeft_card_ne, hShared_card_ne, hRight_card_ne]
    _ = beta * Probability.avg (fun x : Shared × Right => psi x.1 x.2) := by
          unfold Probability.avg
          rw [hright_sum, Fintype.card_prod, Nat.cast_mul]

/--
Equivalence-pulled bounded-fiber form of TR18-006 Lemma A.5.

This is the version needed when the paper's coordinates have already been
constructed as an equivalence from a concrete ambient domain `X` to
`Shared × Left × Right`.  The left factor must be constant on the `Right`
coordinate, the right factor must be constant on the `Left` coordinate and
nonnegative, and the conditional left averages are uniformly bounded by
`beta`.
-/
theorem Appendix.sharedProduct_avg_le_bound_mul_avg_of_equiv
    {X Left Shared Right : Type*}
    [Fintype X] [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (e : X ≃ Shared × Left × Right)
    (leftFactor rightFactor : X → ℝ)
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ) {beta : ℝ}
    (hleft : ∀ x, leftFactor x = lam (e x).2.1 (e x).1)
    (hright : ∀ x, rightFactor x = psi (e x).1 (e x).2.2)
    (hleft_bound : ∀ s, Probability.avg (fun l : Left => lam l s) ≤ beta)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r) :
    Probability.avg (fun x : X => leftFactor x * rightFactor x) ≤
      beta * Probability.avg (fun x : Shared × Right => psi x.1 x.2) := by
  classical
  calc
    Probability.avg (fun x : X => leftFactor x * rightFactor x)
        = Probability.avg (fun x : X => lam (e x).2.1 (e x).1 * psi (e x).1 (e x).2.2) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [hleft x, hright x]
    _ = Probability.avg (fun y : Shared × Left × Right => lam y.2.1 y.1 * psi y.1 y.2.2) := by
          unfold Probability.avg
          rw [Equiv.sum_comp e
            (fun y : Shared × Left × Right => lam y.2.1 y.1 * psi y.1 y.2.2)]
          rw [Fintype.card_congr e]
    _ ≤ beta * Probability.avg (fun x : Shared × Right => psi x.1 x.2) :=
          Appendix.sharedProduct_avg_le_bound_mul_avg
            (Left := Left) (Shared := Shared) (Right := Right)
            (lam := lam) (psi := psi) hleft_bound hpsi_nonneg

/--
TR18-006 Lemma A.5 in product-coordinate finite-maximum form.

The ambient input is split as `Shared × LeftOnly × RightOnly`.  A left factor
depends on `LeftOnly × Shared`, a nonnegative right factor depends on
`Shared × RightOnly`, and the product average is bounded by the largest left
fiber average times the right average.  This is the form stated in the paper; it is
`Appendix.sharedProduct_avg_le_bound_mul_avg` with the bound taken to be that maximum.
-/
theorem Appendix.sharedProduct_avg_le_maxFiberAvg_mul_avg
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r) :
    Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2) ≤
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l : Left => lam l s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s), by simp⟩) *
        Probability.avg (fun x : Shared × Right => psi x.1 x.2) := by
  classical
  apply Appendix.sharedProduct_avg_le_bound_mul_avg (lam := lam) (psi := psi)
  · intro s
    apply Finset.le_max'
    simp
  · exact hpsi_nonneg

/--
TR18-006 Lemma A.5 in witness-max form.

The finite-maximum statement bounds the shared product by the maximum
left-fiber average.  This version gives a shared value `sharedMax` attaining that maximum, so the
bound reads `avg (lam · psi) ≤ avg_l lam l sharedMax * avg psi`.
-/
theorem Appendix.sharedProduct_avg_le_someFiberAvg_mul_avg
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r) :
    ∃ sharedMax : Shared,
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2) ≤
        Probability.avg (fun l : Left => lam l sharedMax) *
          Probability.avg (fun x : Shared × Right => psi x.1 x.2) := by
  classical
  let fiberAvgs : Finset ℝ :=
    (Finset.univ : Finset Shared).image
      (fun s => Probability.avg (fun l : Left => lam l s))
  have hfiberAvgs_nonempty : fiberAvgs.Nonempty := by
    obtain ⟨s0⟩ := ‹Nonempty Shared›
    exact ⟨Probability.avg (fun l : Left => lam l s0), by simp [fiberAvgs]⟩
  obtain ⟨sharedMax, _, hsharedMax⟩ :=
    Finset.mem_image.mp (Finset.max'_mem fiberAvgs hfiberAvgs_nonempty)
  refine ⟨sharedMax, ?_⟩
  have hmax :
      fiberAvgs.max' hfiberAvgs_nonempty =
        Probability.avg (fun l : Left => lam l sharedMax) :=
    hsharedMax.symm
  have hbound :=
    Appendix.sharedProduct_avg_le_maxFiberAvg_mul_avg
      (lam := lam) (psi := psi) hpsi_nonneg
  simpa [fiberAvgs, hmax] using hbound

/--
Finite analytic core of the TR18-006 Theorem 4.4 estimate.

For each fixed `g` and `t`, Lemma A.4 bounds the absolute triple convolution by
`sqrt A1(g,t) * A2(g,t)`.  A uniform bound on `A1` and an averaged bound on the
sum of `A2` then give the displayed estimate.
-/
theorem avg_sum_abs_threewise_convolution_le_sqrt_bound_mul_avg_sq
    {G T W P : Type*} [Fintype G] [Fintype T] [Fintype W] [Fintype P]
    (a : G → W → T → P → ℝ) (c : G → T → P → P → ℝ) {beta alpha : ℝ}
    (hC : ∀ g t, (∑ p : P, ∑ q : P, (c g t p q) ^ 2) ≤ beta)
    (hA : Probability.avg (fun g : G => ∑ t : T, ∑ w : W, ∑ p : P,
      (a g w t p) ^ 2) ≤ alpha) :
    Probability.avg (fun g : G => ∑ t : T,
      |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|) ≤
      √beta * alpha := by
  classical
  let A2 : G → T → ℝ := fun g t => ∑ w : W, ∑ p : P, (a g w t p) ^ 2
  have hA2_nonneg : ∀ g t, 0 ≤ A2 g t := by
    intro g t
    dsimp [A2]
    positivity
  have hpoint : ∀ g t,
      |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q| ≤
        √beta * A2 g t := by
    intro g t
    have htriple :=
      triple_sum_mul_abs_le_sqrt_sums
        (fun w p => a g w t p) (fun w q => a g w t q) (fun p q => c g t p q)
    have hsums :
        (∑ w : W, ∑ q : P, (a g w t q) ^ 2) = A2 g t := by
      rfl
    have hA2sqrt :
        √(A2 g t) * √(A2 g t) = A2 g t := by
      rw [← sq]
      exact Real.sq_sqrt (hA2_nonneg g t)
    calc
      |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|
          ≤ √(A2 g t) * √(A2 g t) *
            √(∑ p : P, ∑ q : P, (c g t p q) ^ 2) := by
            simpa [A2, hsums] using htriple
      _ = √(∑ p : P, ∑ q : P, (c g t p q) ^ 2) * A2 g t := by
            rw [hA2sqrt]
            ring
      _ ≤ √beta * A2 g t := by
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hC g t))
              (hA2_nonneg g t)
  calc
    Probability.avg (fun g : G => ∑ t : T,
      |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|)
        ≤ Probability.avg (fun g : G => ∑ t : T, √beta * A2 g t) := by
          apply Probability.avg_le_avg
          intro g
          apply Finset.sum_le_sum
          intro t _
          exact hpoint g t
    _ = √beta * Probability.avg (fun g : G => ∑ t : T, A2 g t) := by
          rw [← Probability.avg_mul_left]
          apply Probability.avg_eq_of_const
          intro g
          rw [Finset.mul_sum]
    _ ≤ √beta * alpha := by
          exact mul_le_mul_of_nonneg_left (by simpa [A2] using hA) (Real.sqrt_nonneg beta)

/--
TR18-006 Lemma A.5, in the bounded conditional-expectation form used in the
fourth-moment argument.

Think of `A` as the coordinates only seen by `lambda`, `B` as the coordinates
only seen by `psi`, and `C` as the overlap.  If every conditional average of
`lambda` over `A` is at most `beta`, then the joint average of `lambda * psi` is
bounded by `beta` times the marginal average of `psi`.
-/
theorem avg_avg_mul_le_bound_mul_avg {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    {lambda : A → C → ℝ} {psi : C → B → ℝ} {beta : ℝ}
    (hpsi_nonneg : ∀ c b, 0 ≤ psi c b)
    (hbound : ∀ c, Probability.avg (fun a : A => lambda a c) ≤ beta) :
    Probability.avg (fun c : C =>
      Probability.avg (fun b : B =>
        Probability.avg (fun a : A => lambda a c * psi c b))) ≤
      beta * Probability.avg (fun c : C => Probability.avg (fun b : B => psi c b)) := by
  have hflat :=
    Appendix.sharedProduct_avg_le_bound_mul_avg
      (Left := A) (Shared := C) (Right := B)
      (lam := lambda) (psi := psi) hbound hpsi_nonneg
  rw [Appendix.sharedProduct_avg_eq_avg_avg_avg
    (Left := A) (Shared := C) (Right := B) (lam := lambda) (psi := psi)] at hflat
  rw [Appendix.sharedRight_avg_eq_avg_avg
    (Shared := C) (Right := B) (psi := psi)] at hflat
  exact hflat

/--
Finite-maximum form of TR18-006 Lemma A.5.

This is the paper's displayed bound: take the maximum conditional average over
the overlap coordinate `C`.
-/
theorem avg_avg_mul_le_max_avg_mul_avg {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    {lambda : A → C → ℝ} {psi : C → B → ℝ}
    (hpsi_nonneg : ∀ c b, 0 ≤ psi c b) :
    Probability.avg (fun c : C =>
      Probability.avg (fun b : B =>
        Probability.avg (fun a : A => lambda a c * psi c b))) ≤
      (((Finset.univ : Finset C).image
          (fun c => Probability.avg (fun a : A => lambda a c))).max'
            (by
              obtain ⟨c⟩ := ‹Nonempty C›
              exact ⟨Probability.avg (fun a : A => lambda a c), by simp⟩)) *
        Probability.avg (fun c : C => Probability.avg (fun b : B => psi c b)) := by
  classical
  apply avg_avg_mul_le_bound_mul_avg hpsi_nonneg
  intro c
  apply Finset.le_max'
  simp

end Grassmann.Pseudorandom
