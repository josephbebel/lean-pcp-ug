import Grassmann.BilinearForms.Cross.Distance
import Probability.Average.Fubini
import Probability.Average.L2

/-!
# Stable two-set lemma

This file proves the stable two-set lemma used in the rounding step (Phase K in the outline of
`Grassmann.BilinearForms.MainTheorem`): if a sign function `Z` on a product `X × Y` satisfies
`E[(Z - F(x) - S(y))²] ≤ d²` with `0 ≤ d ≤ 1`, then `Z` is within Hamming distance `d + √(6d)` of
a sign function of `x` alone or of `y` alone (`stable_twoSet`). The exact case `d = 0` is proved
first. The quantitative proof applies the mixed-centering projection to `(F + S)² - 1`, which
is twice the product of the centered summands, to show that one centered summand has small `L¹`
norm, and then rounds the other.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Two distinct signs have real sum zero. -/
theorem Sign.coe_add_eq_zero_of_ne (a b : Sign) (hab : a ≠ b) :
    (a : ℝ) + (b : ℝ) = 0 := by
  rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
  · exfalso
    apply hab
    apply Subtype.ext
    rw [ha, hb]

  · rw [ha, hb]
    norm_num
  · rw [ha, hb]
    norm_num
  · exfalso
    apply hab
    apply Subtype.ext
    rw [ha, hb]

@[simp] theorem Sign.abs_coe (a : Sign) : |(a : ℝ)| = 1 := by
  rcases a.2 with ha | ha <;> rw [ha] <;> norm_num

/-- Exact two-set sum lemma: if `F(x)+S(y)` is always a sign, one summand is constant. -/
theorem exact_twoSet_sum_constant
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign)
    (hrepr : ∀ x y, (Z (x, y) : ℝ) = F x + S y) :
    (∃ c : ℝ, ∀ x, F x = c) ∨ ∃ c : ℝ, ∀ y, S y = c := by
  let x₀ : X := Classical.choice inferInstance
  by_cases hF : ∀ x, F x = F x₀
  · exact Or.inl ⟨F x₀, hF⟩
  · right
    push Not at hF
    obtain ⟨x₁, hx₁⟩ := hF
    refine ⟨-(F x₀ + F x₁) / 2, ?_⟩
    intro y
    have hsignNe : Z (x₀, y) ≠ Z (x₁, y) := by
      intro hsign
      have hcoe := congrArg (fun z : Sign => (z : ℝ)) hsign
      rw [hrepr x₀ y, hrepr x₁ y] at hcoe
      apply hx₁
      linarith
    have hsum := Sign.coe_add_eq_zero_of_ne (Z (x₀, y)) (Z (x₁, y)) hsignNe
    rw [hrepr x₀ y, hrepr x₁ y] at hsum
    linarith

/-- At zero error, a sign-valued two-set sum depends on only one coordinate. -/
theorem exact_twoSet_depends_on_one_coordinate
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign)
    (hrepr : ∀ x y, (Z (x, y) : ℝ) = F x + S y) :
    (∃ h : X → Sign, ∀ x y, Z (x, y) = h x) ∨
      ∃ h : Y → Sign, ∀ x y, Z (x, y) = h y := by
  rcases exact_twoSet_sum_constant F S Z hrepr with hF | hS
  · right
    obtain ⟨c, hc⟩ := hF
    let x₀ : X := Classical.choice inferInstance
    let h : Y → Sign := fun y => Z (x₀, y)
    refine ⟨h, ?_⟩
    intro x y
    apply Subtype.ext
    change (Z (x, y) : ℝ) = (Z (x₀, y) : ℝ)
    rw [hrepr x y, hrepr x₀ y, hc x, hc x₀]
  · left
    obtain ⟨c, hc⟩ := hS
    let y₀ : Y := Classical.choice inferInstance
    let h : X → Sign := fun x => Z (x, y₀)
    refine ⟨h, ?_⟩
    intro x y
    apply Subtype.ext
    change (Z (x, y) : ℝ) = (Z (x, y₀) : ℝ)
    rw [hrepr x y, hrepr x y₀, hc y, hc y₀]

/-- The mixed-centering projection `H(x, y) - E_{y'} H(x, y') - E_{x'} H(x', y) + E H` of a
function on `X × Y`, which removes both one-coordinate conditional means. -/
def mixedCentered
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (H : X × Y → ℝ) (x : X) (y : Y) : ℝ :=
  H (x, y) - Probability.avg (fun y' => H (x, y')) - Probability.avg (fun x' => H (x', y)) +
    Probability.avg (fun x' => Probability.avg (fun y' => H (x', y')))

/-- The mixed projection of `(F+S)²-1` is twice the product of the centered summands. -/
theorem mixedCentered_additiveSquare
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (x : X) (y : Y) :
    mixedCentered (fun pair : X × Y => (F pair.1 + S pair.2) ^ 2 - 1) x y =
      2 * (F x - Probability.avg F) * (S y - Probability.avg S) := by
  let H : X × Y → ℝ := fun pair => (F pair.1 + S pair.2) ^ 2 - 1
  have hrow : ∀ x : X, Probability.avg (fun y' : Y => H (x, y')) =
      F x ^ 2 + 2 * F x * Probability.avg S + Probability.avg (fun y' => S y' ^ 2) - 1 := by
    intro x
    rw [show (fun y' : Y => H (x, y')) = fun y' =>
        F x ^ 2 + 2 * F x * S y' + S y' ^ 2 - 1 by
      funext y'
      dsimp [H]
      ring]
    rw [show (fun y' : Y => F x ^ 2 + 2 * F x * S y' + S y' ^ 2 - 1) =
        fun y' => (F x ^ 2 - 1) + (2 * F x) * S y' + S y' ^ 2 by
      funext y'
      ring]
    rw [Probability.avg_add, Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
    ring
  have hcolumn : Probability.avg (fun x' : X => H (x', y)) =
      Probability.avg (fun x' => F x' ^ 2) + 2 * Probability.avg F * S y + S y ^ 2 - 1 := by
    rw [show (fun x' : X => H (x', y)) = fun x' =>
        F x' ^ 2 + 2 * F x' * S y + S y ^ 2 - 1 by
      funext x'
      dsimp [H]
      ring]
    rw [show (fun x' : X => F x' ^ 2 + 2 * F x' * S y + S y ^ 2 - 1) =
        fun x' => F x' ^ 2 + (2 * S y) * F x' + (S y ^ 2 - 1) by
      funext x'
      ring]
    rw [Probability.avg_add, Probability.avg_add, Probability.avg_mul_left, Probability.avg_const]
    ring
  have htotal : Probability.avg (fun x' : X => Probability.avg (fun y' : Y => H (x', y'))) =
      Probability.avg (fun x' => F x' ^ 2) + 2 * Probability.avg F * Probability.avg S +
        Probability.avg (fun y' => S y' ^ 2) - 1 := by
    rw [show (fun x' : X => Probability.avg (fun y' : Y => H (x', y'))) = fun x' =>
        F x' ^ 2 + 2 * F x' * Probability.avg S + Probability.avg (fun y' => S y' ^ 2) - 1 by
      funext x'
      exact hrow x']
    rw [show (fun x' : X =>
        F x' ^ 2 + 2 * F x' * Probability.avg S + Probability.avg (fun y' => S y' ^ 2) - 1) =
      fun x' => F x' ^ 2 + (2 * Probability.avg S) * F x' +
        (Probability.avg (fun y' => S y' ^ 2) - 1) by
      funext x'
      ring]
    rw [Probability.avg_add, Probability.avg_add, Probability.avg_mul_left, Probability.avg_const]
    ring
  unfold mixedCentered
  change H (x, y) - Probability.avg (fun y' => H (x, y')) -
    Probability.avg (fun x' => H (x', y)) +
      Probability.avg (fun x' => Probability.avg (fun y' => H (x', y'))) = _
  rw [hrow x, hcolumn, htotal]
  dsimp [H]
  ring

/-- The mixed-centering projection has normalized `L¹` operator norm at most four. -/
theorem avg_abs_mixedCentered_le_four
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (H : X × Y → ℝ) :
    Probability.avg (fun x => Probability.avg (fun y => |mixedCentered H x y|)) ≤
      4 * Probability.avg (fun x => Probability.avg (fun y => |H (x, y)|)) := by
  let rowMean : X → ℝ := fun x => Probability.avg (fun y => H (x, y))
  let columnMean : Y → ℝ := fun y => Probability.avg (fun x => H (x, y))
  let totalMean : ℝ := Probability.avg (fun x => Probability.avg (fun y => H (x, y)))
  let L : ℝ := Probability.avg (fun x => Probability.avg (fun y => |H (x, y)|))
  have hpoint : ∀ x y, |mixedCentered H x y| ≤
      |H (x, y)| + |rowMean x| + |columnMean y| + |totalMean| := by
    intro x y
    have h₁ := abs_add_le (H (x, y) - rowMean x - columnMean y) totalMean
    have h₂ := abs_sub (H (x, y) - rowMean x) (columnMean y)
    have h₃ := abs_sub (H (x, y)) (rowMean x)
    unfold mixedCentered rowMean columnMean totalMean
    nlinarith
  have hrow : Probability.avg (fun x => |rowMean x|) ≤ L := by
    dsimp [L]
    apply Probability.avg_le_avg
    intro x
    exact Probability.abs_avg_le_avg_abs (fun y => H (x, y))
  have hcolumn : Probability.avg (fun y => |columnMean y|) ≤ L := by
    have h := Probability.avg_le_avg
      (fun y => Probability.abs_avg_le_avg_abs (fun x => H (x, y)))
    rw [Probability.avg_avg_comm] at h
    exact h
  have htotal : |totalMean| ≤ L := by
    have houter := Probability.abs_avg_le_avg_abs (fun x => Probability.avg (fun y => H (x, y)))
    have hinner : Probability.avg (fun x => |Probability.avg (fun y => H (x, y))|) ≤ L := by
      dsimp [L]
      apply Probability.avg_le_avg
      intro x
      exact Probability.abs_avg_le_avg_abs (fun y => H (x, y))
    exact houter.trans hinner
  have havgPoint : Probability.avg (fun x => Probability.avg (fun y => |mixedCentered H x y|)) ≤
      Probability.avg (fun x => Probability.avg (fun y =>
        |H (x, y)| + |rowMean x| + |columnMean y| + |totalMean|)) := by
    apply Probability.avg_le_avg
    intro x
    apply Probability.avg_le_avg
    exact hpoint x
  have hrhs : Probability.avg (fun x => Probability.avg (fun y =>
      |H (x, y)| + |rowMean x| + |columnMean y| + |totalMean|)) =
      L + Probability.avg (fun x => |rowMean x|) + Probability.avg (fun y => |columnMean y|) +
        |totalMean| := by
    rw [show (fun x => Probability.avg (fun y =>
        |H (x, y)| + |rowMean x| + |columnMean y| + |totalMean|)) =
      fun x => Probability.avg (fun y => |H (x, y)|) + |rowMean x| +
        Probability.avg (fun y => |columnMean y|) + |totalMean| by
      funext x
      rw [Probability.avg_add, Probability.avg_add, Probability.avg_add, Probability.avg_const, Probability.avg_const]]
    rw [Probability.avg_add, Probability.avg_add, Probability.avg_add, Probability.avg_const, Probability.avg_const]
  rw [hrhs] at havgPoint
  nlinarith

/-- A small `L²` error from a sign controls the failure of `(F+S)²=1`. -/
theorem avg_abs_additiveSquare_sub_one_le_three
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign) (d : ℝ)
    (hd : 0 ≤ d) (hdOne : d ≤ 1)
    (herror : Probability.avg (fun pair : X × Y =>
      ((Z pair : ℝ) - F pair.1 - S pair.2) ^ 2) ≤ d ^ 2) :
    Probability.avg (fun x => Probability.avg (fun y => |(F x + S y) ^ 2 - 1|)) ≤ 3 * d := by
  let error : X × Y → ℝ := fun pair => (Z pair : ℝ) - F pair.1 - S pair.2
  have habsError : Probability.avg (fun pair : X × Y => |error pair|) ≤ d := by
    apply le_trans (Probability.avg_abs_le_sqrt_avg_sq_finite error)
    calc
      Real.sqrt (Probability.avg (fun pair : X × Y => error pair ^ 2)) ≤ Real.sqrt (d ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact herror
      _ = d := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hd]
  have hpoint : ∀ pair : X × Y,
      |(F pair.1 + S pair.2) ^ 2 - 1| ≤ error pair ^ 2 + 2 * |error pair| := by
    intro pair
    let z : ℝ := Z pair
    let R : ℝ := F pair.1 + S pair.2
    have hzsq : z ^ 2 = 1 := by
      dsimp [z]
      rcases (Z pair).2 with hneg | hone
      · rw [hneg]
        norm_num
      · rw [hone]
        norm_num
    have herr : error pair = z - R := by
      dsimp [error, z, R]
      ring
    rw [show R ^ 2 - 1 = error pair ^ 2 - 2 * z * error pair by
      rw [herr]
      nlinarith]
    apply le_trans (abs_sub _ _)
    rw [abs_mul, abs_mul, Sign.abs_coe]
    rw [abs_of_nonneg (sq_nonneg (error pair))]
    norm_num
  have hproduct : Probability.avg (fun pair : X × Y =>
      |(F pair.1 + S pair.2) ^ 2 - 1|) ≤ 3 * d := by
    apply le_trans (Probability.avg_le_avg hpoint)
    rw [show (fun pair : X × Y => error pair ^ 2 + 2 * |error pair|) =
        fun pair => error pair ^ 2 + 2 * |error pair| by rfl]
    rw [Probability.avg_add, Probability.avg_mul_left]
    have hdSq : d ^ 2 ≤ d := by nlinarith
    nlinarith
  rw [← Probability.avg_prod_eq_avg_avg]
  exact hproduct

/-- The two centered summands have product of `L¹` norms at most `6d`. -/
theorem avg_abs_centered_mul_le_six
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign) (d : ℝ)
    (hd : 0 ≤ d) (hdOne : d ≤ 1)
    (herror : Probability.avg (fun pair : X × Y =>
      ((Z pair : ℝ) - F pair.1 - S pair.2) ^ 2) ≤ d ^ 2) :
    Probability.avg (fun x => |F x - Probability.avg F|) *
      Probability.avg (fun y => |S y - Probability.avg S|) ≤ 6 * d := by
  let H : X × Y → ℝ := fun pair => (F pair.1 + S pair.2) ^ 2 - 1
  have hH := avg_abs_additiveSquare_sub_one_le_three F S Z d hd hdOne herror
  have hmixed := avg_abs_mixedCentered_le_four H
  have hmixedBound : Probability.avg (fun x => Probability.avg (fun y => |mixedCentered H x y|)) ≤
      12 * d := by
    apply hmixed.trans
    dsimp [H]
    nlinarith
  have hmixedEq : Probability.avg (fun x => Probability.avg (fun y => |mixedCentered H x y|)) =
      2 * Probability.avg (fun x => |F x - Probability.avg F|) *
        Probability.avg (fun y => |S y - Probability.avg S|) := by
    rw [show (fun x => Probability.avg (fun y => |mixedCentered H x y|)) =
        fun x => 2 * |F x - Probability.avg F| *
          Probability.avg (fun y => |S y - Probability.avg S|) by
      funext x
      rw [show (fun y => |mixedCentered H x y|) =
          fun y => 2 * |F x - Probability.avg F| * |S y - Probability.avg S| by
        funext y
        dsimp [H]
        rw [mixedCentered_additiveSquare]
        rw [abs_mul, abs_mul]
        norm_num]
      rw [Probability.avg_mul_left]]
    rw [show (fun x => 2 * |F x - Probability.avg F| *
        Probability.avg (fun y => |S y - Probability.avg S|)) =
      fun x => (2 * Probability.avg (fun y => |S y - Probability.avg S|)) *
        |F x - Probability.avg F| by
      funext x
      ring]
    rw [Probability.avg_mul_left]
    ring
  rw [hmixedEq] at hmixedBound
  nlinarith

/-- One centered summand has `L¹` norm at most `√(6d)`. -/
theorem avg_abs_centered_dichotomy
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign) (d : ℝ)
    (hd : 0 ≤ d) (hdOne : d ≤ 1)
    (herror : Probability.avg (fun pair : X × Y =>
      ((Z pair : ℝ) - F pair.1 - S pair.2) ^ 2) ≤ d ^ 2) :
    Probability.avg (fun x => |F x - Probability.avg F|) ≤ Real.sqrt (6 * d) ∨
      Probability.avg (fun y => |S y - Probability.avg S|) ≤ Real.sqrt (6 * d) := by
  have hproduct := avg_abs_centered_mul_le_six F S Z d hd hdOne herror
  have hFnonneg : 0 ≤ Probability.avg (fun x => |F x - Probability.avg F|) :=
    Probability.avg_nonneg fun x => abs_nonneg _
  have hSnonneg : 0 ≤ Probability.avg (fun y => |S y - Probability.avg S|) :=
    Probability.avg_nonneg fun y => abs_nonneg _
  have hsqrt : Real.sqrt (6 * d) ^ 2 = 6 * d := Real.sq_sqrt (by positivity)
  by_contra hnone
  push Not at hnone
  have hsqrtNonneg : 0 ≤ Real.sqrt (6 * d) := Real.sqrt_nonneg _
  have hpositive := mul_pos
    (sub_pos.mpr hnone.1) (sub_pos.mpr hnone.2)
  have hleft := mul_nonneg hsqrtNonneg (sub_nonneg.mpr hnone.1.le)
  have hright := mul_nonneg hsqrtNonneg (sub_nonneg.mpr hnone.2.le)
  nlinarith

/-- Rounds a real number to a sign: `1` if it is nonnegative, `-1` otherwise. -/
def roundSign (r : ℝ) : Sign :=
  if 0 ≤ r then ⟨1, Or.inr rfl⟩ else ⟨-1, Or.inl rfl⟩

/-- `roundSign r` is a sign closest to `r` in squared distance. -/
theorem sq_sub_roundSign_le_sq_sub_sign (z : Sign) (r : ℝ) :
    (((roundSign r : Sign) : ℝ) - r) ^ 2 ≤ ((z : ℝ) - r) ^ 2 := by
  rcases z.2 with hz | hz
  · by_cases hr : 0 ≤ r
    · simp [roundSign, hr, hz]
      nlinarith
    · simp [roundSign, hr, hz]
  · by_cases hr : 0 ≤ r
    · simp [roundSign, hr, hz]
    · have hr' : r < 0 := lt_of_not_ge hr
      simp [roundSign, hr, hz]
      nlinarith

/-- Disagreement with the rounded sign costs at least one in absolute error. -/
theorem one_le_abs_sub_roundSign_of_ne (z : Sign) (r : ℝ)
    (hne : z ≠ roundSign r) :
    1 ≤ |(z : ℝ) - r| := by
  by_cases hr : 0 ≤ r
  · have hz : (z : ℝ) = -1 := by
      rcases z.2 with hz | hz
      · exact hz
      · exfalso
        apply hne
        apply Subtype.ext
        simp [roundSign, hr, hz]
    rw [hz]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hr' : r < 0 := lt_of_not_ge hr
    have hz : (z : ℝ) = 1 := by
      rcases z.2 with hz | hz
      · exfalso
        apply hne
        apply Subtype.ext
        simp [roundSign, hr, hz]
      · exact hz
    rw [hz]
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The mean absolute approximation error is at most its `L²` error parameter. -/
theorem avg_abs_twoSet_error_le
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign) (d : ℝ) (hd : 0 ≤ d)
    (herror : Probability.avg (fun pair : X × Y =>
      ((Z pair : ℝ) - F pair.1 - S pair.2) ^ 2) ≤ d ^ 2) :
    Probability.avg (fun pair : X × Y => |(Z pair : ℝ) - F pair.1 - S pair.2|) ≤ d := by
  apply le_trans (Probability.avg_abs_le_sqrt_avg_sq_finite
    (fun pair : X × Y => (Z pair : ℝ) - F pair.1 - S pair.2))
  calc
    Real.sqrt (Probability.avg (fun pair : X × Y =>
      ((Z pair : ℝ) - F pair.1 - S pair.2) ^ 2)) ≤ Real.sqrt (d ^ 2) := by
      exact Real.sqrt_le_sqrt herror
    _ = d := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hd]

/-- Rounding the `X`-summand succeeds when the centered `Y`-summand is small. -/
theorem hammingDistance_roundFirst_le
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign) (d r : ℝ) (hd : 0 ≤ d)
    (herror : Probability.avg (fun pair : X × Y =>
      ((Z pair : ℝ) - F pair.1 - S pair.2) ^ 2) ≤ d ^ 2)
    (hcenter : Probability.avg (fun y => |S y - Probability.avg S|) ≤ r) :
    hammingDistance Z (fun pair => roundSign (F pair.1 + Probability.avg S)) ≤ d + r := by
  have habsError := avg_abs_twoSet_error_le F S Z d hd herror
  have hindicator : ∀ pair : X × Y,
      (if Z pair = roundSign (F pair.1 + Probability.avg S) then 0 else (1 : ℝ)) ≤
        |(Z pair : ℝ) - (F pair.1 + Probability.avg S)| := by
    intro pair
    by_cases hsame : Z pair = roundSign (F pair.1 + Probability.avg S)
    · rw [ite_eq_left hsame]
      positivity
    · rw [ite_eq_right hsame]
      exact one_le_abs_sub_roundSign_of_ne _ _ hsame
  have htriangle : ∀ pair : X × Y,
      |(Z pair : ℝ) - (F pair.1 + Probability.avg S)| ≤
        |(Z pair : ℝ) - F pair.1 - S pair.2| + |S pair.2 - Probability.avg S| := by
    intro pair
    rw [show (Z pair : ℝ) - (F pair.1 + Probability.avg S) =
        ((Z pair : ℝ) - F pair.1 - S pair.2) + (S pair.2 - Probability.avg S) by ring]
    exact abs_add_le _ _
  have hsecond : Probability.avg (fun pair : X × Y => |S pair.2 - Probability.avg S|) =
      Probability.avg (fun y => |S y - Probability.avg S|) := by
    calc
      Probability.avg (fun pair : X × Y => |S pair.2 - Probability.avg S|) =
          Probability.avg (fun _x : X => Probability.avg (fun y : Y => |S y - Probability.avg S|)) := by
        exact Probability.avg_prod_eq_avg_avg (fun (_x : X) (y : Y) => |S y - Probability.avg S|)
      _ = Probability.avg (fun y => |S y - Probability.avg S|) := Probability.avg_const _
  unfold hammingDistance
  apply le_trans (Probability.avg_le_avg hindicator)
  apply le_trans (Probability.avg_le_avg htriangle)
  rw [Probability.avg_add, hsecond]
  nlinarith

/-- Rounding the `Y`-summand succeeds when the centered `X`-summand is small. -/
theorem hammingDistance_roundSecond_le
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign) (d r : ℝ) (hd : 0 ≤ d)
    (herror : Probability.avg (fun pair : X × Y =>
      ((Z pair : ℝ) - F pair.1 - S pair.2) ^ 2) ≤ d ^ 2)
    (hcenter : Probability.avg (fun x => |F x - Probability.avg F|) ≤ r) :
    hammingDistance Z (fun pair => roundSign (Probability.avg F + S pair.2)) ≤ d + r := by
  have habsError := avg_abs_twoSet_error_le F S Z d hd herror
  have hindicator : ∀ pair : X × Y,
      (if Z pair = roundSign (Probability.avg F + S pair.2) then 0 else (1 : ℝ)) ≤
        |(Z pair : ℝ) - (Probability.avg F + S pair.2)| := by
    intro pair
    by_cases hsame : Z pair = roundSign (Probability.avg F + S pair.2)
    · rw [ite_eq_left hsame]
      positivity
    · rw [ite_eq_right hsame]
      exact one_le_abs_sub_roundSign_of_ne _ _ hsame
  have htriangle : ∀ pair : X × Y,
      |(Z pair : ℝ) - (Probability.avg F + S pair.2)| ≤
        |(Z pair : ℝ) - F pair.1 - S pair.2| + |F pair.1 - Probability.avg F| := by
    intro pair
    rw [show (Z pair : ℝ) - (Probability.avg F + S pair.2) =
        ((Z pair : ℝ) - F pair.1 - S pair.2) + (F pair.1 - Probability.avg F) by ring]
    exact abs_add_le _ _
  have hsecond : Probability.avg (fun pair : X × Y => |F pair.1 - Probability.avg F|) =
      Probability.avg (fun x => |F x - Probability.avg F|) := by
    calc
      Probability.avg (fun pair : X × Y => |F pair.1 - Probability.avg F|) =
          Probability.avg (fun x : X => Probability.avg (fun _y : Y => |F x - Probability.avg F|)) := by
        exact Probability.avg_prod_eq_avg_avg (fun (x : X) (_y : Y) => |F x - Probability.avg F|)
      _ = Probability.avg (fun x => |F x - Probability.avg F|) := by
        apply Probability.avg_eq_of_const
        intro x
        rw [Probability.avg_const]
  unfold hammingDistance
  apply le_trans (Probability.avg_le_avg hindicator)
  apply le_trans (Probability.avg_le_avg htriangle)
  rw [Probability.avg_add, hsecond]
  nlinarith

/-- Stable two-set lemma (Phase K). If `0 ≤ d ≤ 1` and `E[(Z - F(x) - S(y))²] ≤ d²` for a sign
function `Z` on `X × Y`, then `Z` is within Hamming distance `d + √(6d)` of a sign function of
`x` alone or of `y` alone. -/
theorem stable_twoSet
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (F : X → ℝ) (S : Y → ℝ) (Z : X × Y → Sign) (d : ℝ)
    (hd : 0 ≤ d) (hdOne : d ≤ 1)
    (herror : Probability.avg (fun pair : X × Y =>
      ((Z pair : ℝ) - F pair.1 - S pair.2) ^ 2) ≤ d ^ 2) :
    (∃ h : X → Sign,
      hammingDistance Z (fun pair => h pair.1) ≤ d + Real.sqrt (6 * d)) ∨
      ∃ h : Y → Sign,
        hammingDistance Z (fun pair => h pair.2) ≤ d + Real.sqrt (6 * d) := by
  rcases avg_abs_centered_dichotomy F S Z d hd hdOne herror with hF | hS
  · right
    refine ⟨fun y => roundSign (Probability.avg F + S y), ?_⟩
    exact hammingDistance_roundSecond_le F S Z d (Real.sqrt (6 * d)) hd herror hF
  · left
    refine ⟨fun x => roundSign (F x + Probability.avg S), ?_⟩
    exact hammingDistance_roundFirst_le F S Z d (Real.sqrt (6 * d)) hd herror hS

end
end Grassmann.BilinearForms
