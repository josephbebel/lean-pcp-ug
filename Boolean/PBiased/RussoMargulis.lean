import Boolean.Cube.Functions
import Boolean.Cube.Character
import Probability.Average.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# The finite Russo–Margulis identity on the p-biased cube

The Russo–Margulis identity from the appendix of Khot–Minzer–Safra (KMS), *On Independent Sets,
2-to-2 Games and Grassmann Graphs*: the derivative in `q` of the `q`-biased weight of a monotone
family is its average sensitivity (`russoMargulis`). Consequences: the biased weight of a
monotone family is monotone in `q` (`monotoneOn_biasedFamilyWeight`), and for a finite collection
of monotone families some `q ∈ (p, p + δ)` has average sensitivity at most `1/δ` on average
(`claim_as`), so that at least half of the families have average sensitivity at most `2/δ`
(`exists_large_lowSensitivity_set`).

The paper states the identity for families of subsets of a finite set. We use the Boolean-cube
presentation `Fin n → Bool`, so that a family is a finite set of cube points and
`Boolean.MultilinearPoly.cubeWeight` is the paper's biased product weight.
-/

open scoped BigOperators
open BigOperators Finset

namespace Boolean
namespace RussoMargulis

/-- Flipping coordinate `i`, as an involutive equivalence of the cube. -/
def flipEquiv {n : ℕ} (i : Fin n) : (Boolean.BooleanCube n) ≃ (Boolean.BooleanCube n) where
  toFun := Boolean.flipCoord i
  invFun := Boolean.flipCoord i
  left_inv x := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [Boolean.flipCoord]
    · simp [Boolean.flipCoord, Function.update_of_ne hji]
  right_inv x := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [Boolean.flipCoord]
    · simp [Boolean.flipCoord, Function.update_of_ne hji]

/-- The `q`-biased weight `∏_{j ≠ i} q^{x_j} (1-q)^{1-x_j}` of `x` on the coordinates other than
`i`. -/
def tailWeight (n : ℕ) (q : ℝ) (i : Fin n) (x : Boolean.BooleanCube n) : ℝ :=
  ∏ j ∈ (Finset.univ.erase i), if x j then q else 1 - q

/-- The sign `+1` if `x i` is true and `-1` otherwise; it is the derivative in `q` of the
weight of coordinate `i`. -/
def coordSign {n : ℕ} (x : Boolean.BooleanCube n) (i : Fin n) : ℝ :=
  if x i then 1 else -1

/-- The `{0,1}`-valued indicator function of a family `F`. -/
def familyIndicator {n : ℕ} (F : Finset (Boolean.BooleanCube n))
    (x : Boolean.BooleanCube n) : ℝ :=
  if x ∈ F then 1 else 0

/-- Exactly one of `x` and `y` lies in `F`. -/
def exactlyOneMembership {n : ℕ} (F : Finset (Boolean.BooleanCube n))
    (x y : Boolean.BooleanCube n) : Prop :=
  (x ∈ F ∧ y ∉ F) ∨ (x ∉ F ∧ y ∈ F)

/-- `F` is monotone (an up-set): `x ∈ F` and `x ≤ y` coordinatewise imply `y ∈ F`. -/
def monotoneFamily {n : ℕ} (F : Finset (Boolean.BooleanCube n)) : Prop :=
  ∀ ⦃x y : Boolean.BooleanCube n⦄, x ∈ F → x ≤ y → y ∈ F

/-- The `q`-biased weight `μ_q(F) = ∑_{x ∈ F} q^{|x|} (1-q)^{n-|x|}` of a family `F`. -/

noncomputable def biasedFamilyWeight (n : ℕ) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) : ℝ :=
  ∑ x : Boolean.BooleanCube n,
    familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n q x

open Classical in
/-- The `q`-biased influence of coordinate `i` on `F`: the `q`-biased measure of the points `x`
such that exactly one of `x` and its flip in coordinate `i` lies in `F`. -/
noncomputable def coordinateInfluence (n : ℕ) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) (i : Fin n) : ℝ :=
  ∑ x : Boolean.BooleanCube n,
    if exactlyOneMembership F x (Boolean.flipCoord i x) then
      Boolean.MultilinearPoly.cubeWeight n q x
    else 0

/-- The `q`-biased average sensitivity (total influence) `∑ᵢ Inf_i(F)` of `F`. -/
noncomputable def averageSensitivity (n : ℕ) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) : ℝ :=
  ∑ i : Fin n, coordinateInfluence n q F i

open Classical in
/-- Every point of the biased cube has at least the product of the two
    one-coordinate masses to the power of the dimension. -/
lemma cubeWeight_ge_probProduct_pow
    (m : ℕ) (q : ℝ) (x : Fin m → Bool)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q * (1 - q)) ^ m ≤
      Boolean.MultilinearPoly.cubeWeight m q x := by
  unfold Boolean.MultilinearPoly.cubeWeight
  have hfactor : ∀ i : Fin m,
      q * (1 - q) ≤ if x i then q else 1 - q := by
    intro i
    cases hxi : x i with
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        nlinarith [sq_nonneg (1 - q), hq0, hq1]
    | true =>
        simp only [ite_true]
        nlinarith [sq_nonneg q, hq0, hq1]
  calc
    (q * (1 - q)) ^ m =
        ∏ _ : Fin m, q * (1 - q) := by
          simp [Fintype.card_fin]
    _ ≤ ∏ i : Fin m, if x i then q else 1 - q := by
      exact Finset.prod_le_prod₀
        (fun i _ => mul_nonneg hq0 (sub_nonneg.mpr hq1))
        (fun i _ => hfactor i)
    _ = Boolean.MultilinearPoly.cubeWeight m q x := rfl

open Classical in
/-- A fiber where membership changes in coordinate `i` contributes its full
    point weight to the corresponding coordinate influence. -/
lemma cubeWeight_le_coordinateInfluence_of_exactlyOne
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (i : Fin n) (x : Boolean.BooleanCube n)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : exactlyOneMembership F x (Boolean.flipCoord i x)) :
    Boolean.MultilinearPoly.cubeWeight n q x ≤
      coordinateInfluence n q F i := by
  unfold coordinateInfluence
  have hle :
      (if exactlyOneMembership F x (Boolean.flipCoord i x) then
          Boolean.MultilinearPoly.cubeWeight n q x
        else 0) ≤
        ∑ y : Boolean.BooleanCube n,
          if exactlyOneMembership F y (Boolean.flipCoord i y) then
            Boolean.MultilinearPoly.cubeWeight n q y
          else 0 := by
    refine Finset.single_le_sum
      (s := (Finset.univ : Finset (Boolean.BooleanCube n)))
      (f := fun y : Boolean.BooleanCube n =>
        if exactlyOneMembership F y (Boolean.flipCoord i y) then
          Boolean.MultilinearPoly.cubeWeight n q y
        else 0) ?_ (Finset.mem_univ x)
    intro y _
    by_cases hy : exactlyOneMembership F y (Boolean.flipCoord i y)
    · simp [hy, Boolean.MultilinearPoly.cubeWeight_nonneg n hq0 hq1 y]
    · simp [hy]
  simpa [h] using hle

lemma flipCoord_involutive {n : ℕ} (i : Fin n) (x : Boolean.BooleanCube n) :
    Boolean.flipCoord i (Boolean.flipCoord i x) = x := by
  exact (flipEquiv i).left_inv x

lemma coordSign_flip {n : ℕ} (i : Fin n) (x : Boolean.BooleanCube n) :
    coordSign (Boolean.flipCoord i x) i = -coordSign x i := by
  cases hx : x i <;> simp [coordSign, Boolean.flipCoord, hx]

lemma tailWeight_flip (n : ℕ) (q : ℝ) (i : Fin n) (x : Boolean.BooleanCube n) :
    tailWeight n q i (Boolean.flipCoord i x) = tailWeight n q i x := by
  unfold tailWeight
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by
    simpa using (Finset.mem_erase.mp hj).1
  simp [Boolean.flipCoord, Function.update_of_ne hji]

lemma cubeWeight_eq_coord_mul_tail (n : ℕ) (q : ℝ) (i : Fin n)
    (x : Boolean.BooleanCube n) :
    Boolean.MultilinearPoly.cubeWeight n q x =
      (if x i then q else 1 - q) * tailWeight n q i x := by
  unfold Boolean.MultilinearPoly.cubeWeight tailWeight
  symm
  exact Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun j => if x j then q else 1 - q) (Finset.mem_univ i)

lemma cubeWeight_flip_eq_coord_mul_tail (n : ℕ) (q : ℝ) (i : Fin n)
    (x : Boolean.BooleanCube n) :
    Boolean.MultilinearPoly.cubeWeight n q (Boolean.flipCoord i x) =
      (if !x i then q else 1 - q) * tailWeight n q i x := by
  rw [cubeWeight_eq_coord_mul_tail]
  rw [tailWeight_flip]
  simp [Boolean.flipCoord]

lemma cubeWeight_flip_add (n : ℕ) (q : ℝ) (i : Fin n) (x : Boolean.BooleanCube n) :
    Boolean.MultilinearPoly.cubeWeight n q x +
        Boolean.MultilinearPoly.cubeWeight n q (Boolean.flipCoord i x) =
      tailWeight n q i x := by
  rw [cubeWeight_eq_coord_mul_tail, cubeWeight_flip_eq_coord_mul_tail]
  cases hx : x i <;> simp
  <;> ring

open Classical in
lemma signed_difference_eq_exactlyOne {n : ℕ}
    (F : Finset (Boolean.BooleanCube n)) (i : Fin n) (x : Boolean.BooleanCube n)
    (hmono : monotoneFamily F) :
    (familyIndicator F x - familyIndicator F (Boolean.flipCoord i x)) *
        coordSign x i =
      if exactlyOneMembership F x (Boolean.flipCoord i x) then (1 : ℝ) else 0 := by
  by_cases hxi : x i
  · have hlow_high : Boolean.flipCoord i x ≤ x := by
      intro j
      by_cases hji : j = i
      · subst j
        simp [Boolean.flipCoord, hxi]
      · simp [Boolean.flipCoord, Function.update_of_ne hji]
    by_cases hxF : x ∈ F
    · by_cases hflipF : Boolean.flipCoord i x ∈ F
      · simp [familyIndicator, coordSign, exactlyOneMembership, hxF, hflipF, hxi]
      · simp [familyIndicator, coordSign, exactlyOneMembership, hxF, hflipF, hxi]
    · have hflipF : Boolean.flipCoord i x ∉ F := by
        intro hmem
        exact hxF (hmono hmem hlow_high)
      simp [familyIndicator, coordSign, exactlyOneMembership, hxF, hflipF, hxi]
  · have low_high : x ≤ Boolean.flipCoord i x := by
      intro j
      by_cases hji : j = i
      · subst j
        simp [Boolean.flipCoord, hxi]
      · simp [Boolean.flipCoord, Function.update_of_ne hji]
    by_cases hxF : x ∈ F
    · have hflipF : Boolean.flipCoord i x ∈ F := hmono hxF low_high
      simp [familyIndicator, coordSign, exactlyOneMembership, hxF, hflipF, hxi]
    · by_cases hflipF : Boolean.flipCoord i x ∈ F
      · simp [familyIndicator, coordSign, exactlyOneMembership, hxF, hflipF, hxi]
      · simp [familyIndicator, coordSign, exactlyOneMembership, hxF, hflipF, hxi]

open Classical in
lemma sum_indicator_sign_tail_eq_signed_difference {n : ℕ}
    (F : Finset (Boolean.BooleanCube n)) (q : ℝ) (i : Fin n) :
    (∑ x : Boolean.BooleanCube n,
      familyIndicator F x * coordSign x i * tailWeight n q i x) =
    ∑ x : Boolean.BooleanCube n,
      (familyIndicator F x - familyIndicator F (Boolean.flipCoord i x)) *
        coordSign x i * Boolean.MultilinearPoly.cubeWeight n q x := by
  have hchange :
      (∑ x : Boolean.BooleanCube n,
        familyIndicator F x * coordSign x i *
          Boolean.MultilinearPoly.cubeWeight n q (Boolean.flipCoord i x)) =
      ∑ x : Boolean.BooleanCube n,
        familyIndicator F (Boolean.flipCoord i x) * (-coordSign x i) *
          Boolean.MultilinearPoly.cubeWeight n q x := by
    refine Fintype.sum_equiv (flipEquiv i)
      (fun x : Boolean.BooleanCube n =>
        familyIndicator F x * coordSign x i *
          Boolean.MultilinearPoly.cubeWeight n q (Boolean.flipCoord i x))
      (fun x : Boolean.BooleanCube n =>
        familyIndicator F (Boolean.flipCoord i x) * (-coordSign x i) *
          Boolean.MultilinearPoly.cubeWeight n q x) ?_
    intro x
    change familyIndicator F x * coordSign x i *
        Boolean.MultilinearPoly.cubeWeight n q (Boolean.flipCoord i x) =
      familyIndicator F (Boolean.flipCoord i (Boolean.flipCoord i x)) *
        (-coordSign (Boolean.flipCoord i x) i) *
        Boolean.MultilinearPoly.cubeWeight n q (Boolean.flipCoord i x)
    rw [flipCoord_involutive, coordSign_flip]
    ring
  calc
    (∑ x : Boolean.BooleanCube n,
        familyIndicator F x * coordSign x i * tailWeight n q i x) =
      ∑ x : Boolean.BooleanCube n,
        familyIndicator F x * coordSign x i *
          (Boolean.MultilinearPoly.cubeWeight n q x +
            Boolean.MultilinearPoly.cubeWeight n q (Boolean.flipCoord i x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [cubeWeight_flip_add]
    _ = (∑ x : Boolean.BooleanCube n,
          familyIndicator F x * coordSign x i *
            Boolean.MultilinearPoly.cubeWeight n q x) +
        ∑ x : Boolean.BooleanCube n,
          familyIndicator F x * coordSign x i *
            Boolean.MultilinearPoly.cubeWeight n q (Boolean.flipCoord i x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (∑ x : Boolean.BooleanCube n,
          familyIndicator F x * coordSign x i *
            Boolean.MultilinearPoly.cubeWeight n q x) +
        ∑ x : Boolean.BooleanCube n,
          familyIndicator F (Boolean.flipCoord i x) * (-coordSign x i) *
            Boolean.MultilinearPoly.cubeWeight n q x := by
      rw [hchange]
    _ = ∑ x : Boolean.BooleanCube n,
          (familyIndicator F x - familyIndicator F (Boolean.flipCoord i x)) *
            coordSign x i * Boolean.MultilinearPoly.cubeWeight n q x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring

lemma hasDerivAt_cubeWeight (n : ℕ) (q : ℝ) (x : Boolean.BooleanCube n) :
    HasDerivAt (fun y : ℝ => Boolean.MultilinearPoly.cubeWeight n y x)
      (∑ i : Fin n, coordSign x i * tailWeight n q i x) q := by
  have hfactor :
      ∀ i : Fin n, HasDerivAt (fun y : ℝ => if x i then y else 1 - y)
        (coordSign x i) q := by
    intro i
    by_cases hx : x i
    · simpa [coordSign, hx] using (hasDerivAt_id' q)
    · simpa [coordSign, hx] using
        (HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' q))
  have hprod := HasDerivAt.finsetProd
    (u := (Finset.univ : Finset (Fin n)))
    (f := fun (i : Fin n) (y : ℝ) => if x i then y else 1 - y)
    (f' := fun i : Fin n => coordSign x i)
    (x := q) (fun i _ => hfactor i)
  have hfun :
      (fun y : ℝ => Boolean.MultilinearPoly.cubeWeight n y x) =
        (∏ i : Fin n, fun y : ℝ => if x i then y else 1 - y) := by
    funext y
    simp [Boolean.MultilinearPoly.cubeWeight, Finset.prod_apply]
  rw [hfun]
  simpa [tailWeight, smul_eq_mul, mul_comm] using hprod

lemma hasDerivAt_biasedFamilyWeight_raw
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n)) :
    HasDerivAt (fun y : ℝ => biasedFamilyWeight n y F)
      (∑ i : Fin n, ∑ x : Boolean.BooleanCube n,
        familyIndicator F x * coordSign x i * tailWeight n q i x) q := by
  have hsum :
      HasDerivAt
        (fun y : ℝ => ∑ x : Boolean.BooleanCube n,
          familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n y x)
        (∑ x : Boolean.BooleanCube n,
          familyIndicator F x *
            (∑ i : Fin n, coordSign x i * tailWeight n q i x)) q := by
    have hterm :
        ∀ x : Boolean.BooleanCube n,
          HasDerivAt
            (fun y : ℝ =>
              familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n y x)
            (familyIndicator F x *
              (∑ i : Fin n, coordSign x i * tailWeight n q i x)) q := by
      intro x
      exact (hasDerivAt_cubeWeight n q x).const_mul (familyIndicator F x)
    simpa using
      (HasDerivAt.fun_sum
        (u := (Finset.univ : Finset (Boolean.BooleanCube n)))
        (A := fun (x : Boolean.BooleanCube n) (y : ℝ) =>
          familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n y x)
        (A' := fun (x : Boolean.BooleanCube n) =>
          familyIndicator F x *
            (∑ i : Fin n, coordSign x i * tailWeight n q i x))
        (x := q) (fun x _ => hterm x))
  have hcomm :
      (∑ x : Boolean.BooleanCube n,
        familyIndicator F x *
          (∑ i : Fin n, coordSign x i * tailWeight n q i x)) =
      ∑ i : Fin n, ∑ x : Boolean.BooleanCube n,
        familyIndicator F x * coordSign x i * tailWeight n q i x := by
    calc
      _ = ∑ x : Boolean.BooleanCube n, ∑ i : Fin n,
          familyIndicator F x * (coordSign x i * tailWeight n q i x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro x _
        ring
  change HasDerivAt
    (fun y : ℝ => ∑ x : Boolean.BooleanCube n,
      familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n y x) _ q
  rw [← hcomm]
  exact hsum

open Classical in
lemma coordinateInfluence_eq_derivative_term
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n)) (i : Fin n)
    (hmono : monotoneFamily F) :
    (∑ x : Boolean.BooleanCube n,
      familyIndicator F x * coordSign x i * tailWeight n q i x) =
      coordinateInfluence n q F i := by
  rw [sum_indicator_sign_tail_eq_signed_difference]
  unfold coordinateInfluence
  apply Finset.sum_congr rfl
  intro x _
  rw [signed_difference_eq_exactlyOne F i x hmono]
  by_cases h : exactlyOneMembership F x (Boolean.flipCoord i x)
  · simp [h]
  · simp [h]

open Classical in
/-- **Russo–Margulis.** For a monotone family `F`, the derivative of its `q`-biased weight in
`q` is its average sensitivity. -/
theorem russoMargulis
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hmono : monotoneFamily F) :
    HasDerivAt (fun y : ℝ => biasedFamilyWeight n y F)
      (averageSensitivity n q F) q := by
  have hraw := hasDerivAt_biasedFamilyWeight_raw n q F
  have hcoords :
      (∑ i : Fin n, ∑ x : Boolean.BooleanCube n,
        familyIndicator F x * coordSign x i * tailWeight n q i x) =
      averageSensitivity n q F := by
    unfold averageSensitivity
    apply Finset.sum_congr rfl
    intro i _
    exact coordinateInfluence_eq_derivative_term n q F i hmono
  rw [hcoords] at hraw
  exact hraw

open Classical in
lemma biasedFamilyWeight_mem_Icc
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    biasedFamilyWeight n q F ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold biasedFamilyWeight
    apply Finset.sum_nonneg
    intro x _
    by_cases h : x ∈ F
    · simp only [familyIndicator, ite_eq_left h]
      simpa using (Boolean.MultilinearPoly.cubeWeight_nonneg n hq0 hq1 x)
    · simp [familyIndicator, h]
  · unfold biasedFamilyWeight
    have hterm :
        ∀ x : Boolean.BooleanCube n,
          familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n q x
            ≤ Boolean.MultilinearPoly.cubeWeight n q x := by
      intro x
      by_cases h : x ∈ F
      · simp [familyIndicator, h]
      · simp [familyIndicator, h,
          Boolean.MultilinearPoly.cubeWeight_nonneg n hq0 hq1 x]
    calc
      ∑ x : Boolean.BooleanCube n,
          familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n q x
          ≤ ∑ x : Boolean.BooleanCube n,
              Boolean.MultilinearPoly.cubeWeight n q x :=
        Finset.sum_le_sum (fun x _ => hterm x)
      _ = 1 := Boolean.MultilinearPoly.sum_cubeWeight_eq_one n q

lemma hasDerivAt_cloudAverage
    {α : Type*} [Fintype α]
    (n : ℕ) (q : ℝ)
    (F : α → Finset (Boolean.BooleanCube n))
    (hmono : ∀ x, monotoneFamily (F x)) :
    HasDerivAt
      (fun y : ℝ => Probability.avg (fun x => biasedFamilyWeight n y (F x)))
      (Probability.avg (fun x => averageSensitivity n q (F x))) q := by
  have hsum :
      HasDerivAt
        (fun y : ℝ => ∑ x : α, biasedFamilyWeight n y (F x))
        (∑ x : α, averageSensitivity n q (F x)) q := by
    simpa using
      (HasDerivAt.fun_sum
        (u := (Finset.univ : Finset α))
        (A := fun (x : α) (y : ℝ) => biasedFamilyWeight n y (F x))
        (A' := fun x : α => averageSensitivity n q (F x))
        (x := q)
        (fun x _ => russoMargulis n q (F x) (hmono x)))
  have hdiv := hsum.div_const (Fintype.card α : ℝ)
  simpa [Probability.avg] using hdiv

open Classical in
/-- For a finite nonempty collection of monotone families `F x` and `0 ≤ p`, `p + δ ≤ 1`, `0 < δ`,
some `q ∈ (p, p + δ)` has average (over `x`) `q`-biased average sensitivity at most `1/δ`. This
is the mean value theorem applied to the average biased weight, which lies in `[0, 1]`. -/
theorem claim_as
    {α : Type*} [Fintype α] [Nonempty α]
    (n : ℕ) (p δ : ℝ)
    (F : α → Finset (Boolean.BooleanCube n))
    (hmono : ∀ x, monotoneFamily (F x))
    (hδ : 0 < δ) (hp : 0 ≤ p) (hpδ : p + δ ≤ 1) :
    ∃ q ∈ Set.Ioo p (p + δ),
      Probability.avg (fun x => averageSensitivity n q (F x)) ≤ 1 / δ := by
  let G : ℝ → ℝ := fun q =>
    Probability.avg (fun x => biasedFamilyWeight n q (F x))
  let G' : ℝ → ℝ := fun q =>
    Probability.avg (fun x => averageSensitivity n q (F x))
  have hG : ∀ q : ℝ, HasDerivAt G (G' q) q := by
    intro q
    exact hasDerivAt_cloudAverage n q F hmono
  have hGdiff : Differentiable ℝ G := by
    intro q
    exact (hG q).differentiableAt
  have hmv :=
    exists_hasDerivAt_eq_slope G G' (a := p) (b := p + δ) (by linarith)
      hGdiff.continuous.continuousOn
      (fun q _ => hG q)
  obtain ⟨q, hq, hqderiv⟩ := hmv
  refine ⟨q, hq, ?_⟩
  have hleft : 0 ≤ G p := by
    change 0 ≤ Probability.avg (fun x => biasedFamilyWeight n p (F x))
    apply Probability.avg_nonneg
    intro x
    exact (biasedFamilyWeight_mem_Icc n p (F x) hp
      (by linarith)).1
  have hright' :
      Probability.avg (fun x => biasedFamilyWeight n (p + δ) (F x)) ≤
        Probability.avg (fun _ : α => (1 : ℝ)) := by
    apply Probability.avg_le_avg
    intro x
    exact (biasedFamilyWeight_mem_Icc n (p + δ) (F x)
      (by linarith) hpδ).2
  have hright : G (p + δ) ≤ 1 := by
    simpa [G, Probability.avg_const] using hright'
  have hnum : G (p + δ) - G p ≤ 1 := by
    linarith
  have hquot : (G (p + δ) - G p) / ((p + δ) - p) ≤ 1 / δ := by
    have hdenom : (p + δ) - p = δ := by ring
    rw [hdenom]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hδ)
  change G' q ≤ 1 / δ
  rw [hqderiv]
  exact hquot

open Classical in
lemma coordinateInfluence_nonneg_of_mem_Icc
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n)) (i : Fin n)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ coordinateInfluence n q F i := by
  unfold coordinateInfluence
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact Boolean.MultilinearPoly.cubeWeight_nonneg n hq0 hq1 x
  · exact le_rfl

open Classical in
lemma averageSensitivity_nonneg_of_mem_Icc
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ averageSensitivity n q F := by
  unfold averageSensitivity
  apply Finset.sum_nonneg
  intro i _
  exact coordinateInfluence_nonneg_of_mem_Icc n q F i hq0 hq1

open Classical in
/-- Markov's inequality for average sensitivity: for `q ∈ [0, 1]` and `δ > 0`, if the average over
`x` of `as_q(F x)` is at most `1/δ`, then at least half of the `x` have `as_q(F x) ≤ 2/δ`. -/
theorem exists_large_lowSensitivity_set
    {α : Type*} [Fintype α] [Nonempty α]
    (n : ℕ) (q δ : ℝ)
    (F : α → Finset (Boolean.BooleanCube n))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 < δ)
    (havg :
      Probability.avg (fun x => averageSensitivity n q (F x)) ≤ 1 / δ) :
    ∃ X' : Finset α,
      (X'.card : ℝ) ≥ (Fintype.card α : ℝ) / 2 ∧
        ∀ x ∈ X', averageSensitivity n q (F x) ≤ 2 / δ := by
  let f : α → ℝ := fun x => averageSensitivity n q (F x)
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    change 0 ≤ averageSensitivity n q (F x)
    exact averageSensitivity_nonneg_of_mem_Icc n q (F x) hq0 hq1
  have havg' : Probability.avg f ≤ 1 / δ := by
    simpa [f] using havg
  have hcard_pos : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hsum : (∑ x : α, f x) ≤ (Fintype.card α : ℝ) / δ := by
    have h := (div_le_iff₀ hcard_pos).mp (show
      (∑ x : α, f x) / (Fintype.card α : ℝ) ≤ 1 / δ by
        simpa [Probability.avg] using havg')
    calc
      ∑ x : α, f x ≤ (1 / δ) * (Fintype.card α : ℝ) := h
      _ = (Fintype.card α : ℝ) / δ := by ring
  let good : Finset α := Finset.univ.filter (fun x => f x ≤ 2 / δ)
  have hgood_card : (good.card : ℝ) ≥ (Fintype.card α : ℝ) / 2 := by
    by_contra hnot
    have hgood_lt : (good.card : ℝ) < (Fintype.card α : ℝ) / 2 :=
      lt_of_not_ge hnot
    let bad : Finset α := Finset.univ.filter (fun x => ¬ f x ≤ 2 / δ)
    have hpartition : good.card + bad.card = Fintype.card α := by
      simpa [good, bad] using
        (Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset α))
          (fun x : α => f x ≤ 2 / δ))
    have hpartition_real :
        (good.card : ℝ) + (bad.card : ℝ) = (Fintype.card α : ℝ) := by
      exact_mod_cast hpartition
    have hbad_half : (Fintype.card α : ℝ) / 2 < (bad.card : ℝ) := by
      linarith
    have hbad_nonempty : bad.Nonempty := by
      by_contra hbad_empty
      have hbad_zero : bad.card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hbad_empty]
        simp
      rw [hbad_zero] at hbad_half
      linarith
    have hbad_lower_sum :
        (∑ x ∈ bad, (2 / δ : ℝ)) < ∑ x ∈ bad, f x := by
      obtain ⟨x, hx⟩ := hbad_nonempty
      apply Finset.sum_lt_sum
      · intro y hy
        exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hy).2)
      · exact ⟨x, hx, lt_of_not_ge (Finset.mem_filter.mp hx).2⟩
    have hbad_lower :
        (bad.card : ℝ) * (2 / δ) < ∑ x ∈ bad, f x := by
      calc
        (bad.card : ℝ) * (2 / δ) = ∑ x ∈ bad, (2 / δ : ℝ) := by
          simp [nsmul_eq_mul, mul_comm]
        _ < ∑ x ∈ bad, f x := hbad_lower_sum
    have hbad_le_total : (∑ x ∈ bad, f x) ≤ ∑ x : α, f x :=
      Finset.sum_le_univ_sum_of_nonneg (s := bad) hf
    have hbad_lt :
        ((2 : ℝ) * (bad.card : ℝ)) / δ <
          (Fintype.card α : ℝ) / δ := by
      calc
        ((2 : ℝ) * (bad.card : ℝ)) / δ =
            (bad.card : ℝ) * (2 / δ) := by ring
        _ < ∑ x ∈ bad, f x := hbad_lower
        _ ≤ ∑ x : α, f x := hbad_le_total
        _ ≤ (Fintype.card α : ℝ) / δ := hsum
    have hbad_strict_mul :
        (2 : ℝ) * (bad.card : ℝ) * δ <
          (Fintype.card α : ℝ) * δ :=
      (div_lt_div_iff₀ hδ hδ).mp hbad_lt
    have hbad_strict :
        (2 : ℝ) * (bad.card : ℝ) < (Fintype.card α : ℝ) :=
      lt_of_mul_lt_mul_right hbad_strict_mul (le_of_lt hδ)
    linarith
  refine ⟨good, hgood_card, ?_⟩
  intro x hx
  change f x ≤ 2 / δ
  exact (Finset.mem_filter.mp hx).2

open Classical in
/-- The `q`-biased weight of a monotone family is monotone in `q ∈ [0, 1]`. -/
theorem monotoneOn_biasedFamilyWeight
    (n : ℕ) (F : Finset (Boolean.BooleanCube n))
    (hmono : monotoneFamily F) :
    MonotoneOn (fun q : ℝ => biasedFamilyWeight n q F) (Set.Icc 0 1) := by
  have hdiff : Differentiable ℝ (fun q : ℝ => biasedFamilyWeight n q F) := by
    intro q
    exact (russoMargulis n q F hmono).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    hdiff.continuous.continuousOn hdiff.differentiableOn
  intro q hq
  have hq' : q ∈ Set.Ioo 0 1 := by
    simpa only [interior_Icc] using hq
  rw [(russoMargulis n q F hmono).deriv]
  exact averageSensitivity_nonneg_of_mem_Icc n q F
    (le_of_lt hq'.1) (le_of_lt hq'.2)

end RussoMargulis
end Boolean
