import Boolean.Fourier.Walsh
import Boolean.Hypercontractivity.LinearFourthMoment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Boolean.Cube

noncomputable section

open BigOperators
open Classical
open scoped symmDiff

/-! # Fourth moments of degree-two Rademacher polynomials

For a zero-constant multilinear polynomial `P = L + Q` of degree at most two in uniform random
signs, with linear part `L` and homogeneous quadratic part `Q`, this file proves
`E[P⁴] ≤ 15 (E[P²])²` (`avg_degreeTwoRademacher_fourth_le_fifteen_mul_secondMoment_sq`).

Global sign reversal kills the odd cross terms, so
`E[P⁴] = E[L⁴] + 6 E[L²Q²] + E[Q⁴]` (`avg_degreeTwoRademacher_fourth_eq`). The three terms are
bounded separately:

* `E[L⁴] ≤ 3 (∑ bᵢ²)²` (`avg_linearRademacher_fourth_le`);
* `E[L²Q²] ≤ 5 (∑ bᵢ²)(∑ aₑ²)`: expanding over even configurations of two vertices and two
  edges leaves a diagonal term and length-two paths, and the paths are bounded by
  `bᵀM²b ≤ 2 (∑ aₑ²)(∑ bᵢ²)` for the symmetric zero-diagonal coefficient matrix `M`;
* `E[Q⁴] ≤ 15 (∑ aₑ²)²`: the even edge quadruples are either paired (mass at most
  `3 (∑ aₑ²)²`) or four distinct edges forming a four-cycle; the four-cycles are bounded by
  `tr(|M|⁴) ≤ ‖M‖_F⁴ = 4 (∑ aₑ²)²`, with a factor `3` from the cyclic orderings.
-/

variable {I : Type*} [Fintype I]

section WalshExpansion

variable [DecidableEq I]

/-- A coefficient family restricted to the two-element Fourier sets, viewed
as the edge weights of a finite graph. -/
def quadraticEdgeCoeff (a : Finset I → ℝ) (e : Finset I) : ℝ :=
  if e.card = 2 then a e else 0

/-- The homogeneous quadratic Rademacher polynomial associated to an edge
coefficient family. -/
def quadraticRademacher (a : Finset I → ℝ) (x : Ω I) : ℝ :=
  ∑ e : Finset I, quadraticEdgeCoeff a e * χ e x

/-- The zero-constant degree-at-most-two Rademacher polynomial with linear
coefficient vector `b` and quadratic edge coefficients `a`. -/
def degreeTwoRademacher (b : I → ℝ) (a : Finset I → ℝ) (x : Ω I) : ℝ :=
  linearRademacher b x + quadraticRademacher a x

/-- Simultaneous sign reversal on every Boolean-cube coordinate. -/
def globalSignReversal : Ω I ≃ Ω I where
  toFun x := fun i => !x i
  invFun x := fun i => !x i
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext i
    simp

omit [Fintype I] [DecidableEq I] in
@[simp] lemma sgn_globalSignReversal (x : Ω I) (i : I) :
    sgn (globalSignReversal x i) = -sgn (x i) := by
  change sgn (!x i) = -sgn (x i)
  cases x i <;> norm_num [sgn]

omit [Fintype I] [DecidableEq I] in
/-- A Walsh character on a two-element set is even under global sign
reversal. -/
lemma chi_globalSignReversal_of_card_two
    (e : Finset I) (hcard : e.card = 2) (x : Ω I) :
    χ e (globalSignReversal x) = χ e x := by
  unfold χ
  simp_rw [sgn_globalSignReversal]
  rw [Finset.prod_neg, hcard]
  norm_num

omit [DecidableEq I] in
/-- The linear part is odd under global sign reversal. -/
lemma linearRademacher_globalSignReversal (b : I → ℝ) (x : Ω I) :
    linearRademacher b (globalSignReversal x) = -linearRademacher b x := by
  unfold linearRademacher
  simp_rw [sgn_globalSignReversal]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq I] in
/-- The homogeneous quadratic part is even under global sign reversal. -/
lemma quadraticRademacher_globalSignReversal
    (a : Finset I → ℝ) (x : Ω I) :
    quadraticRademacher a (globalSignReversal x) = quadraticRademacher a x := by
  unfold quadraticRademacher
  apply Finset.sum_congr rfl
  intro e _
  by_cases hcard : e.card = 2
  · rw [chi_globalSignReversal_of_card_two e hcard]
  · simp [quadraticEdgeCoeff, hcard]

/-- A function that is odd under global sign reversal has zero uniform
average. -/
theorem avg_eq_zero_of_globalSignReversal_eq_neg
    (f : Ω I → ℝ) (hodd : ∀ x, f (globalSignReversal x) = -f x) :
    avg f = 0 := by
  have hinvariant : avg (fun x => f (globalSignReversal x)) = avg f := by
    unfold avg
    rw [Equiv.sum_comp globalSignReversal f]
  have hneg : (fun x => f (globalSignReversal x)) = fun x => -f x := by
    funext x
    exact hodd x
  rw [hneg] at hinvariant
  have havgNeg : avg (fun x => -f x) = -avg f := by
    unfold avg
    rw [Finset.sum_neg_distrib]
    ring
  rw [havgNeg] at hinvariant
  linarith

/-- The linear-quadratic cross term has odd global parity. -/
theorem avg_linearRademacher_mul_quadraticRademacher_eq_zero
    (b : I → ℝ) (a : Finset I → ℝ) :
    avg (fun x => linearRademacher b x * quadraticRademacher a x) = 0 := by
  apply avg_eq_zero_of_globalSignReversal_eq_neg
  intro x
  rw [linearRademacher_globalSignReversal,
    quadraticRademacher_globalSignReversal]
  ring

/-- The cubic-linear by quadratic term has odd global parity. -/
theorem avg_linearRademacher_cubed_mul_quadraticRademacher_eq_zero
    (b : I → ℝ) (a : Finset I → ℝ) :
    avg (fun x => linearRademacher b x ^ 3 * quadraticRademacher a x) = 0 := by
  apply avg_eq_zero_of_globalSignReversal_eq_neg
  intro x
  rw [linearRademacher_globalSignReversal,
    quadraticRademacher_globalSignReversal]
  ring

/-- The linear by cubic-quadratic term has odd global parity. -/
theorem avg_linearRademacher_mul_quadraticRademacher_cubed_eq_zero
    (b : I → ℝ) (a : Finset I → ℝ) :
    avg (fun x => linearRademacher b x * quadraticRademacher a x ^ 3) = 0 := by
  apply avg_eq_zero_of_globalSignReversal_eq_neg
  intro x
  rw [linearRademacher_globalSignReversal,
    quadraticRademacher_globalSignReversal]
  ring

/-- Finite Fubini for a sum inside the uniform Boolean-cube average. -/
lemma avg_fintype_sum {K : Type*} [Fintype K] (f : K → Ω I → ℝ) :
    avg (fun x => ∑ k, f k x) = ∑ k, avg (f k) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]

/-- The average of four Walsh characters is exactly the indicator that the
four corresponding edge sets have empty symmetric difference. -/
lemma avg_four_walsh (A B C D : Finset I) :
    avg (fun x => χ A x * χ B x * χ C x * χ D x) =
      if (((A ∆ B) ∆ C) ∆ D) = ∅ then 1 else 0 := by
  have hprod :
      (fun x : Ω I => χ A x * χ B x * χ C x * χ D x) =
        fun x => χ (((A ∆ B) ∆ C) ∆ D) x := by
    funext x
    have hAB := congrFun (χ_mul A B) x
    have hABC := congrFun (χ_mul (A ∆ B) C) x
    have hABCD := congrFun (χ_mul ((A ∆ B) ∆ C) D) x
    rw [hAB, hABC, hABCD]
  rw [hprod]
  have horth := χ_orthonormal (((A ∆ B) ∆ C) ∆ D) ∅
  simp only [χ_empty, mul_one] at horth
  exact horth

/-- Exact second moment of a homogeneous quadratic Rademacher polynomial. -/
theorem avg_quadraticRademacher_sq (a : Finset I → ℝ) :
    avg (fun x => quadraticRademacher a x ^ 2) =
      ∑ e, quadraticEdgeCoeff a e ^ 2 := by
  have hpoint (x : Ω I) :
      quadraticRademacher a x ^ 2 =
        ∑ A, ∑ B, quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
          (χ A x * χ B x) := by
    unfold quadraticRademacher
    simp [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    ring
  calc
    avg (fun x => quadraticRademacher a x ^ 2) =
        avg (fun x => ∑ A, ∑ B,
          quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            (χ A x * χ B x)) := by
      congr 1
      funext x
      exact hpoint x
    _ = ∑ A, ∑ B, quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
        avg (fun x => χ A x * χ B x) := by
      rw [avg_fintype_sum]
      apply Finset.sum_congr rfl
      intro A _
      rw [avg_fintype_sum]
      apply Finset.sum_congr rfl
      intro B _
      unfold avg
      rw [← Finset.mul_sum]
      ring
    _ = ∑ A, ∑ B, quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
        (if A = B then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro B _
      rw [χ_orthonormal]
    _ = ∑ e, quadraticEdgeCoeff a e ^ 2 := by
      apply Finset.sum_congr rfl
      intro A _
      simp [Finset.sum_ite_eq, pow_two]

/-- Exact fourth-moment expansion over ordered even edge quadruples.  The
indicator is one precisely when every vertex has even total incidence. -/
theorem avg_quadraticRademacher_fourth_eq_evenEdgeSum (a : Finset I → ℝ) :
    avg (fun x => quadraticRademacher a x ^ 4) =
      ∑ A, ∑ B, ∑ C, ∑ D,
        quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
          quadraticEdgeCoeff a C * quadraticEdgeCoeff a D *
            (if (((A ∆ B) ∆ C) ∆ D) = ∅ then 1 else 0) := by
  have hpoint (x : Ω I) :
      quadraticRademacher a x ^ 4 =
        ∑ A, ∑ B, ∑ C, ∑ D,
          quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            quadraticEdgeCoeff a C * quadraticEdgeCoeff a D *
              (χ A x * χ B x * χ C x * χ D x) := by
    unfold quadraticRademacher
    simp [pow_succ, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    apply Finset.sum_congr rfl
    intro C _
    apply Finset.sum_congr rfl
    intro D _
    ring
  calc
    avg (fun x => quadraticRademacher a x ^ 4) =
        avg (fun x => ∑ A, ∑ B, ∑ C, ∑ D,
          quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            quadraticEdgeCoeff a C * quadraticEdgeCoeff a D *
              (χ A x * χ B x * χ C x * χ D x)) := by
      congr 1
      funext x
      exact hpoint x
    _ = ∑ A, ∑ B, ∑ C, ∑ D,
        avg (fun x =>
          quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            quadraticEdgeCoeff a C * quadraticEdgeCoeff a D *
              (χ A x * χ B x * χ C x * χ D x)) := by
      rw [avg_fintype_sum]
      apply Finset.sum_congr rfl
      intro A _
      rw [avg_fintype_sum]
      apply Finset.sum_congr rfl
      intro B _
      rw [avg_fintype_sum]
      apply Finset.sum_congr rfl
      intro C _
      rw [avg_fintype_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro D _
      rw [show avg (fun x =>
          quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            quadraticEdgeCoeff a C * quadraticEdgeCoeff a D *
              (χ A x * χ B x * χ C x * χ D x)) =
          (quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            quadraticEdgeCoeff a C * quadraticEdgeCoeff a D) *
              avg (fun x => χ A x * χ B x * χ C x * χ D x) by
        unfold avg
        rw [← Finset.mul_sum]
        ring]
      rw [avg_four_walsh]

/-- Exact mixed-moment expansion over two singleton positions and two edge
positions with empty total symmetric difference. -/
theorem avg_linearRademacher_sq_mul_quadraticRademacher_sq_eq_evenSum
    (b : I → ℝ) (a : Finset I → ℝ) :
    avg (fun x => linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) =
      ∑ B, ∑ A, ∑ j, ∑ i,
        b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
          (if ((({i} : Finset I) ∆ {j}) ∆ A) ∆ B = ∅ then 1 else 0) := by
  have hpoint (x : Ω I) :
      linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2 =
        ∑ B, ∑ A, ∑ j, ∑ i,
          b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            (χ {i} x * χ {j} x * χ A x * χ B x) := by
    have hlinear : linearRademacher b x = ∑ i, b i * χ {i} x := by
      simp [linearRademacher, χ]
    rw [hlinear]
    unfold quadraticRademacher
    simp [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    avg (fun x => linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) =
        avg (fun x => ∑ B, ∑ A, ∑ j, ∑ i,
          b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            (χ {i} x * χ {j} x * χ A x * χ B x)) := by
      congr 1
      funext x
      exact hpoint x
    _ = ∑ B, ∑ A, ∑ j, ∑ i,
        avg (fun x =>
          b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            (χ {i} x * χ {j} x * χ A x * χ B x)) := by
      rw [avg_fintype_sum]
      apply Finset.sum_congr rfl
      intro B _
      rw [avg_fintype_sum]
      apply Finset.sum_congr rfl
      intro A _
      rw [avg_fintype_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [avg_fintype_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [show avg (fun x =>
          b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            (χ {i} x * χ {j} x * χ A x * χ B x)) =
          (b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B) *
            avg (fun x => χ {i} x * χ {j} x * χ A x * χ B x) by
        unfold avg
        rw [← Finset.mul_sum]
        ring]
      rw [avg_four_walsh]

/-- The four ordered edge positions split into two pairs of equal edges, in one of the three
possible ways. -/
def IsPairedEdgeQuadruple (A B C D : Finset I) : Prop :=
  (A = B ∧ C = D) ∨ (A = C ∧ B = D) ∨ (A = D ∧ B = C)

/-- The sum of the three pairing indicators.  It is a majorant rather than a
disjoint indicator: an edge repeated four times contributes to all three
pairings. -/
def edgePairingIndicator (A B C D : Finset I) : ℝ :=
  (if A = B then 1 else 0) * (if C = D then 1 else 0) +
  (if A = C then 1 else 0) * (if B = D then 1 else 0) +
  (if A = D then 1 else 0) * (if B = C then 1 else 0)

omit [Fintype I] in
/-- The indicator of the union of pairing cases is bounded by the three-copy
pairing majorant. -/
lemma pairedEdgeIndicator_le_edgePairingIndicator (A B C D : Finset I) :
    (if IsPairedEdgeQuadruple A B C D then (1 : ℝ) else 0) ≤
      edgePairingIndicator A B C D := by
  by_cases hpair : IsPairedEdgeQuadruple A B C D
  · rw [ite_eq_left hpair]
    rcases hpair with h | h | h
    · rcases h with ⟨rfl, rfl⟩
      unfold edgePairingIndicator
      split_ifs <;> simp_all
    · rcases h with ⟨rfl, rfl⟩
      unfold edgePairingIndicator
      split_ifs <;> simp_all
    · rcases h with ⟨rfl, rfl⟩
      unfold edgePairingIndicator
      split_ifs <;> simp_all
  · rw [ite_eq_right hpair]
    unfold edgePairingIndicator
    positivity

/-- Each of the three ordered edge pairings contributes exactly one squared
energy, so their majorant has mass `3 A²`. -/
theorem sum_edgePairingIndicator (w : Finset I → ℝ) :
    (∑ A, ∑ B, ∑ C, ∑ D,
      w A * w B * w C * w D * edgePairingIndicator A B C D) =
      3 * (∑ e, w e ^ 2) ^ 2 := by
  have h1 :
      (∑ A, ∑ B, ∑ C, ∑ D,
        w A * w B * w C * w D *
          ((if A = B then 1 else 0) * (if C = D then 1 else 0))) =
        (∑ e, w e ^ 2) ^ 2 := by
    simp [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have h2 :
      (∑ A, ∑ B, ∑ C, ∑ D,
        w A * w B * w C * w D *
          ((if A = C then 1 else 0) * (if B = D then 1 else 0))) =
        (∑ e, w e ^ 2) ^ 2 := by
    simp [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have h3 :
      (∑ A, ∑ B, ∑ C, ∑ D,
        w A * w B * w C * w D *
          ((if A = D then 1 else 0) * (if B = C then 1 else 0))) =
        (∑ e, w e ^ 2) ^ 2 := by
    simp [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  unfold edgePairingIndicator
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

/-- Absolute mass of the union of the three paired-edge configurations. -/
def pairedQuadraticEdgeMass (a : Finset I → ℝ) : ℝ :=
  ∑ A, ∑ B, ∑ C, ∑ D,
    |quadraticEdgeCoeff a A| * |quadraticEdgeCoeff a B| *
      |quadraticEdgeCoeff a C| * |quadraticEdgeCoeff a D| *
        (if IsPairedEdgeQuadruple A B C D then 1 else 0)

/-- The absolute contribution of every paired-edge configuration is at most
three times the square of the quadratic energy. -/
theorem pairedQuadraticEdgeMass_le_three_mul_energy_sq (a : Finset I → ℝ) :
    pairedQuadraticEdgeMass a ≤
      3 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
  unfold pairedQuadraticEdgeMass
  calc
    _ ≤ ∑ A, ∑ B, ∑ C, ∑ D,
        |quadraticEdgeCoeff a A| * |quadraticEdgeCoeff a B| *
          |quadraticEdgeCoeff a C| * |quadraticEdgeCoeff a D| *
            edgePairingIndicator A B C D := by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro B _
      apply Finset.sum_le_sum
      intro C _
      apply Finset.sum_le_sum
      intro D _
      apply mul_le_mul_of_nonneg_left
      · exact pairedEdgeIndicator_le_edgePairingIndicator A B C D
      · positivity
    _ = 3 * (∑ e, |quadraticEdgeCoeff a e| ^ 2) ^ 2 :=
      sum_edgePairingIndicator _
    _ = _ := by
      congr 2
      apply Finset.sum_congr rfl
      intro e _
      exact sq_abs (quadraticEdgeCoeff a e)

/-- Pairwise distinctness of the four ordered edge positions. -/
def PairwiseDistinctEdgeQuadruple (A B C D : Finset I) : Prop :=
  A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D

omit [Fintype I] in
/-- If four edge sets have empty symmetric difference and are not paired,
then all four edge positions are distinct.  Equality of any two positions
forces equality of the complementary two positions by parity cancellation. -/
lemma pairwiseDistinctEdgeQuadruple_of_even_of_not_paired
    {A B C D : Finset I}
    (heven : (((A ∆ B) ∆ C) ∆ D) = ∅)
    (hnot : ¬ IsPairedEdgeQuadruple A B C D) :
    PairwiseDistinctEdgeQuadruple A B C D := by
  have hAB : A ≠ B := by
    intro h
    apply hnot
    left
    refine ⟨h, ?_⟩
    subst B
    ext x
    have hx := Finset.ext_iff.mp heven x
    simp [Finset.mem_symmDiff] at hx
    tauto
  have hAC : A ≠ C := by
    intro h
    apply hnot
    right
    left
    refine ⟨h, ?_⟩
    subst C
    ext x
    have hx := Finset.ext_iff.mp heven x
    simp [Finset.mem_symmDiff] at hx
    tauto
  have hAD : A ≠ D := by
    intro h
    apply hnot
    right
    right
    refine ⟨h, ?_⟩
    subst D
    ext x
    have hx := Finset.ext_iff.mp heven x
    simp [Finset.mem_symmDiff] at hx
    tauto
  have hBC : B ≠ C := by
    intro h
    apply hnot
    right
    right
    refine ⟨?_, h⟩
    subst C
    ext x
    have hx := Finset.ext_iff.mp heven x
    simp [Finset.mem_symmDiff] at hx
    tauto
  have hBD : B ≠ D := by
    intro h
    apply hnot
    right
    left
    refine ⟨?_, h⟩
    subst D
    ext x
    have hx := Finset.ext_iff.mp heven x
    simp [Finset.mem_symmDiff] at hx
    tauto
  have hCD : C ≠ D := by
    intro h
    apply hnot
    left
    refine ⟨?_, h⟩
    subst D
    ext x
    have hx := Finset.ext_iff.mp heven x
    simp [Finset.mem_symmDiff] at hx
    tauto
  exact ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩

/-- Four pairwise-distinct two-element edges with even incidence at every vertex (empty total
symmetric difference): the even quadruples that are not paired. -/
def IsDistinctEvenEdgeQuadruple (A B C D : Finset I) : Prop :=
  A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧ D.card = 2 ∧
    PairwiseDistinctEdgeQuadruple A B C D ∧ (((A ∆ B) ∆ C) ∆ D) = ∅

/-- Four edge sets listed in cyclic order around four vertices. -/
def IsCyclicEdgeQuadruple (A B C D : Finset I) : Prop :=
  ∃ i j k l, A = {i, j} ∧ B = {j, k} ∧ C = {k, l} ∧ D = {l, i}

/-- Two edge sets forming an oriented length-two path from `i` to `j`. -/
def IsMixedLengthTwoPath (i j : I) (A B : Finset I) : Prop :=
  ∃ k, A = {i, k} ∧ B = {k, j}

/-- Exactly one of three edges is incident to a specified vertex. -/
def ExactlyOneOtherEdgeAt (x : I) (B C D : Finset I) : Prop :=
  (x ∈ B ∧ x ∉ C ∧ x ∉ D) ∨
    (x ∉ B ∧ x ∈ C ∧ x ∉ D) ∨
    (x ∉ B ∧ x ∉ C ∧ x ∈ D)

omit [Fintype I] in
/-- A two-element edge containing two distinct specified vertices is their
unordered pair. -/
lemma eq_pair_of_card_eq_two_of_mem {e : Finset I} {x y : I}
    (hcard : e.card = 2) (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    e = {x, y} := by
  have hsubset : ({x, y} : Finset I) ⊆ e := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  exact (Finset.eq_of_subset_of_card_le hsubset (by
    rw [hcard, Finset.card_pair hxy])).symm

omit [Fintype I] in
/-- A two-element edge containing a specified vertex has one distinct other
endpoint. -/
lemma exists_other_of_card_eq_two_of_mem {e : Finset I} {x : I}
    (hcard : e.card = 2) (hx : x ∈ e) :
    ∃ y, y ≠ x ∧ e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx
  · refine ⟨v, ?_, ?_⟩
    · intro hvx
      apply huv
      exact hx.symm.trans hvx.symm
    · rw [hx]
  · refine ⟨u, ?_, ?_⟩
    · intro hux
      apply huv
      exact hux.trans hx
    · rw [hx, Finset.pair_comm]

omit [Fintype I] in
/-- An even configuration of two singleton vertices and two two-element edges is
either the diagonal baseline or one of the two orientations of a length-two
path. -/
theorem baseline_or_mixedLengthTwoPath_of_even {i j : I} {A B : Finset I}
    (hAcard : A.card = 2) (hBcard : B.card = 2)
    (heven : ((({i} : Finset I) ∆ {j}) ∆ A) ∆ B = ∅) :
    (i = j ∧ A = B) ∨
      IsMixedLengthTwoPath i j A B ∨ IsMixedLengthTwoPath i j B A := by
  have hformula : ((({i} : Finset I) ∆ {j}) ∆ A) = B :=
    Finset.symmDiff_eq_empty.mp heven
  by_cases hij : i = j
  · left
    refine ⟨hij, ?_⟩
    subst j
    ext x
    have hx := Finset.ext_iff.mp hformula x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hx
    simp at hx
    exact hx
  right
  have hsingle : (({i} : Finset I) ∆ {j}) = {i, j} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    grind
  rw [hsingle] at hformula
  by_cases hiA : i ∈ A
  · by_cases hjA : j ∈ A
    · have hAeq := eq_pair_of_card_eq_two_of_mem hAcard hij hiA hjA
      rw [hAeq] at hformula
      simp at hformula
      subst B
      simp at hBcard
    · left
      obtain ⟨k, hki, hAeq⟩ := exists_other_of_card_eq_two_of_mem hAcard hiA
      have hkj : k ≠ j := by
        intro h
        subst k
        apply hjA
        simp [hAeq]
      have hBeq : B = {k, j} := by
        rw [← hformula, hAeq]
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        grind
      exact ⟨k, hAeq, hBeq⟩
  · by_cases hjA : j ∈ A
    · right
      obtain ⟨k, hkj, hAeq⟩ := exists_other_of_card_eq_two_of_mem hAcard hjA
      have hki : k ≠ i := by
        intro h
        subst k
        apply hiA
        simp [hAeq]
      have hBeq : B = {i, k} := by
        rw [← hformula, hAeq]
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        grind
      exact ⟨k, hBeq, hAeq.trans (Finset.pair_comm j k)⟩
    · have hiB : i ∈ B := by
        have hi := Finset.ext_iff.mp hformula i
        simp [Finset.mem_symmDiff, hiA, hij] at hi
        exact hi
      have hjB : j ∈ B := by
        have hj := Finset.ext_iff.mp hformula j
        simp [Finset.mem_symmDiff, hjA] at hj
        exact hj
      have hBeq := eq_pair_of_card_eq_two_of_mem hBcard hij hiB hjB
      have hApos : 0 < A.card := by omega
      obtain ⟨u, huA⟩ := Finset.card_pos.mp hApos
      have hui : u ≠ i := by
        intro h
        subst u
        exact hiA huA
      have huj : u ≠ j := by
        intro h
        subst u
        exact hjA huA
      have huB : u ∈ B := by
        have hu := Finset.ext_iff.mp hformula u
        apply hu.mp
        simp [Finset.mem_symmDiff, huA, hui, huj]
      rw [hBeq] at huB
      simp [hui, huj] at huB

omit [Fintype I] in
/-- Empty parity is unchanged when the last two edge positions are swapped. -/
lemma evenEdgeQuadruple_swap_last {A B C D : Finset I}
    (h : (((A ∆ B) ∆ C) ∆ D) = ∅) :
    (((A ∆ B) ∆ D) ∆ C) = ∅ := by
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [Finset.mem_symmDiff] at hx ⊢
  tauto

omit [Fintype I] in
/-- Empty parity is unchanged by cyclically rotating the last three edge
positions. -/
lemma evenEdgeQuadruple_rotate_tail {A B C D : Finset I}
    (h : (((A ∆ B) ∆ C) ∆ D) = ∅) :
    (((A ∆ C) ∆ D) ∆ B) = ∅ := by
  ext x
  have hx := Finset.ext_iff.mp h x
  simp only [Finset.mem_symmDiff] at hx ⊢
  tauto

omit [Fintype I] in
/-- Parity at one endpoint of the first edge says that either exactly one or
all three of the remaining edges contain that endpoint. -/
lemma exactlyOneOtherEdgeAt_or_all {A B C D : Finset I} {i j : I}
    (heven : (((A ∆ B) ∆ C) ∆ D) = ∅)
    (hij : i ≠ j) (hA : A = {i, j}) :
    ExactlyOneOtherEdgeAt i B C D ∨ (i ∈ B ∧ i ∈ C ∧ i ∈ D) := by
  have hi := Finset.ext_iff.mp heven i
  simp [Finset.mem_symmDiff, hA, hij] at hi
  unfold ExactlyOneOtherEdgeAt
  tauto

omit [Fintype I] in
/-- In a pairwise-distinct even four-edge graph, the three remaining edges
cannot all contain one endpoint of the first edge. -/
lemma not_all_otherEdges_mem_at_edgeEndpoint
    {A B C D : Finset I} {i j : I}
    (hBcard : B.card = 2) (hCcard : C.card = 2) (hDcard : D.card = 2)
    (heven : (((A ∆ B) ∆ C) ∆ D) = ∅)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hij : i ≠ j) (hA : A = {i, j}) :
    ¬(i ∈ B ∧ i ∈ C ∧ i ∈ D) := by
  rintro ⟨hiB, hiC, hiD⟩
  have hjB : j ∉ B := by
    intro hjB
    have hBeq := eq_pair_of_card_eq_two_of_mem hBcard hij hiB hjB
    exact hAB (hA.trans hBeq.symm)
  have hjC : j ∉ C := by
    intro hjC
    have hCeq := eq_pair_of_card_eq_two_of_mem hCcard hij hiC hjC
    exact hAC (hA.trans hCeq.symm)
  have hjD : j ∉ D := by
    intro hjD
    have hDeq := eq_pair_of_card_eq_two_of_mem hDcard hij hiD hjD
    exact hAD (hA.trans hDeq.symm)
  have hj := Finset.ext_iff.mp heven j
  simp [Finset.mem_symmDiff, hA, hjB, hjC, hjD] at hj

omit [Fintype I] in
/-- Every endpoint of the first edge in a distinct even four-edge graph is
incident to exactly one of the other three edges. -/
lemma exactlyOneOtherEdgeAt_of_distinctEven
    {A B C D : Finset I} {i j : I}
    (h : IsDistinctEvenEdgeQuadruple A B C D)
    (hij : i ≠ j) (hA : A = {i, j}) :
    ExactlyOneOtherEdgeAt i B C D := by
  rcases h with ⟨_, hBcard, hCcard, hDcard, hdistinct, heven⟩
  rcases hdistinct with ⟨hAB, hAC, hAD, _, _, _⟩
  rcases exactlyOneOtherEdgeAt_or_all heven hij hA with hexact | hall
  · exact hexact
  · exact (not_all_otherEdges_mem_at_edgeEndpoint hBcard hCcard hDcard
      heven hAB hAC hAD hij hA hall).elim

omit [Fintype I] in
/-- If two different endpoints of the first edge continue through two
specified edges, parity forces the remaining edge to join their other
endpoints and hence produces a cyclic ordering. -/
lemma cyclicEdgeQuadruple_of_endpoint_memberships
    {A B C D : Finset I} {i j : I}
    (hij : i ≠ j) (hA : A = {i, j})
    (hBcard : B.card = 2) (hCcard : C.card = 2) (hDcard : D.card = 2)
    (hiB : i ∈ B) (hjB : j ∉ B) (hjC : j ∈ C) (hiC : i ∉ C)
    (heven : (((A ∆ B) ∆ C) ∆ D) = ∅) :
    IsCyclicEdgeQuadruple A B D C := by
  obtain ⟨b, hbi, hB⟩ := exists_other_of_card_eq_two_of_mem hBcard hiB
  obtain ⟨c, hcj, hC⟩ := exists_other_of_card_eq_two_of_mem hCcard hjC
  have hbj : b ≠ j := by
    intro h
    subst b
    apply hjB
    simp [hB]
  have hci : c ≠ i := by
    intro h
    subst c
    apply hiC
    simp [hC]
  have hformula : ((A ∆ B) ∆ C) = D :=
    Finset.symmDiff_eq_empty.mp heven
  have hbc : b ≠ c := by
    intro hbc
    subst c
    have hempty : ((A ∆ B) ∆ C) = ∅ := by
      rw [hA, hB, hC]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      simp
      grind
    rw [hempty] at hformula
    subst D
    simp at hDcard
  have hD : D = {b, c} := by
    rw [hA, hB, hC] at hformula
    rw [← hformula]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  refine ⟨j, i, b, c, ?_⟩
  exact ⟨hA.trans (Finset.pair_comm i j), hB, hD,
    hC.trans (Finset.pair_comm j c)⟩

omit [Fintype I] in
/-- Four pairwise-distinct two-element edges with empty parity admit one of
the three cyclic orderings determined by the edge opposite the first edge. -/
theorem cyclic_order_of_distinctEvenEdgeQuadruple
    {A B C D : Finset I} (h : IsDistinctEvenEdgeQuadruple A B C D) :
    IsCyclicEdgeQuadruple A B C D ∨
      IsCyclicEdgeQuadruple A B D C ∨
      IsCyclicEdgeQuadruple A C B D := by
  have hdata := h
  rcases hdata with ⟨hAcard, hBcard, hCcard, hDcard, hdistinct, heven⟩
  rcases hdistinct with ⟨hAB, hAC, hAD, _, _, _⟩
  obtain ⟨i, j, hij, hA⟩ := Finset.card_eq_two.mp hAcard
  have hiCases := exactlyOneOtherEdgeAt_of_distinctEven h hij hA
  have hjCases := exactlyOneOtherEdgeAt_of_distinctEven h hij.symm
    (hA.trans (Finset.pair_comm i j))
  unfold ExactlyOneOtherEdgeAt at hiCases hjCases
  rcases hiCases with hiCase | hiCase | hiCase
  · rcases hiCase with ⟨hiB, hiC, hiD⟩
    rcases hjCases with hjCase | hjCase | hjCase
    · rcases hjCase with ⟨hjB, _, _⟩
      have hBeq := eq_pair_of_card_eq_two_of_mem hBcard hij hiB hjB
      exact (hAB (hA.trans hBeq.symm)).elim
    · rcases hjCase with ⟨hjB, hjC, hjD⟩
      right
      left
      exact cyclicEdgeQuadruple_of_endpoint_memberships hij hA
        hBcard hCcard hDcard hiB hjB hjC hiC heven
    · rcases hjCase with ⟨hjB, hjC, hjD⟩
      left
      exact cyclicEdgeQuadruple_of_endpoint_memberships hij hA
        hBcard hDcard hCcard hiB hjB hjD hiD
        (evenEdgeQuadruple_swap_last heven)
  · rcases hiCase with ⟨hiB, hiC, hiD⟩
    rcases hjCases with hjCase | hjCase | hjCase
    · rcases hjCase with ⟨hjB, hjC, hjD⟩
      right
      left
      exact cyclicEdgeQuadruple_of_endpoint_memberships hij.symm
        (hA.trans (Finset.pair_comm i j)) hBcard hCcard hDcard
        hjB hiB hiC hjC heven
    · rcases hjCase with ⟨_, hjC, _⟩
      have hCeq := eq_pair_of_card_eq_two_of_mem hCcard hij hiC hjC
      exact (hAC (hA.trans hCeq.symm)).elim
    · rcases hjCase with ⟨hjB, hjC, hjD⟩
      right
      right
      exact cyclicEdgeQuadruple_of_endpoint_memberships hij hA
        hCcard hDcard hBcard hiC hjC hjD hiD
        (evenEdgeQuadruple_rotate_tail heven)
  · rcases hiCase with ⟨hiB, hiC, hiD⟩
    rcases hjCases with hjCase | hjCase | hjCase
    · rcases hjCase with ⟨hjB, hjC, hjD⟩
      left
      exact cyclicEdgeQuadruple_of_endpoint_memberships hij.symm
        (hA.trans (Finset.pair_comm i j)) hBcard hDcard hCcard
        hjB hiB hiD hjD (evenEdgeQuadruple_swap_last heven)
    · rcases hjCase with ⟨hjB, hjC, hjD⟩
      right
      right
      exact cyclicEdgeQuadruple_of_endpoint_memberships hij.symm
        (hA.trans (Finset.pair_comm i j)) hCcard hDcard hBcard
        hjC hiC hiD hjD (evenEdgeQuadruple_rotate_tail heven)
    · rcases hjCase with ⟨_, _, hjD⟩
      have hDeq := eq_pair_of_card_eq_two_of_mem hDcard hij hiD hjD
      exact (hAD (hA.trans hDeq.symm)).elim

omit [Fintype I] in
/-- Four two-element edges with empty total symmetric difference are either paired
(`IsPairedEdgeQuadruple`) or pairwise distinct (`IsDistinctEvenEdgeQuadruple`). -/
theorem paired_or_distinctEvenEdgeQuadruple
    {A B C D : Finset I}
    (hA : A.card = 2) (hB : B.card = 2)
    (hC : C.card = 2) (hD : D.card = 2)
    (heven : (((A ∆ B) ∆ C) ∆ D) = ∅) :
    IsPairedEdgeQuadruple A B C D ∨ IsDistinctEvenEdgeQuadruple A B C D := by
  by_cases hpair : IsPairedEdgeQuadruple A B C D
  · exact Or.inl hpair
  · right
    exact ⟨hA, hB, hC, hD,
      pairwiseDistinctEdgeQuadruple_of_even_of_not_paired heven hpair, heven⟩

omit [Fintype I] [DecidableEq I] in
/-- A nonzero restricted quadratic coefficient is supported on a two-element
edge set. -/
lemma card_eq_two_of_quadraticEdgeCoeff_ne_zero
    {a : Finset I → ℝ} {A : Finset I} (hA : quadraticEdgeCoeff a A ≠ 0) :
    A.card = 2 := by
  unfold quadraticEdgeCoeff at hA
  split_ifs at hA with hcard
  · exact hcard
  · simp at hA

/-- Absolute weight of one ordered edge quadruple. -/
def quadraticEdgeQuadrupleAbsWeight
    (a : Finset I → ℝ) (A B C D : Finset I) : ℝ :=
  |quadraticEdgeCoeff a A| * |quadraticEdgeCoeff a B| *
    |quadraticEdgeCoeff a C| * |quadraticEdgeCoeff a D|

/-- Absolute weight of two linear vertices and two quadratic edges. -/
def mixedVertexEdgeAbsWeight (b : I → ℝ) (a : Finset I → ℝ)
    (i j : I) (A B : Finset I) : ℝ :=
  |b i| * |b j| * |quadraticEdgeCoeff a A| * |quadraticEdgeCoeff a B|

/-- Absolute mass of the diagonal contribution to the mixed second moment. -/
def mixedBaselineAbsMass (b : I → ℝ) (a : Finset I → ℝ) : ℝ :=
  ∑ B, ∑ A, ∑ j, ∑ i,
    mixedVertexEdgeAbsWeight b a i j A B *
      (if i = j ∧ A = B then 1 else 0)

/-- Absolute mass of one orientation of the length-two-path contribution to
the mixed second moment.  The intermediate vertex is retained explicitly. -/
def mixedLengthTwoPathAbsMass (b : I → ℝ) (a : Finset I → ℝ) : ℝ :=
  ∑ B, ∑ A, ∑ j, ∑ i, ∑ k,
    mixedVertexEdgeAbsWeight b a i j A B *
      (if A = {i, k} ∧ B = {k, j} then 1 else 0)

/-- Absolute mass of the remaining distinct-even configurations. -/
def distinctEvenQuadraticEdgeMass (a : Finset I → ℝ) : ℝ :=
  ∑ A, ∑ B, ∑ C, ∑ D,
    quadraticEdgeQuadrupleAbsWeight a A B C D *
      (if IsDistinctEvenEdgeQuadruple A B C D then 1 else 0)

/-- Absolute mass of edge quadruples already listed in cyclic order. -/
def cyclicQuadraticEdgeMass (a : Finset I → ℝ) : ℝ :=
  ∑ A, ∑ B, ∑ C, ∑ D,
    quadraticEdgeQuadrupleAbsWeight a A B C D *
      (if IsCyclicEdgeQuadruple A B C D then 1 else 0)

/-- One term of the exact mixed expansion is bounded by its diagonal part and
the two oriented length-two-path parts. -/
lemma mixedEvenTerm_le_baseline_add_two_pathWitnessSums
    (b : I → ℝ) (a : Finset I → ℝ) (i j : I) (A B : Finset I) :
    b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
        (if ((({i} : Finset I) ∆ {j}) ∆ A) ∆ B = ∅ then 1 else 0) ≤
      mixedVertexEdgeAbsWeight b a i j A B *
          (if i = j ∧ A = B then 1 else 0) +
        (∑ k, mixedVertexEdgeAbsWeight b a i j A B *
          (if A = {i, k} ∧ B = {k, j} then 1 else 0)) +
        ∑ k, mixedVertexEdgeAbsWeight b a i j A B *
          (if B = {i, k} ∧ A = {k, j} then 1 else 0) := by
  have hweight : 0 ≤ mixedVertexEdgeAbsWeight b a i j A B := by
    unfold mixedVertexEdgeAbsWeight
    positivity
  have hbaseNonneg :
      0 ≤ mixedVertexEdgeAbsWeight b a i j A B *
        (if i = j ∧ A = B then 1 else 0) := by
    split_ifs <;> positivity
  have hpathNonneg :
      0 ≤ ∑ k, mixedVertexEdgeAbsWeight b a i j A B *
        (if A = {i, k} ∧ B = {k, j} then 1 else 0) := by
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> positivity
  have hreversePathNonneg :
      0 ≤ ∑ k, mixedVertexEdgeAbsWeight b a i j A B *
        (if B = {i, k} ∧ A = {k, j} then 1 else 0) := by
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> positivity
  by_cases heven : ((({i} : Finset I) ∆ {j}) ∆ A) ∆ B = ∅
  · by_cases hAzero : quadraticEdgeCoeff a A = 0
    · simp [hAzero, mixedVertexEdgeAbsWeight]
    by_cases hBzero : quadraticEdgeCoeff a B = 0
    · simp [hBzero, mixedVertexEdgeAbsWeight]
    have hAcard := card_eq_two_of_quadraticEdgeCoeff_ne_zero hAzero
    have hBcard := card_eq_two_of_quadraticEdgeCoeff_ne_zero hBzero
    have habs :
        b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B ≤
          mixedVertexEdgeAbsWeight b a i j A B := by
      calc
        _ ≤ |b i * b j * quadraticEdgeCoeff a A * quadraticEdgeCoeff a B| :=
          le_abs_self _
        _ = _ := by simp [mixedVertexEdgeAbsWeight, abs_mul]
    rcases baseline_or_mixedLengthTwoPath_of_even hAcard hBcard heven with
      hbase | hpath | hpath
    · calc
        _ ≤ mixedVertexEdgeAbsWeight b a i j A B := by simp [heven]; exact habs
        _ ≤ _ := by
          rw [ite_eq_left hbase, mul_one]
          linarith
    · obtain ⟨k, hA, hB⟩ := hpath
      have hsingle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun k => mixedVertexEdgeAbsWeight b a i j A B *
          (if A = {i, k} ∧ B = {k, j} then 1 else 0))
        (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ k)
      have hpathle :
          mixedVertexEdgeAbsWeight b a i j A B ≤
            ∑ k, mixedVertexEdgeAbsWeight b a i j A B *
              (if A = {i, k} ∧ B = {k, j} then 1 else 0) := by
        rw [ite_eq_left ⟨hA, hB⟩, mul_one] at hsingle
        exact hsingle
      calc
        _ ≤ mixedVertexEdgeAbsWeight b a i j A B := by simp [heven]; exact habs
        _ ≤ _ := by linarith
    · obtain ⟨k, hB, hA⟩ := hpath
      have hsingle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun k => mixedVertexEdgeAbsWeight b a i j A B *
          (if B = {i, k} ∧ A = {k, j} then 1 else 0))
        (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ k)
      have hpathle :
          mixedVertexEdgeAbsWeight b a i j A B ≤
            ∑ k, mixedVertexEdgeAbsWeight b a i j A B *
              (if B = {i, k} ∧ A = {k, j} then 1 else 0) := by
        rw [ite_eq_left ⟨hB, hA⟩, mul_one] at hsingle
        exact hsingle
      calc
        _ ≤ mixedVertexEdgeAbsWeight b a i j A B := by simp [heven]; exact habs
        _ ≤ _ := by linarith
  · rw [ite_eq_right heven, mul_zero]
    linarith

/-- The diagonal mixed mass factors exactly into the linear and quadratic
energies. -/
theorem mixedBaselineAbsMass_eq_energy_mul_energy
    (b : I → ℝ) (a : Finset I → ℝ) :
    mixedBaselineAbsMass b a =
      (∑ i, b i ^ 2) * ∑ A, quadraticEdgeCoeff a A ^ 2 := by
  have hinner (B A : Finset I) (j : I) :
      (∑ i, mixedVertexEdgeAbsWeight b a i j A B *
        (if i = j ∧ A = B then 1 else 0)) =
        if A = B then
          b j ^ 2 * |quadraticEdgeCoeff a A| * |quadraticEdgeCoeff a B|
        else 0 := by
    by_cases hAB : A = B
    · subst B
      simp [mixedVertexEdgeAbsWeight, pow_two]
    · simp [hAB]
  unfold mixedBaselineAbsMass
  simp_rw [hinner]
  simp
  have habsSq (x : ℝ) : |x| * |x| = x ^ 2 := by
    rw [← pow_two, sq_abs]
  have habsSqMul (y x : ℝ) : y * |x| * |x| = y * x ^ 2 := by
    rw [mul_assoc, habsSq]
  simp_rw [habsSqMul]
  calc
    (∑ A, ∑ j, b j ^ 2 * quadraticEdgeCoeff a A ^ 2) =
        ∑ A, (∑ j, b j ^ 2) * quadraticEdgeCoeff a A ^ 2 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_mul]
    _ = (∑ i, b i ^ 2) * ∑ A, quadraticEdgeCoeff a A ^ 2 := by
      rw [Finset.mul_sum]

/-- Exchanging the two quadratic edge positions does not change the total
length-two-path mass. -/
theorem mixedReverseLengthTwoPathAbsMass_eq
    (b : I → ℝ) (a : Finset I → ℝ) :
    (∑ B, ∑ A, ∑ j, ∑ i, ∑ k,
      mixedVertexEdgeAbsWeight b a i j A B *
        (if B = {i, k} ∧ A = {k, j} then 1 else 0)) =
      mixedLengthTwoPathAbsMass b a := by
  unfold mixedLengthTwoPathAbsMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  unfold mixedVertexEdgeAbsWeight
  ring

/-- The exact mixed moment is bounded by its diagonal mass and twice the
oriented length-two-path mass. -/
theorem avg_linear_sq_mul_quadratic_sq_le_baseline_add_two_pathMass
    (b : I → ℝ) (a : Finset I → ℝ) :
    avg (fun x => linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) ≤
      mixedBaselineAbsMass b a + 2 * mixedLengthTwoPathAbsMass b a := by
  rw [avg_linearRademacher_sq_mul_quadraticRademacher_sq_eq_evenSum]
  calc
    _ ≤ ∑ B, ∑ A, ∑ j, ∑ i,
        (mixedVertexEdgeAbsWeight b a i j A B *
            (if i = j ∧ A = B then 1 else 0) +
          (∑ k, mixedVertexEdgeAbsWeight b a i j A B *
            (if A = {i, k} ∧ B = {k, j} then 1 else 0)) +
          ∑ k, mixedVertexEdgeAbsWeight b a i j A B *
            (if B = {i, k} ∧ A = {k, j} then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro B _
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      exact mixedEvenTerm_le_baseline_add_two_pathWitnessSums b a i j A B
    _ = mixedBaselineAbsMass b a + mixedLengthTwoPathAbsMass b a +
        mixedLengthTwoPathAbsMass b a := by
      simp only [Finset.sum_add_distrib]
      rw [mixedReverseLengthTwoPathAbsMass_eq]
      rfl
    _ = mixedBaselineAbsMass b a + 2 * mixedLengthTwoPathAbsMass b a := by
      ring

/-- Exact finite Fubini reduction of the oriented edge-path mass to its three
vertex parameters. -/
theorem mixedLengthTwoPathAbsMass_eq_vertexSum
    (b : I → ℝ) (a : Finset I → ℝ) :
    mixedLengthTwoPathAbsMass b a =
      ∑ k, ∑ j, ∑ i,
        |b i| * |b j| * |quadraticEdgeCoeff a {i, k}| *
          |quadraticEdgeCoeff a {k, j}| := by
  let w := fun (B A : Finset I) (j i k : I) =>
    mixedVertexEdgeAbsWeight b a i j A B *
      (if A = {i, k} ∧ B = {k, j} then 1 else 0)
  change (∑ B, ∑ A, ∑ j, ∑ i, ∑ k, w B A j i k) = _
  calc
    _ = ∑ B, ∑ A, ∑ j, ∑ k, ∑ i, w B A j i k := by
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ B, ∑ A, ∑ k, ∑ j, ∑ i, w B A j i k := by
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_comm]
    _ = ∑ B, ∑ k, ∑ A, ∑ j, ∑ i, w B A j i k := by
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ B, ∑ A, ∑ j, ∑ i, w B A j i k := by
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ B, ∑ j, ∑ A, ∑ i, w B A j i k := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ B, ∑ j, ∑ i, ∑ A, w B A j i k := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ B, ∑ i, ∑ A, w B A j i k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ i, ∑ B, ∑ A, w B A j i k := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ i,
        |b i| * |b j| * |quadraticEdgeCoeff a {i, k}| *
          |quadraticEdgeCoeff a {k, j}| := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single ({k, j} : Finset I)]
      · rw [Finset.sum_eq_single ({i, k} : Finset I)]
        · simp [w, mixedVertexEdgeAbsWeight]
        · intro A _ hA
          simp [w, hA]
        · simp
      · intro B _ hB
        apply Finset.sum_eq_zero
        intro A _
        simp [w, hB]
      · simp

omit [Fintype I] in
/-- A distinct even edge quadruple is bounded by the sum of its three possible
cyclic orderings. -/
lemma distinctEvenEdgeTerm_le_three_cyclicOrderTerms
    (a : Finset I → ℝ) (A B C D : Finset I) :
    quadraticEdgeQuadrupleAbsWeight a A B C D *
        (if IsDistinctEvenEdgeQuadruple A B C D then 1 else 0) ≤
      quadraticEdgeQuadrupleAbsWeight a A B C D *
          (if IsCyclicEdgeQuadruple A B C D then 1 else 0) +
        quadraticEdgeQuadrupleAbsWeight a A B C D *
          (if IsCyclicEdgeQuadruple A B D C then 1 else 0) +
        quadraticEdgeQuadrupleAbsWeight a A B C D *
          (if IsCyclicEdgeQuadruple A C B D then 1 else 0) := by
  by_cases hdistinct : IsDistinctEvenEdgeQuadruple A B C D
  · rcases cyclic_order_of_distinctEvenEdgeQuadruple hdistinct with hcyc | hcyc | hcyc
    · simp [hdistinct, hcyc]
      have hweight : 0 ≤ quadraticEdgeQuadrupleAbsWeight a A B C D := by
        unfold quadraticEdgeQuadrupleAbsWeight
        positivity
      split_ifs <;> linarith
    · simp [hdistinct, hcyc]
      have hweight : 0 ≤ quadraticEdgeQuadrupleAbsWeight a A B C D := by
        unfold quadraticEdgeQuadrupleAbsWeight
        positivity
      split_ifs <;> linarith
    · simp [hdistinct, hcyc]
      have hweight : 0 ≤ quadraticEdgeQuadrupleAbsWeight a A B C D := by
        unfold quadraticEdgeQuadrupleAbsWeight
        positivity
      split_ifs <;> linarith
  · simp [hdistinct]
    have hweight : 0 ≤ quadraticEdgeQuadrupleAbsWeight a A B C D := by
      unfold quadraticEdgeQuadrupleAbsWeight
      positivity
    split_ifs <;> linarith

/-- Exact `24/8 = 3` edge-ordering bound: the mass of all ordered distinct
even edge quadruples is at most three copies of the cyclically ordered mass. -/
theorem distinctEvenQuadraticEdgeMass_le_three_mul_cyclicMass
    (a : Finset I → ℝ) :
    distinctEvenQuadraticEdgeMass a ≤ 3 * cyclicQuadraticEdgeMass a := by
  have hswapLast :
      (∑ A, ∑ B, ∑ C, ∑ D,
        quadraticEdgeQuadrupleAbsWeight a A B C D *
          (if IsCyclicEdgeQuadruple A B D C then 1 else 0)) =
        cyclicQuadraticEdgeMass a := by
    unfold cyclicQuadraticEdgeMass
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro C _
    apply Finset.sum_congr rfl
    intro D _
    unfold quadraticEdgeQuadrupleAbsWeight
    ring
  have hswapMiddle :
      (∑ A, ∑ B, ∑ C, ∑ D,
        quadraticEdgeQuadrupleAbsWeight a A B C D *
          (if IsCyclicEdgeQuadruple A C B D then 1 else 0)) =
        cyclicQuadraticEdgeMass a := by
    unfold cyclicQuadraticEdgeMass
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro B _
    apply Finset.sum_congr rfl
    intro C _
    apply Finset.sum_congr rfl
    intro D _
    unfold quadraticEdgeQuadrupleAbsWeight
    ring
  unfold distinctEvenQuadraticEdgeMass
  calc
    _ ≤ ∑ A, ∑ B, ∑ C, ∑ D,
        (quadraticEdgeQuadrupleAbsWeight a A B C D *
            (if IsCyclicEdgeQuadruple A B C D then 1 else 0) +
          quadraticEdgeQuadrupleAbsWeight a A B C D *
            (if IsCyclicEdgeQuadruple A B D C then 1 else 0) +
          quadraticEdgeQuadrupleAbsWeight a A B C D *
            (if IsCyclicEdgeQuadruple A C B D then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro B _
      apply Finset.sum_le_sum
      intro C _
      apply Finset.sum_le_sum
      intro D _
      exact distinctEvenEdgeTerm_le_three_cyclicOrderTerms a A B C D
    _ = cyclicQuadraticEdgeMass a + cyclicQuadraticEdgeMass a +
        cyclicQuadraticEdgeMass a := by
      simp only [Finset.sum_add_distrib]
      rw [hswapLast, hswapMiddle]
      rfl
    _ = 3 * cyclicQuadraticEdgeMass a := by
      ring

omit [Fintype I] in
/-- One term of the exact even-edge expansion is bounded by its paired and
distinct-even absolute contributions. -/
lemma quadraticEvenEdgeTerm_le_paired_add_distinct
    (a : Finset I → ℝ) (A B C D : Finset I) :
    quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
        quadraticEdgeCoeff a C * quadraticEdgeCoeff a D *
          (if (((A ∆ B) ∆ C) ∆ D) = ∅ then 1 else 0) ≤
      quadraticEdgeQuadrupleAbsWeight a A B C D *
          (if IsPairedEdgeQuadruple A B C D then 1 else 0) +
        quadraticEdgeQuadrupleAbsWeight a A B C D *
          (if IsDistinctEvenEdgeQuadruple A B C D then 1 else 0) := by
  by_cases heven : (((A ∆ B) ∆ C) ∆ D) = ∅
  · by_cases hAzero : quadraticEdgeCoeff a A = 0
    · simp [hAzero, quadraticEdgeQuadrupleAbsWeight]
    by_cases hBzero : quadraticEdgeCoeff a B = 0
    · simp [hBzero, quadraticEdgeQuadrupleAbsWeight]
    by_cases hCzero : quadraticEdgeCoeff a C = 0
    · simp [hCzero, quadraticEdgeQuadrupleAbsWeight]
    by_cases hDzero : quadraticEdgeCoeff a D = 0
    · simp [hDzero, quadraticEdgeQuadrupleAbsWeight]
    have hA := card_eq_two_of_quadraticEdgeCoeff_ne_zero hAzero
    have hB := card_eq_two_of_quadraticEdgeCoeff_ne_zero hBzero
    have hC := card_eq_two_of_quadraticEdgeCoeff_ne_zero hCzero
    have hD := card_eq_two_of_quadraticEdgeCoeff_ne_zero hDzero
    have habs :
        quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            quadraticEdgeCoeff a C * quadraticEdgeCoeff a D ≤
          quadraticEdgeQuadrupleAbsWeight a A B C D := by
      calc
        _ ≤ |quadraticEdgeCoeff a A * quadraticEdgeCoeff a B *
            quadraticEdgeCoeff a C * quadraticEdgeCoeff a D| := le_abs_self _
        _ = _ := by
          simp [quadraticEdgeQuadrupleAbsWeight, abs_mul]
    rcases paired_or_distinctEvenEdgeQuadruple hA hB hC hD heven with hpair | hdistinct
    · by_cases hother : IsDistinctEvenEdgeQuadruple A B C D
      · simp [heven, hpair, hother]
        have hweight : 0 ≤ quadraticEdgeQuadrupleAbsWeight a A B C D := by
          unfold quadraticEdgeQuadrupleAbsWeight
          positivity
        linarith
      · simp [heven, hpair, hother]
        exact habs
    · by_cases hother : IsPairedEdgeQuadruple A B C D
      · simp [heven, hdistinct, hother]
        have hweight : 0 ≤ quadraticEdgeQuadrupleAbsWeight a A B C D := by
          unfold quadraticEdgeQuadrupleAbsWeight
          positivity
        linarith
      · simp [heven, hdistinct, hother]
        exact habs
  · simp [heven]
    unfold quadraticEdgeQuadrupleAbsWeight
    positivity

/-- `E[Q⁴] ≤ 3 (∑ₑ aₑ²)² + distinctEvenQuadraticEdgeMass a`: the paired edge quadruples
contribute at most `3 (∑ₑ aₑ²)²`, and the rest is bounded by its absolute mass. -/
theorem avg_quadraticRademacher_fourth_le_pairing_add_distinct
    (a : Finset I → ℝ) :
    avg (fun x => quadraticRademacher a x ^ 4) ≤
      3 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 +
        distinctEvenQuadraticEdgeMass a := by
  rw [avg_quadraticRademacher_fourth_eq_evenEdgeSum]
  calc
    _ ≤ ∑ A, ∑ B, ∑ C, ∑ D,
        (quadraticEdgeQuadrupleAbsWeight a A B C D *
            (if IsPairedEdgeQuadruple A B C D then 1 else 0) +
          quadraticEdgeQuadrupleAbsWeight a A B C D *
            (if IsDistinctEvenEdgeQuadruple A B C D then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro B _
      apply Finset.sum_le_sum
      intro C _
      apply Finset.sum_le_sum
      intro D _
      exact quadraticEvenEdgeTerm_le_paired_add_distinct a A B C D
    _ = pairedQuadraticEdgeMass a +
        distinctEvenQuadraticEdgeMass a := by
      unfold pairedQuadraticEdgeMass distinctEvenQuadraticEdgeMass
      unfold quadraticEdgeQuadrupleAbsWeight
      simp only [Finset.sum_add_distrib]
    _ ≤ 3 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 +
        distinctEvenQuadraticEdgeMass a := by
      gcongr
      exact pairedQuadraticEdgeMass_le_three_mul_energy_sq a

end WalshExpansion

/-- Squared Frobenius mass of a finite real matrix. -/
def matrixSqMass (m : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, m i j ^ 2

/-- Squared Euclidean mass of the row-vector action `bᵀm`. -/
def matrixVectorSqMass (m : I → I → ℝ) (b : I → ℝ) : ℝ :=
  ∑ j, (∑ i, b i * m i j) ^ 2

/-- Frobenius control of a finite matrix acting on a real vector. -/
theorem matrixVectorSqMass_le_matrixSqMass_mul_sum_sq
    (m : I → I → ℝ) (b : I → ℝ) :
    matrixVectorSqMass m b ≤ matrixSqMass m * ∑ i, b i ^ 2 := by
  unfold matrixVectorSqMass
  calc
    (∑ j, (∑ i, b i * m i j) ^ 2) ≤
        ∑ j, (∑ i, b i ^ 2) * ∑ i, m i j ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun i => m i j)
    _ = (∑ i, b i ^ 2) * ∑ j, ∑ i, m i j ^ 2 := by
      rw [Finset.mul_sum]
    _ = matrixSqMass m * ∑ i, b i ^ 2 := by
      unfold matrixSqMass
      rw [Finset.sum_comm]
      ring

section QuadraticCoefficientMatrix

variable [DecidableEq I]

/-- The finite set of unordered two-element edges on the coordinate type. -/
def quadraticEdges : Finset (Finset I) :=
  Finset.univ.filter fun e => e.card = 2

/-- The unordered edge underlying an ordered pair of coordinates. -/
@[reducible] def orderedPairEdge (p : I × I) : Finset I :=
  {p.1, p.2}

/-- The ordered-pair fiber above one unordered edge. -/
def orderedPairEdgeFiber (e : Finset I) : Finset (I × I) :=
  Finset.univ.filter fun p => orderedPairEdge p = e

/-- Squared coefficient weight attached to an ordered pair. -/
def quadraticOrderedPairWeight (a : Finset I → ℝ) (p : I × I) : ℝ :=
  quadraticEdgeCoeff a (orderedPairEdge p) ^ 2

/-- The symmetric zero-diagonal matrix associated to a quadratic Fourier
coefficient family. -/
def quadraticCoeffMatrix (a : Finset I → ℝ) (i j : I) : ℝ :=
  quadraticEdgeCoeff a {i, j}

omit [Fintype I] in
/-- The quadratic coefficient matrix is symmetric. -/
lemma quadraticCoeffMatrix_symm (a : Finset I → ℝ) (i j : I) :
    quadraticCoeffMatrix a i j = quadraticCoeffMatrix a j i := by
  unfold quadraticCoeffMatrix
  rw [Finset.pair_comm]

omit [Fintype I] in
/-- The quadratic coefficient matrix has zero diagonal. -/
lemma quadraticCoeffMatrix_diag (a : Finset I → ℝ) (i : I) :
    quadraticCoeffMatrix a i i = 0 := by
  simp [quadraticCoeffMatrix, quadraticEdgeCoeff]

/-- The oriented length-two-path mass is exactly the squared norm of the
absolute quadratic coefficient matrix acting on the absolute linear
coefficient vector. -/
theorem mixedLengthTwoPathAbsMass_eq_matrixVectorSqMass
    (b : I → ℝ) (a : Finset I → ℝ) :
    mixedLengthTwoPathAbsMass b a =
      matrixVectorSqMass
        (fun i j => |quadraticCoeffMatrix a i j|) (fun i => |b i|) := by
  rw [mixedLengthTwoPathAbsMass_eq_vertexSum]
  unfold matrixVectorSqMass quadraticCoeffMatrix
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.pair_comm k j]
  ring

/-- A two-element unordered edge has exactly the two expected ordered-pair
representatives. -/
lemma orderedPairEdgeFiber_eq_pair {x y : I} (hxy : x ≠ y) :
    orderedPairEdgeFiber ({x, y} : Finset I) = {(x, y), (y, x)} := by
  ext p
  rcases p with ⟨i, j⟩
  simp only [orderedPairEdgeFiber, orderedPairEdge, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hi : i = x ∨ i = y := by
      have himem : i ∈ ({x, y} : Finset I) := by
        rw [← h]
        simp
      simpa [eq_comm] using himem
    have hj : j = x ∨ j = y := by
      have hjmem : j ∈ ({x, y} : Finset I) := by
        rw [← h]
        simp
      simpa [eq_comm] using hjmem
    rcases hi with hi | hi
    · rcases hj with hj | hj
      · subst i
        subst j
        exfalso
        apply hxy
        have hymem : y ∈ ({x} : Finset I) := by
          rw [show ({x} : Finset I) = {x, y} by simp at h ⊢; exact h]
          simp
        have hyx : y = x := by
          simpa using hymem
        exact hyx.symm
      · subst i
        subst j
        exact Or.inl rfl
    · rcases hj with hj | hj
      · subst i
        subst j
        exact Or.inr rfl
      · subst i
        subst j
        exfalso
        apply hxy
        have hxmem : x ∈ ({y} : Finset I) := by
          rw [show ({y} : Finset I) = {x, y} by simp at h ⊢; exact h]
          simp
        simpa [eq_comm] using hxmem
  · intro h
    rcases h with h | h
    · have hi : i = x := congrArg Prod.fst h
      have hj : j = y := congrArg Prod.snd h
      subst i
      subst j
      rfl
    · have hi : i = y := congrArg Prod.fst h
      have hj : j = x := congrArg Prod.snd h
      subst i
      subst j
      exact Finset.pair_comm y x

/-- Exact two-to-one normalization from unordered quadratic coefficients to
the Frobenius mass of their symmetric zero-diagonal matrix. -/
theorem matrixSqMass_quadraticCoeffMatrix (a : Finset I → ℝ) :
    matrixSqMass (quadraticCoeffMatrix a) =
      2 * ∑ e, quadraticEdgeCoeff a e ^ 2 := by
  have hpairSum :
      (∑ p : I × I, quadraticOrderedPairWeight a p) =
        ∑ e ∈ quadraticEdges,
          ∑ p ∈ orderedPairEdgeFiber e, quadraticOrderedPairWeight a p := by
    unfold orderedPairEdgeFiber
    rw [Finset.sum_fiberwise_eq_sum_filter]
    symm
    apply Finset.sum_subset
    · intro p hp
      simp only [Finset.mem_univ, Finset.mem_filter, quadraticEdges] at hp ⊢
    · intro p _ hnot
      have hcard : (orderedPairEdge p).card ≠ 2 := by
        intro hcard
        apply hnot
        simp [quadraticEdges, hcard]
      simp [quadraticOrderedPairWeight, quadraticEdgeCoeff, hcard]
  have hedgeFiber (e : Finset I) (he : e ∈ quadraticEdges) :
      (∑ p ∈ orderedPairEdgeFiber e, quadraticOrderedPairWeight a p) =
        2 * quadraticEdgeCoeff a e ^ 2 := by
    have hcard : e.card = 2 := by
      simpa [quadraticEdges] using he
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [orderedPairEdgeFiber_eq_pair hxy]
    simp [quadraticOrderedPairWeight, orderedPairEdge, Finset.pair_comm, hxy]
    ring
  have hedgeSum :
      (∑ e ∈ quadraticEdges, quadraticEdgeCoeff a e ^ 2) =
        ∑ e, quadraticEdgeCoeff a e ^ 2 := by
    apply Finset.sum_subset
    · intro e he
      simp [quadraticEdges] at he ⊢
    · intro e _ hnot
      have hcard : e.card ≠ 2 := by
        intro hcard
        apply hnot
        simp [quadraticEdges, hcard]
      simp [quadraticEdgeCoeff, hcard]
  calc
    matrixSqMass (quadraticCoeffMatrix a) =
        ∑ p : I × I, quadraticOrderedPairWeight a p := by
      unfold matrixSqMass quadraticCoeffMatrix quadraticOrderedPairWeight
      have hprod := Finset.sum_product (Finset.univ : Finset I)
        (Finset.univ : Finset I)
        (fun p : I × I => quadraticEdgeCoeff a (orderedPairEdge p) ^ 2)
      rw [Finset.univ_product_univ] at hprod
      convert hprod.symm using 1
    _ = ∑ e ∈ quadraticEdges,
          ∑ p ∈ orderedPairEdgeFiber e, quadraticOrderedPairWeight a p :=
      hpairSum
    _ = ∑ e ∈ quadraticEdges, 2 * quadraticEdgeCoeff a e ^ 2 := by
      apply Finset.sum_congr rfl
      intro e he
      exact hedgeFiber e he
    _ = 2 * ∑ e ∈ quadraticEdges, quadraticEdgeCoeff a e ^ 2 := by
      rw [Finset.mul_sum]
    _ = 2 * ∑ e, quadraticEdgeCoeff a e ^ 2 := by
      rw [hedgeSum]

/-- The quadratic coefficient matrix `M` satisfies `bᵀM²b ≤ 2 (∑ₑ aₑ²)(∑ᵢ bᵢ²)`. -/
theorem matrixVectorSqMass_quadraticCoeffMatrix_le_two_mul_energy
    (a : Finset I → ℝ) (b : I → ℝ) :
    matrixVectorSqMass (quadraticCoeffMatrix a) b ≤
      2 * (∑ e, quadraticEdgeCoeff a e ^ 2) * ∑ i, b i ^ 2 := by
  calc
    matrixVectorSqMass (quadraticCoeffMatrix a) b ≤
        matrixSqMass (quadraticCoeffMatrix a) * ∑ i, b i ^ 2 :=
      matrixVectorSqMass_le_matrixSqMass_mul_sum_sq _ _
    _ = (2 * ∑ e, quadraticEdgeCoeff a e ^ 2) * ∑ i, b i ^ 2 := by
      rw [matrixSqMass_quadraticCoeffMatrix]
    _ = 2 * (∑ e, quadraticEdgeCoeff a e ^ 2) * ∑ i, b i ^ 2 := by
      ring

/-- The absolute length-two-path contribution is at most twice the product of
the linear and quadratic energies. -/
theorem mixedLengthTwoPathAbsMass_le_two_mul_energy
    (b : I → ℝ) (a : Finset I → ℝ) :
    mixedLengthTwoPathAbsMass b a ≤
      2 * (∑ i, b i ^ 2) * ∑ e, quadraticEdgeCoeff a e ^ 2 := by
  have hmatrix :
      matrixSqMass (fun i j => |quadraticCoeffMatrix a i j|) =
        matrixSqMass (quadraticCoeffMatrix a) := by
    unfold matrixSqMass
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact sq_abs (quadraticCoeffMatrix a i j)
  have hvector : (∑ i, |b i| ^ 2) = ∑ i, b i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact sq_abs (b i)
  rw [mixedLengthTwoPathAbsMass_eq_matrixVectorSqMass]
  calc
    matrixVectorSqMass
          (fun i j => |quadraticCoeffMatrix a i j|) (fun i => |b i|) ≤
        matrixSqMass (fun i j => |quadraticCoeffMatrix a i j|) *
          ∑ i, |b i| ^ 2 :=
      matrixVectorSqMass_le_matrixSqMass_mul_sum_sq _ _
    _ = matrixSqMass (quadraticCoeffMatrix a) * ∑ i, b i ^ 2 := by
      rw [hmatrix, hvector]
    _ = (2 * ∑ e, quadraticEdgeCoeff a e ^ 2) * ∑ i, b i ^ 2 := by
      rw [matrixSqMass_quadraticCoeffMatrix]
    _ = 2 * (∑ i, b i ^ 2) * ∑ e, quadraticEdgeCoeff a e ^ 2 := by
      ring

/-- Sharp mixed estimate:
`E[L²Q²] ≤ 5 (∑ᵢ bᵢ²) (∑ₑ aₑ²)`. -/
theorem avg_linearRademacher_sq_mul_quadraticRademacher_sq_le_five_mul_energy
    (b : I → ℝ) (a : Finset I → ℝ) :
    avg (fun x => linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) ≤
      5 * (∑ i, b i ^ 2) * ∑ e, quadraticEdgeCoeff a e ^ 2 := by
  calc
    avg (fun x => linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) ≤
        mixedBaselineAbsMass b a + 2 * mixedLengthTwoPathAbsMass b a :=
      avg_linear_sq_mul_quadratic_sq_le_baseline_add_two_pathMass b a
    _ = (∑ i, b i ^ 2) * (∑ e, quadraticEdgeCoeff a e ^ 2) +
        2 * mixedLengthTwoPathAbsMass b a := by
      rw [mixedBaselineAbsMass_eq_energy_mul_energy]
    _ ≤ (∑ i, b i ^ 2) * (∑ e, quadraticEdgeCoeff a e ^ 2) +
        2 * (2 * (∑ i, b i ^ 2) * ∑ e, quadraticEdgeCoeff a e ^ 2) := by
      gcongr
      exact mixedLengthTwoPathAbsMass_le_two_mul_energy b a
    _ = 5 * (∑ i, b i ^ 2) * ∑ e, quadraticEdgeCoeff a e ^ 2 := by
      ring

end QuadraticCoefficientMatrix

/-- An entry of the square of a finite real matrix. -/
def matrixSquareEntry (m : I → I → ℝ) (i k : I) : ℝ :=
  ∑ j, m i j * m j k

/-- The ordered four-cycle sum `∑ m_ij m_jk m_kl m_li`, i.e. the trace of `m⁴`. -/
def matrixFourCycleSum (m : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, m i j * m j k * m k l * m l i

/-- For a symmetric matrix, the ordered four-cycle sum is the sum of the
squares of all entries of its square. -/
lemma matrixFourCycleSum_eq_sum_matrixSquareEntry_sq
    (m : I → I → ℝ) (hsymm : ∀ i j, m i j = m j i) :
    matrixFourCycleSum m = ∑ i, ∑ k, matrixSquareEntry m i k ^ 2 := by
  unfold matrixFourCycleSum matrixSquareEntry
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [show (∑ i, ∑ j, ∑ k, ∑ l, m i j * m j k * m k l * m l i) =
      ∑ i, ∑ k, ∑ j, ∑ l, m i j * m j k * m k l * m l i by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [hsymm i l, hsymm k l]
  ring

/-- The trace/Frobenius inequality used for the four-cycle contribution:
`tr(m⁴) ≤ tr(m²)²` for a finite real symmetric matrix. -/
theorem matrixFourCycleSum_le_matrixSqMass_sq
    (m : I → I → ℝ) (hsymm : ∀ i j, m i j = m j i) :
    matrixFourCycleSum m ≤ matrixSqMass m ^ 2 := by
  rw [matrixFourCycleSum_eq_sum_matrixSquareEntry_sq m hsymm]
  calc
    (∑ i, ∑ k, matrixSquareEntry m i k ^ 2) ≤
        ∑ i, ∑ k, (∑ j, m i j ^ 2) * ∑ j, m j k ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => m i j) (fun j => m j k)
    _ = (∑ i, ∑ j, m i j ^ 2) * (∑ k, ∑ j, m j k ^ 2) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ = matrixSqMass m ^ 2 := by
      have htranspose :
          (∑ k, ∑ j, m j k ^ 2) = ∑ i, ∑ j, m i j ^ 2 := by
        rw [Finset.sum_comm]
      rw [htranspose]
      simp [matrixSqMass, pow_two]

/-- Absolute-value form of the four-cycle bound. -/
theorem matrixAbsFourCycleSum_le_matrixSqMass_sq
    (m : I → I → ℝ) (hsymm : ∀ i j, m i j = m j i) :
    matrixFourCycleSum (fun i j => |m i j|) ≤ matrixSqMass m ^ 2 := by
  calc
    matrixFourCycleSum (fun i j => |m i j|) ≤
        matrixSqMass (fun i j => |m i j|) ^ 2 := by
      apply matrixFourCycleSum_le_matrixSqMass_sq
      intro i j
      rw [hsymm i j]
    _ = matrixSqMass m ^ 2 := by
      have hmass : matrixSqMass (fun i j => |m i j|) = matrixSqMass m := by
        unfold matrixSqMass
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact sq_abs (m i j)
      rw [hmass]

/-- Four vertices listed in cyclic order. -/
abbrev CycleVertexTuple (I : Type*) := I × I × I × I

/-- Four unordered edges listed in cyclic order. -/
abbrev CycleEdgeTuple (I : Type*) :=
  Finset I × Finset I × Finset I × Finset I

section CyclicMassReindex

variable [DecidableEq I]

/-- The four unordered edges traversed by a cyclic vertex tuple. -/
def cycleEdgeTuple : CycleVertexTuple I → CycleEdgeTuple I
  | (i, j, k, l) => ({i, j}, {j, k}, {k, l}, {l, i})

/-- Absolute coefficient product attached to a cyclic edge tuple. -/
def cycleEdgeTupleWeight (a : Finset I → ℝ) : CycleEdgeTuple I → ℝ
  | (A, B, C, D) => quadraticEdgeQuadrupleAbsWeight a A B C D

/-- Absolute matrix-entry product attached to a cyclic vertex tuple. -/
def cycleVertexTupleWeight (a : Finset I → ℝ) : CycleVertexTuple I → ℝ
  | (i, j, k, l) =>
      |quadraticCoeffMatrix a i j| * |quadraticCoeffMatrix a j k| *
        |quadraticCoeffMatrix a k l| * |quadraticCoeffMatrix a l i|

omit [Fintype I] in
/-- Vertex-tuple and edge-tuple weights agree under the cyclic edge map. -/
lemma cycleVertexTupleWeight_eq_edgeWeight
    (a : Finset I → ℝ) (v : CycleVertexTuple I) :
    cycleVertexTupleWeight a v = cycleEdgeTupleWeight a (cycleEdgeTuple v) := by
  rcases v with ⟨i, j, k, l⟩
  rfl

omit [Fintype I] in
/-- An edge quadruple is cyclic exactly when it has a preimage under the
cyclic vertex-to-edge map. -/
lemma isCyclicEdgeQuadruple_iff_exists_cycleVertexTuple
    (A B C D : Finset I) :
    IsCyclicEdgeQuadruple A B C D ↔
      ∃ v : CycleVertexTuple I, cycleEdgeTuple v = (A, B, C, D) := by
  constructor
  · rintro ⟨i, j, k, l, hA, hB, hC, hD⟩
    exact ⟨(i, j, k, l), by simp [cycleEdgeTuple, hA, hB, hC, hD]⟩
  · rintro ⟨⟨i, j, k, l⟩, h⟩
    simp only [cycleEdgeTuple, Prod.mk.injEq] at h
    rcases h with ⟨hA, hB, hC, hD⟩
    exact ⟨i, j, k, l, hA.symm, hB.symm, hC.symm, hD.symm⟩

/-- The cyclic edge mass is the weighted indicator that a cyclic edge tuple
has a vertex-tuple preimage. -/
lemma cyclicQuadraticEdgeMass_eq_cycleEdgeTupleSum (a : Finset I → ℝ) :
    cyclicQuadraticEdgeMass a =
      ∑ e : CycleEdgeTuple I,
        cycleEdgeTupleWeight a e *
          (if ∃ v : CycleVertexTuple I, cycleEdgeTuple v = e then 1 else 0) := by
  unfold cyclicQuadraticEdgeMass
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro D _
  rw [isCyclicEdgeQuadruple_iff_exists_cycleVertexTuple]
  simp [cycleEdgeTupleWeight]

/-- The indicator weight of a cyclic edge tuple is bounded by the total
weight of its nonempty vertex fiber. -/
lemma cycleEdgeTupleWeight_le_fiberSum
    (a : Finset I → ℝ) (e : CycleEdgeTuple I) :
    cycleEdgeTupleWeight a e *
        (if ∃ v : CycleVertexTuple I, cycleEdgeTuple v = e then 1 else 0) ≤
      ∑ v : {v : CycleVertexTuple I // cycleEdgeTuple v = e},
        cycleVertexTupleWeight a v.1 := by
  by_cases hex : ∃ v : CycleVertexTuple I, cycleEdgeTuple v = e
  · rw [ite_eq_left hex, mul_one]
    obtain ⟨v, hv⟩ := hex
    have hsingle :
        cycleVertexTupleWeight a v ≤
          ∑ w : {w : CycleVertexTuple I // cycleEdgeTuple w = e},
            cycleVertexTupleWeight a w.1 := by
      have hs := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun w : {w : CycleVertexTuple I // cycleEdgeTuple w = e} =>
          cycleVertexTupleWeight a w.1)
        (fun w _ => by
          unfold cycleVertexTupleWeight
          rcases w.1 with ⟨i, j, k, l⟩
          positivity)
        (Finset.mem_univ ⟨v, hv⟩)
      simpa using hs
    rw [cycleVertexTupleWeight_eq_edgeWeight, hv] at hsingle
    exact hsingle
  · rw [ite_eq_right hex, mul_zero]
    apply Finset.sum_nonneg
    intro v _
    unfold cycleVertexTupleWeight
    rcases v.1 with ⟨i, j, k, l⟩
    positivity

/-- Summing vertex-tuple weights is exactly the absolute matrix four-cycle
sum. -/
lemma sum_cycleVertexTupleWeight_eq_matrixFourCycleSum
    (a : Finset I → ℝ) :
    (∑ v : CycleVertexTuple I, cycleVertexTupleWeight a v) =
      matrixFourCycleSum (fun i j => |quadraticCoeffMatrix a i j|) := by
  unfold matrixFourCycleSum
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- The cyclically ordered edge mass is at most the four-cycle sum (trace of the fourth power)
of the entrywise absolute value of the quadratic coefficient matrix. -/
theorem cyclicQuadraticEdgeMass_le_matrixFourCycleSum
    (a : Finset I → ℝ) :
    cyclicQuadraticEdgeMass a ≤
      matrixFourCycleSum (fun i j => |quadraticCoeffMatrix a i j|) := by
  rw [cyclicQuadraticEdgeMass_eq_cycleEdgeTupleSum,
    ← sum_cycleVertexTupleWeight_eq_matrixFourCycleSum]
  calc
    _ ≤ ∑ e : CycleEdgeTuple I,
        ∑ v : {v : CycleVertexTuple I // cycleEdgeTuple v = e},
          cycleVertexTupleWeight a v.1 := by
      apply Finset.sum_le_sum
      intro e _
      exact cycleEdgeTupleWeight_le_fiberSum a e
    _ = ∑ v : CycleVertexTuple I, cycleVertexTupleWeight a v :=
      Fintype.sum_fiberwise cycleEdgeTuple (cycleVertexTupleWeight a)

end CyclicMassReindex

section QuadraticCoefficientCycleBound

variable [DecidableEq I]

/-- The absolute four-cycle mass of the quadratic coefficient matrix is at
most four times the squared unordered-edge energy. -/
theorem quadraticCoeffMatrix_absFourCycleSum_le_four_mul_energy_sq
    (a : Finset I → ℝ) :
    matrixFourCycleSum (fun i j => |quadraticCoeffMatrix a i j|) ≤
      4 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
  calc
    matrixFourCycleSum (fun i j => |quadraticCoeffMatrix a i j|) ≤
        matrixSqMass (quadraticCoeffMatrix a) ^ 2 := by
      exact matrixAbsFourCycleSum_le_matrixSqMass_sq
        (quadraticCoeffMatrix a) (quadraticCoeffMatrix_symm a)
    _ = (2 * ∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
      rw [matrixSqMass_quadraticCoeffMatrix]
    _ = 4 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
      ring

/-- The mass of the distinct even edge quadruples is at most `12 (∑ₑ aₑ²)²`. -/
theorem distinctEvenQuadraticEdgeMass_le_twelve_mul_energy_sq
    (a : Finset I → ℝ) :
    distinctEvenQuadraticEdgeMass a ≤
      12 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
  calc
    distinctEvenQuadraticEdgeMass a ≤ 3 * cyclicQuadraticEdgeMass a :=
      distinctEvenQuadraticEdgeMass_le_three_mul_cyclicMass a
    _ ≤ 3 * matrixFourCycleSum (fun i j => |quadraticCoeffMatrix a i j|) := by
      gcongr
      exact cyclicQuadraticEdgeMass_le_matrixFourCycleSum a
    _ ≤ 3 * (4 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2) := by
      gcongr
      exact quadraticCoeffMatrix_absFourCycleSum_le_four_mul_energy_sq a
    _ = 12 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
      ring

/-- Sharp homogeneous quadratic Rademacher fourth-moment bound:
`E[Q⁴] ≤ 15 E[Q²]²`. -/
theorem avg_quadraticRademacher_fourth_le_fifteen_mul_energy_sq
    (a : Finset I → ℝ) :
    avg (fun x => quadraticRademacher a x ^ 4) ≤
      15 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
  calc
    avg (fun x => quadraticRademacher a x ^ 4) ≤
        3 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 +
          distinctEvenQuadraticEdgeMass a :=
      avg_quadraticRademacher_fourth_le_pairing_add_distinct a
    _ ≤ 3 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 +
        12 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
      gcongr
      exact distinctEvenQuadraticEdgeMass_le_twelve_mul_energy_sq a
    _ = 15 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
      ring

end QuadraticCoefficientCycleBound

section DegreeTwoAssembly

/-- Second moment of `P = L + Q`: `E[P²] = ∑ᵢ bᵢ² + ∑ₑ aₑ²`. -/
theorem avg_degreeTwoRademacher_sq {n : ℕ}
    (b : Fin n → ℝ) (a : Finset (Fin n) → ℝ) :
    avg (fun x => degreeTwoRademacher b a x ^ 2) =
      (∑ i, b i ^ 2) + ∑ e, quadraticEdgeCoeff a e ^ 2 := by
  have hcross := avg_linearRademacher_mul_quadraticRademacher_eq_zero b a
  calc
    avg (fun x => degreeTwoRademacher b a x ^ 2) =
        avg (fun x =>
          linearRademacher b x ^ 2 +
            2 * (linearRademacher b x * quadraticRademacher a x) +
            quadraticRademacher a x ^ 2) := by
      congr 1
      funext x
      unfold degreeTwoRademacher
      ring
    _ = avg (fun x => linearRademacher b x ^ 2) +
        2 * avg (fun x => linearRademacher b x * quadraticRademacher a x) +
        avg (fun x => quadraticRademacher a x ^ 2) := by
      unfold avg
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = (∑ i, b i ^ 2) + ∑ e, quadraticEdgeCoeff a e ^ 2 := by
      rw [avg_linearRademacher_sq, hcross, avg_quadraticRademacher_sq]
      ring

/-- Fourth-moment expansion of `P = L + Q` after the odd cross terms vanish:
`E[P⁴] = E[L⁴] + 6 E[L²Q²] + E[Q⁴]`. -/
theorem avg_degreeTwoRademacher_fourth_eq {n : ℕ}
    (b : Fin n → ℝ) (a : Finset (Fin n) → ℝ) :
    avg (fun x => degreeTwoRademacher b a x ^ 4) =
      avg (fun x => linearRademacher b x ^ 4) +
        6 * avg (fun x =>
          linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) +
        avg (fun x => quadraticRademacher a x ^ 4) := by
  have hlinearCubic :=
    avg_linearRademacher_cubed_mul_quadraticRademacher_eq_zero b a
  have hquadraticCubic :=
    avg_linearRademacher_mul_quadraticRademacher_cubed_eq_zero b a
  calc
    avg (fun x => degreeTwoRademacher b a x ^ 4) =
        avg (fun x =>
          linearRademacher b x ^ 4 +
            4 * (linearRademacher b x ^ 3 * quadraticRademacher a x) +
            6 * (linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) +
            4 * (linearRademacher b x * quadraticRademacher a x ^ 3) +
            quadraticRademacher a x ^ 4) := by
      congr 1
      funext x
      unfold degreeTwoRademacher
      ring
    _ =
        avg (fun x => linearRademacher b x ^ 4) +
          4 * avg (fun x =>
            linearRademacher b x ^ 3 * quadraticRademacher a x) +
          6 * avg (fun x =>
            linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) +
          4 * avg (fun x =>
            linearRademacher b x * quadraticRademacher a x ^ 3) +
          avg (fun x => quadraticRademacher a x ^ 4) := by
      unfold avg
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [hlinearCubic, hquadraticCubic]
      ring

/-- Coefficient form of the degree-two fourth-moment bound:
`E[P⁴] ≤ 15 (∑ᵢ bᵢ² + ∑ₑ aₑ²)²`. -/
theorem avg_degreeTwoRademacher_fourth_le_fifteen_mul_energy_sq {n : ℕ}
    (b : Fin n → ℝ) (a : Finset (Fin n) → ℝ) :
    avg (fun x => degreeTwoRademacher b a x ^ 4) ≤
      15 * ((∑ i, b i ^ 2) + ∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
  rw [avg_degreeTwoRademacher_fourth_eq]
  calc
    avg (fun x => linearRademacher b x ^ 4) +
          6 * avg (fun x =>
            linearRademacher b x ^ 2 * quadraticRademacher a x ^ 2) +
          avg (fun x => quadraticRademacher a x ^ 4) ≤
        3 * (∑ i, b i ^ 2) ^ 2 +
          6 * (5 * (∑ i, b i ^ 2) *
            ∑ e, quadraticEdgeCoeff a e ^ 2) +
          15 * (∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
      gcongr
      · exact avg_linearRademacher_fourth_le b
      · exact
          avg_linearRademacher_sq_mul_quadraticRademacher_sq_le_five_mul_energy
            b a
      · exact avg_quadraticRademacher_fourth_le_fifteen_mul_energy_sq a
    _ ≤ 15 * ((∑ i, b i ^ 2) +
        ∑ e, quadraticEdgeCoeff a e ^ 2) ^ 2 := by
      have hsq : 0 ≤ (∑ i, b i ^ 2) ^ 2 := sq_nonneg _
      nlinarith

/-- Every zero-constant multilinear Rademacher polynomial `P` of degree at most two satisfies
`E[P⁴] ≤ 15 (E[P²])²`. -/
theorem avg_degreeTwoRademacher_fourth_le_fifteen_mul_secondMoment_sq {n : ℕ}
    (b : Fin n → ℝ) (a : Finset (Fin n) → ℝ) :
    avg (fun x => degreeTwoRademacher b a x ^ 4) ≤
      15 * avg (fun x => degreeTwoRademacher b a x ^ 2) ^ 2 := by
  rw [avg_degreeTwoRademacher_sq]
  exact avg_degreeTwoRademacher_fourth_le_fifteen_mul_energy_sq b a

end DegreeTwoAssembly

end

end Boolean.Cube
