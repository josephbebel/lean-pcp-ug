import ForMathlib.LinearAlgebra.Matrix.MarginalExt
import Probability.Average.Lemmas
import Slice.FKN.TranspositionAction

/-!
# A basis of centered degree-one functions on a multislice

The constant term in the double-centered normal form is the uniform
average. The rectangle functions form a basis of the mean-zero degree-one
subspace, with one element for each nondistinguished coordinate and color.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- The marginal probability of a color at any coordinate is its proportion
in the multislice. -/
theorem avg_coordIndicator (hsum : ∑ i, κ i = n) (j : Fin n) (i : Fin c) :
    Probability.avg (coordIndicator (κ := κ) j i) = (κ i : ℝ) / (n : ℝ) := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have equal (k : Fin n) : Probability.avg (coordIndicator (κ := κ) k i) =
      Probability.avg (coordIndicator (κ := κ) j i) := by
    have h := Probability.avg_equiv (transposeCoordsEquiv (κ := κ) j k)
      (coordIndicator (κ := κ) j i)
    convert h using 2
    funext u
    simp [transposeCoordsEquiv, transposeCoords, permAction, coordIndicator]
  have htotal : (∑ k : Fin n, Probability.avg (coordIndicator (κ := κ) k i)) = (κ i : ℝ) := by
    rw [← Probability.avg_sum_comm]
    simp only [sum_coordIndicator_coord, Probability.avg_const]
  simp only [equal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  apply (eq_div_iff hnR).2
  simpa only [mul_comm] using htotal

/-- The coordinate-indicator sum in the double-centered normal form has zero
average. Only its column sums are needed for this conclusion. -/
theorem avg_coordIndicator_sum_eq_zero (hsum : ∑ i, κ i = n) (a : Fin n → Fin c → ℝ)
    (hcol : ∀ i, ∑ j, a j i = 0) :
    Probability.avg (fun u : Multislice n c κ => ∑ j, ∑ i, a j i * coordIndicator j i u) = 0 := by
  simp only [Probability.avg_sum_comm, Probability.avg_mul_left, avg_coordIndicator hsum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]

theorem degreeOne_normalForm_avg (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i)
    {f : Multislice n c κ → ℝ} (hf : IsDegreeOne f) :
    ∃ a : Fin n → Fin c → ℝ, (∀ j, ∑ i, a j i = 0) ∧ (∀ i, ∑ j, a j i = 0) ∧
      f = fun u => Probability.avg f + ∑ j, ∑ i, a j i * coordIndicator j i u := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  obtain ⟨⟨k, a⟩, hrow, hcol, hrepr⟩ := degreeOne_normalForm_exists f hf hsum hpos
  have havg : Probability.avg f = k := calc
    Probability.avg f =
        Probability.avg (fun u : Multislice n c κ => k + ∑ j, ∑ i, a j i * coordIndicator j i u) :=
      congrArg Probability.avg hrepr
    _ = k := by
      rw [Probability.avg_const_add, avg_coordIndicator_sum_eq_zero hsum a hcol, add_zero]
  exact ⟨a, hrow, hcol, by rw [havg]; exact hrepr⟩

/-- The coefficient of a rectangle in the expansion of a doubly centered
matrix is its entry at that rectangle's nondistinguished corner. -/
theorem rectangleAggregateCoeff_eq (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (a : Fin n → Fin c → ℝ) (hrow : ∀ j, ∑ i, a j i = 0) (hcol : ∀ i, ∑ j, a j i = 0) :
    rectangleAggregateCoeff κ hn hc
      (fun p => a (predFin (n := n) κ n (by omega) p.1)
        (predFin (n := n) κ c hc p.2)) = a := by
  let g : Fin (n - 1) × Fin (c - 1) → ℝ :=
    fun p => a (predFin (n := n) κ n (by omega) p.1) (predFin (n := n) κ c hc p.2)
  change rectangleAggregateCoeff κ hn hc g = a
  apply Matrix.eq_of_eq_off_row_col_of_sum_eq (lastFin (n := n) κ n (by omega))
    (lastFin (n := n) κ c (by omega))
  · intro j
    rw [rectangleAggregateCoeff_row_sum, hrow]
  · intro i
    rw [rectangleAggregateCoeff_col_sum, hcol]
  · intro j i hj hi
    have lt_last {m : ℕ} (hm : 0 < m) (x : Fin m) (hx : x ≠ lastFin (n := n) κ m hm) :
        x.val < m - 1 := by
      have hne : x.val ≠ m - 1 := fun h => hx (Fin.ext h)
      have := x.isLt
      omega
    let p : Fin (n - 1) × Fin (c - 1) :=
      (⟨j.val, lt_last _ j hj⟩, ⟨i.val, lt_last _ i hi⟩)
    change rectangleAggregateCoeff κ hn hc g (predFin (n := n) κ n (by omega) p.1)
      (predFin (n := n) κ c hc p.2) = g p
    unfold rectangleAggregateCoeff
    simp only [rectangleCoeff_top_left, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

/-- Every real degree-one function is its mean plus a linear combination of
the rectangle functions. -/
theorem degreeOne_eq_avg_add_rectangles (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i)
    {f : Multislice n c κ → ℝ} (hf : IsDegreeOne f) :
    ∃ g : Fin (n - 1) × Fin (c - 1) → ℝ,
      f = fun u => Probability.avg f + ∑ p, g p * rectangleReal κ hn hc p.1 p.2 u := by
  obtain ⟨a, hrow, hcol, hrepr⟩ := degreeOne_normalForm_avg hsum hpos hf
  let g : Fin (n - 1) × Fin (c - 1) → ℝ :=
    fun p => a (predFin (n := n) κ n (by omega) p.1) (predFin (n := n) κ c hc p.2)
  have hrect := rectangleAggregate_repr κ hn hc g
  have hcoeff : rectangleAggregateCoeff κ hn hc g = a :=
    rectangleAggregateCoeff_eq κ hn hc a hrow hcol
  rw [hcoeff] at hrect
  refine ⟨g, funext fun u => ?_⟩
  rw [congrFun hrepr u, congrFun hrect u]

/-- The real span of the rectangle functions on a multislice. -/
def rectangleRealSpan (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c) :
    Submodule ℝ (Multislice n c κ → ℝ) :=
  Submodule.span ℝ (Set.range (fun p : Fin (n - 1) × Fin (c - 1) =>
    rectangleReal κ hn hc p.1 p.2))

/-- The rectangle functions span precisely the mean-zero degree-one functions. -/
theorem mem_rectangleRealSpan_iff (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) (f : Multislice n c κ → ℝ) :
    f ∈ rectangleRealSpan κ hn hc ↔ IsDegreeOne f ∧ Probability.avg f = 0 := by
  rw [rectangleRealSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, rfl⟩
    have hrepr : (∑ p : Fin (n - 1) × Fin (c - 1), g p • rectangleReal κ hn hc p.1 p.2) =
        (fun u => ∑ j, ∑ i, rectangleAggregateCoeff κ hn hc g j i *
          coordIndicator j i u) := by
      funext u
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun (rectangleAggregate_repr κ hn hc g) u
    rw [hrepr]
    exact ⟨⟨0, rectangleAggregateCoeff κ hn hc g, by simp⟩, avg_coordIndicator_sum_eq_zero hsum _
      (rectangleAggregateCoeff_col_sum κ hn hc g)⟩
  · rintro ⟨hf, havg⟩
    obtain ⟨g, hg⟩ := degreeOne_eq_avg_add_rectangles κ hn hc hsum hpos hf
    refine ⟨g, ?_⟩
    rw [havg] at hg
    funext u
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_add] using
      (congrFun hg u).symm

/-- The rectangle basis of the real mean-zero degree-one subspace. -/
def rectangleRealBasis (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) :
    Module.Basis (Fin (n - 1) × Fin (c - 1)) ℝ (rectangleRealSpan κ hn hc) :=
  Module.Basis.span (rectangleReal_linearIndependent κ hn hc hsum hpos)

theorem finrank_rectangleRealSpan (κ : Fin c → ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i) :
    Module.finrank ℝ (rectangleRealSpan κ hn hc) = (n - 1) * (c - 1) := by
  rw [Module.finrank_eq_card_basis (rectangleRealBasis κ hn hc hsum hpos)]
  simp

end Slice.FKN
