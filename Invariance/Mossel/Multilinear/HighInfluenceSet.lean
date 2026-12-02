import Invariance.Mossel.Multilinear.Influence

/-!
# Coordinates of large low-degree influence

This file proves the counting step used in the relaxed-influence part of Mossel, "Gaussian
bounds for noise correlation of functions" (Section 6.4): by Proposition 3.8, the set of
coordinates whose degree-`≤ d` influence exceeds `τ > 0` has at most `d Var(Q) / τ` elements.
This is proved for scalar and for vector-valued polynomials. For two polynomials, the file also
shows that these sets are disjoint when at every coordinate the smaller of the two influences is
at most `τ`, and, in the vector case, that the union of the two sets has at most `2d/τ` elements
when both polynomials have variance at most `1`.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

theorem finset_card_mul_le_sum_of_le
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) {τ : ℝ}
    (hlarge : ∀ i ∈ s, τ ≤ w i) :
    (s.card : ℝ) * τ ≤ ∑ i ∈ s, w i := by
  calc
    (s.card : ℝ) * τ = ∑ i ∈ s, τ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, w i := by
      exact Finset.sum_le_sum hlarge

theorem finset_sum_le_univ_sum_of_nonneg
    {ι : Type*} [Fintype ι] (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i : ι, 0 ≤ w i) :
    ∑ i ∈ s, w i ≤ ∑ i : ι, w i := by
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by
      intro i hi
      simp)
    (by
      intro i _hi _hnot
      exact hw i)

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

theorem lowDegreeInfluence_mono {d e : ℕ} (hde : d ≤ e) (i : Fin n) :
    Q.lowDegreeInfluence d i ≤ Q.lowDegreeInfluence e i := by
  unfold lowDegreeInfluence
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hd : Q.degree σ ≤ d ∧ σ i ≠ 0
    · have he : Q.degree σ ≤ e ∧ σ i ≠ 0 := ⟨hd.1.trans hde, hd.2⟩
      simp [hd, he]
    · by_cases he : Q.degree σ ≤ e ∧ σ i ≠ 0
      · rw [ite_eq_right hd, ite_eq_left he]
        exact Q.coeffSq_nonneg σ
      · simp [hd, he]

/-- Coordinates whose degree-`≤ d` influence is larger than `τ`. -/
def highLowDegreeInfluenceSet (d : ℕ) (τ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => τ < Q.lowDegreeInfluence d i

theorem mem_highLowDegreeInfluenceSet_iff
    {d : ℕ} {τ : ℝ} {i : Fin n} :
    i ∈ Q.highLowDegreeInfluenceSet d τ ↔
      τ < Q.lowDegreeInfluence d i := by
  simp [highLowDegreeInfluenceSet]

theorem highLowDegreeInfluenceSet_card_mul_threshold_le_sum
    (d : ℕ) (τ : ℝ) :
    ((Q.highLowDegreeInfluenceSet d τ).card : ℝ) * τ
      ≤ ∑ i : Fin n, Q.lowDegreeInfluence d i := by
  have hlarge :
      ∀ i ∈ Q.highLowDegreeInfluenceSet d τ,
        τ ≤ Q.lowDegreeInfluence d i := by
    intro i hi
    exact le_of_lt ((Q.mem_highLowDegreeInfluenceSet_iff).mp hi)
  have hsubset :=
    finset_card_mul_le_sum_of_le
      (Q.highLowDegreeInfluenceSet d τ)
      (fun i : Fin n => Q.lowDegreeInfluence d i)
      hlarge
  exact hsubset.trans
    (finset_sum_le_univ_sum_of_nonneg
      (Q.highLowDegreeInfluenceSet d τ)
      (fun i : Fin n => Q.lowDegreeInfluence d i)
      (fun i => Q.lowDegreeInfluence_nonneg d i))

/--
Proposition 3.8 applied to counting: if `H` is the set of coordinates with degree-`≤ d`
influence greater than `τ`, then `|H| τ ≤ d Var(Q)`.
-/
theorem highLowDegreeInfluenceSet_card_mul_threshold_le_degree_mul_variance
    (d : ℕ) (τ : ℝ) :
    ((Q.highLowDegreeInfluenceSet d τ).card : ℝ) * τ
      ≤ (d : ℝ) * Q.variance := by
  exact (Q.highLowDegreeInfluenceSet_card_mul_threshold_le_sum d τ).trans
    (Q.sum_lowDegreeInfluence_le_degree_mul_variance d)

theorem highLowDegreeInfluenceSet_card_le_degree_mul_variance_div
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((Q.highLowDegreeInfluenceSet d τ).card : ℝ)
      ≤ ((d : ℝ) * Q.variance) / τ := by
  rw [le_div_iff₀ hτ]
  exact Q.highLowDegreeInfluenceSet_card_mul_threshold_le_degree_mul_variance d τ

theorem highLowDegreeInfluenceSet_card_le_degree_div_of_variance_le_one
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (hvar : Q.variance ≤ 1) :
    ((Q.highLowDegreeInfluenceSet d τ).card : ℝ) ≤ (d : ℝ) / τ := by
  have hbase := Q.highLowDegreeInfluenceSet_card_le_degree_mul_variance_div d hτ
  have hmul : (d : ℝ) * Q.variance ≤ (d : ℝ) * 1 := by
    exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d)
  have hdiv :
      ((d : ℝ) * Q.variance) / τ ≤ ((d : ℝ) * 1) / τ :=
    div_le_div_of_nonneg_right hmul (le_of_lt hτ)
  exact hbase.trans (by simpa using hdiv)

theorem disjoint_highLowDegreeInfluenceSet_of_min_le
    (P R : MultilinearCoefficientModel n m) (d : ℕ) {τ : ℝ}
    (hmin : ∀ i : Fin n,
      min (P.lowDegreeInfluence d i) (R.lowDegreeInfluence d i) ≤ τ) :
    Disjoint (P.highLowDegreeInfluenceSet d τ)
      (R.highLowDegreeInfluenceSet d τ) := by
  apply Finset.disjoint_left.mpr
  intro i hiP hiR
  have hP : τ < P.lowDegreeInfluence d i :=
    (P.mem_highLowDegreeInfluenceSet_iff).mp hiP
  have hR : τ < R.lowDegreeInfluence d i :=
    (R.mem_highLowDegreeInfluenceSet_iff).mp hiR
  have hlt : τ < min (P.lowDegreeInfluence d i) (R.lowDegreeInfluence d i) :=
    lt_min hP hR
  exact not_lt_of_ge (hmin i) hlt

theorem disjoint_highLowDegreeInfluenceSet_of_min_higherDegree_le
    (P R : MultilinearCoefficientModel n m) {d e : ℕ} (hde : d ≤ e)
    {τ τ' : ℝ} (hτ : τ' ≤ τ)
    (hmin : ∀ i : Fin n,
      min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) ≤ τ') :
    Disjoint (P.highLowDegreeInfluenceSet d τ)
      (R.highLowDegreeInfluenceSet d τ) := by
  apply Finset.disjoint_left.mpr
  intro i hiP hiR
  have hP : τ < P.lowDegreeInfluence d i :=
    (P.mem_highLowDegreeInfluenceSet_iff).mp hiP
  have hR : τ < R.lowDegreeInfluence d i :=
    (R.mem_highLowDegreeInfluenceSet_iff).mp hiR
  have hP_e : τ < P.lowDegreeInfluence e i :=
    hP.trans_le (P.lowDegreeInfluence_mono hde i)
  have hR_e : τ < R.lowDegreeInfluence e i :=
    hR.trans_le (R.lowDegreeInfluence_mono hde i)
  have hlt : τ < min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) :=
    lt_min hP_e hR_e
  exact not_lt_of_ge ((hmin i).trans hτ) hlt

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

theorem lowDegreeInfluence_mono {d e : ℕ} (hde : d ≤ e) (i : Fin n) :
    Q.lowDegreeInfluence d i ≤ Q.lowDegreeInfluence e i := by
  unfold lowDegreeInfluence
  exact Finset.sum_le_sum fun j _hj =>
    (Q.coord j).lowDegreeInfluence_mono hde i

/-- Coordinates whose vector degree-`≤ d` influence is larger than `τ`. -/
def highLowDegreeInfluenceSet (d : ℕ) (τ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => τ < Q.lowDegreeInfluence d i

theorem mem_highLowDegreeInfluenceSet_iff
    {d : ℕ} {τ : ℝ} {i : Fin n} :
    i ∈ Q.highLowDegreeInfluenceSet d τ ↔
      τ < Q.lowDegreeInfluence d i := by
  simp [highLowDegreeInfluenceSet]

theorem highLowDegreeInfluenceSet_card_mul_threshold_le_sum
    (d : ℕ) (τ : ℝ) :
    ((Q.highLowDegreeInfluenceSet d τ).card : ℝ) * τ
      ≤ ∑ i : Fin n, Q.lowDegreeInfluence d i := by
  have hlarge :
      ∀ i ∈ Q.highLowDegreeInfluenceSet d τ,
        τ ≤ Q.lowDegreeInfluence d i := by
    intro i hi
    exact le_of_lt ((Q.mem_highLowDegreeInfluenceSet_iff).mp hi)
  have hsubset :=
    finset_card_mul_le_sum_of_le
      (Q.highLowDegreeInfluenceSet d τ)
      (fun i : Fin n => Q.lowDegreeInfluence d i)
      hlarge
  exact hsubset.trans
    (finset_sum_le_univ_sum_of_nonneg
      (Q.highLowDegreeInfluenceSet d τ)
      (fun i : Fin n => Q.lowDegreeInfluence d i)
      (fun i => Q.lowDegreeInfluence_nonneg d i))

/--
Proposition 3.8 applied to counting, for vector-valued `Q`: if `H` is the set of coordinates on
which the degree-`≤ d` influence of `Q` (summed over the vector coordinates) exceeds `τ`, then
`|H| τ ≤ d Var(Q)`.
-/
theorem highLowDegreeInfluenceSet_card_mul_threshold_le_degree_mul_variance
    (d : ℕ) (τ : ℝ) :
    ((Q.highLowDegreeInfluenceSet d τ).card : ℝ) * τ
      ≤ (d : ℝ) * Q.variance := by
  exact (Q.highLowDegreeInfluenceSet_card_mul_threshold_le_sum d τ).trans
    (Q.sum_lowDegreeInfluence_le_degree_mul_variance d)

theorem highLowDegreeInfluenceSet_card_le_degree_mul_variance_div
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((Q.highLowDegreeInfluenceSet d τ).card : ℝ)
      ≤ ((d : ℝ) * Q.variance) / τ := by
  rw [le_div_iff₀ hτ]
  exact Q.highLowDegreeInfluenceSet_card_mul_threshold_le_degree_mul_variance d τ

theorem highLowDegreeInfluenceSet_card_le_degree_div_of_variance_le_one
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (hvar : Q.variance ≤ 1) :
    ((Q.highLowDegreeInfluenceSet d τ).card : ℝ) ≤ (d : ℝ) / τ := by
  have hbase := Q.highLowDegreeInfluenceSet_card_le_degree_mul_variance_div d hτ
  have hmul : (d : ℝ) * Q.variance ≤ (d : ℝ) * 1 := by
    exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d)
  have hdiv :
      ((d : ℝ) * Q.variance) / τ ≤ ((d : ℝ) * 1) / τ :=
    div_le_div_of_nonneg_right hmul (le_of_lt hτ)
  exact hbase.trans (by simpa using hdiv)

theorem highLowDegreeInfluenceSet_union_card_le_two_mul_degree_div
    (P R : VectorMultilinearCoefficientModel n m k)
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hPvar : P.variance ≤ 1) (hRvar : R.variance ≤ 1) :
    (((P.highLowDegreeInfluenceSet d τ) ∪
        (R.highLowDegreeInfluenceSet d τ)).card : ℝ)
      ≤ 2 * (d : ℝ) / τ := by
  have hcard_nat :
      ((P.highLowDegreeInfluenceSet d τ) ∪
          (R.highLowDegreeInfluenceSet d τ)).card
        ≤
      (P.highLowDegreeInfluenceSet d τ).card +
        (R.highLowDegreeInfluenceSet d τ).card :=
    Finset.card_union_le _ _
  have hcard :
      (((P.highLowDegreeInfluenceSet d τ) ∪
          (R.highLowDegreeInfluenceSet d τ)).card : ℝ)
        ≤
      ((P.highLowDegreeInfluenceSet d τ).card : ℝ) +
        ((R.highLowDegreeInfluenceSet d τ).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hP :=
    P.highLowDegreeInfluenceSet_card_le_degree_div_of_variance_le_one d hτ hPvar
  have hR :=
    R.highLowDegreeInfluenceSet_card_le_degree_div_of_variance_le_one d hτ hRvar
  calc
    (((P.highLowDegreeInfluenceSet d τ) ∪
        (R.highLowDegreeInfluenceSet d τ)).card : ℝ)
        ≤
      ((P.highLowDegreeInfluenceSet d τ).card : ℝ) +
        ((R.highLowDegreeInfluenceSet d τ).card : ℝ) := hcard
    _ ≤ (d : ℝ) / τ + (d : ℝ) / τ := add_le_add hP hR
    _ = 2 * (d : ℝ) / τ := by
      ring

theorem disjoint_highLowDegreeInfluenceSet_of_min_le
    (P R : VectorMultilinearCoefficientModel n m k) (d : ℕ) {τ : ℝ}
    (hmin : ∀ i : Fin n,
      min (P.lowDegreeInfluence d i) (R.lowDegreeInfluence d i) ≤ τ) :
    Disjoint (P.highLowDegreeInfluenceSet d τ)
      (R.highLowDegreeInfluenceSet d τ) := by
  apply Finset.disjoint_left.mpr
  intro i hiP hiR
  have hP : τ < P.lowDegreeInfluence d i :=
    (P.mem_highLowDegreeInfluenceSet_iff).mp hiP
  have hR : τ < R.lowDegreeInfluence d i :=
    (R.mem_highLowDegreeInfluenceSet_iff).mp hiR
  have hlt : τ < min (P.lowDegreeInfluence d i) (R.lowDegreeInfluence d i) :=
    lt_min hP hR
  exact not_lt_of_ge (hmin i) hlt

theorem disjoint_highLowDegreeInfluenceSet_of_min_higherDegree_le
    (P R : VectorMultilinearCoefficientModel n m k) {d e : ℕ} (hde : d ≤ e)
    {τ τ' : ℝ} (hτ : τ' ≤ τ)
    (hmin : ∀ i : Fin n,
      min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) ≤ τ') :
    Disjoint (P.highLowDegreeInfluenceSet d τ)
      (R.highLowDegreeInfluenceSet d τ) := by
  apply Finset.disjoint_left.mpr
  intro i hiP hiR
  have hP : τ < P.lowDegreeInfluence d i :=
    (P.mem_highLowDegreeInfluenceSet_iff).mp hiP
  have hR : τ < R.lowDegreeInfluence d i :=
    (R.mem_highLowDegreeInfluenceSet_iff).mp hiR
  have hP_e : τ < P.lowDegreeInfluence e i :=
    hP.trans_le (P.lowDegreeInfluence_mono hde i)
  have hR_e : τ < R.lowDegreeInfluence e i :=
    hR.trans_le (R.lowDegreeInfluence_mono hde i)
  have hlt : τ < min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) :=
    lt_min hP_e hR_e
  exact not_lt_of_ge ((hmin i).trans hτ) hlt

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
