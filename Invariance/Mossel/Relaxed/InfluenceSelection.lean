import Invariance.Mossel.Multilinear.HighInfluenceSet
import Invariance.Mossel.Smoothing.InfluenceTail

/-!
# Selection of high-influence coordinates for the relaxed influence conditions

This file formalizes the selection step in the proof of the relaxed influence conditions in
Mossel's "Gaussian bounds for noise correlation of functions" (Section 6.4, Proposition 1.15).
For two functions: if no coordinate has large degree-`≤ e` influence for both, then the union of
the two sets of coordinates with large degree-`≤ d` influence (`d ≤ e`) has at most `2d/τ`
elements, and on each coordinate of that union one of the smoothed functions has ordinary
influence at most `smoothedTailInfluenceBudget θ e τ' = τ' + θ^(2e)`. The family versions bound
the union of the high-influence sets of a family and, for the `s`-wise independent case, the
number of family members with large smoothed influence at a coordinate.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/-- The union `S_f ∪ S_g` of coordinates with large degree-`≤ d` influence. -/
def twoFunctionHighInfluenceUnion
    (P R : VectorMultilinearCoefficientModel n m k) (d : ℕ) (τ : ℝ) :
    Finset (Fin n) :=
  P.highLowDegreeInfluenceSet d τ ∪ R.highLowDegreeInfluenceSet d τ

theorem lowDegreeInfluence_le_of_not_mem_highLowDegreeInfluenceSet
    (Q : VectorMultilinearCoefficientModel n m k)
    {d : ℕ} {τ : ℝ} {i : Fin n}
    (hi : i ∉ Q.highLowDegreeInfluenceSet d τ) :
    Q.lowDegreeInfluence d i ≤ τ := by
  exact le_of_not_gt fun h =>
    hi ((Q.mem_highLowDegreeInfluenceSet_iff).mpr h)

theorem lowDegreeInfluence_le_of_not_mem_twoFunctionHighInfluenceUnion
    (P R : VectorMultilinearCoefficientModel n m k)
    {d : ℕ} {τ : ℝ} {i : Fin n}
    (hi : i ∉ P.twoFunctionHighInfluenceUnion R d τ) :
    P.lowDegreeInfluence d i ≤ τ ∧ R.lowDegreeInfluence d i ≤ τ := by
  have hi_union :
      i ∉ P.highLowDegreeInfluenceSet d τ ∪
        R.highLowDegreeInfluenceSet d τ := by
    simpa [twoFunctionHighInfluenceUnion] using hi
  have hiP : i ∉ P.highLowDegreeInfluenceSet d τ := by
    intro hP
    exact hi_union (Finset.mem_union_left _ hP)
  have hiR : i ∉ R.highLowDegreeInfluenceSet d τ := by
    intro hR
    exact hi_union (Finset.mem_union_right _ hR)
  exact
    ⟨lowDegreeInfluence_le_of_not_mem_highLowDegreeInfluenceSet P hiP,
      lowDegreeInfluence_le_of_not_mem_highLowDegreeInfluenceSet R hiR⟩

/-- The bound `τ' + θ^(2e)` on the smoothed ordinary influence at a selected coordinate. -/
def smoothedTailInfluenceBudget (θ : ℝ) (e : ℕ) (τ' : ℝ) : ℝ :=
  τ' + θ ^ (2 * e)

theorem lowDegreeInfluence_right_le_of_left_large
    (P R : VectorMultilinearCoefficientModel n m k)
    {d e : ℕ} (hde : d ≤ e) {τ τ' : ℝ} (hτ : τ' ≤ τ)
    (hmin : ∀ i : Fin n,
      min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) ≤ τ')
    {i : Fin n} (hiP : i ∈ P.highLowDegreeInfluenceSet d τ) :
    R.lowDegreeInfluence e i ≤ τ' := by
  have hP_d : τ < P.lowDegreeInfluence d i :=
    (P.mem_highLowDegreeInfluenceSet_iff).mp hiP
  have hP_e : τ' < P.lowDegreeInfluence e i :=
    hτ.trans_lt (hP_d.trans_le (P.lowDegreeInfluence_mono hde i))
  by_contra hR
  have hR_e : τ' < R.lowDegreeInfluence e i := lt_of_not_ge hR
  have hmin_lt :
      τ' < min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) :=
    lt_min hP_e hR_e
  exact not_lt_of_ge (hmin i) hmin_lt

theorem lowDegreeInfluence_left_le_of_right_large
    (P R : VectorMultilinearCoefficientModel n m k)
    {d e : ℕ} (hde : d ≤ e) {τ τ' : ℝ} (hτ : τ' ≤ τ)
    (hmin : ∀ i : Fin n,
      min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) ≤ τ')
    {i : Fin n} (hiR : i ∈ R.highLowDegreeInfluenceSet d τ) :
    P.lowDegreeInfluence e i ≤ τ' := by
  have hR_d : τ < R.lowDegreeInfluence d i :=
    (R.mem_highLowDegreeInfluenceSet_iff).mp hiR
  have hR_e : τ' < R.lowDegreeInfluence e i :=
    hτ.trans_lt (hR_d.trans_le (R.lowDegreeInfluence_mono hde i))
  by_contra hP
  have hP_e : τ' < P.lowDegreeInfluence e i := lt_of_not_ge hP
  have hmin_lt :
      τ' < min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) :=
    lt_min hP_e hR_e
  exact not_lt_of_ge (hmin i) hmin_lt

/--
Selection theorem for the relaxed two-function proof.

Let `d ≤ e`, `0 < τ`, `τ' ≤ τ`, `0 ≤ θ ≤ 1`, and let `P, R` have variance at most `1`. If at
every coordinate the smaller of the two degree-`≤ e` influences is at most `τ'`, then the two
sets of coordinates with degree-`≤ d` influence above `τ` are disjoint, their union has at most
`2d/τ` elements, and on every coordinate of the union the smaller of the two ordinary influences
after smoothing by `θ` is at most `τ' + θ^(2e)`.
-/
theorem twoFunctionHighInfluenceUnion_card_and_smoothed_noCommon
    (P R : VectorMultilinearCoefficientModel n m k)
    {d e : ℕ} (hde : d ≤ e) {τ τ' θ : ℝ}
    (hτ_pos : 0 < τ) (hτ : τ' ≤ τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hPvar : P.variance ≤ 1) (hRvar : R.variance ≤ 1)
    (hmin : ∀ i : Fin n,
      min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) ≤ τ') :
    Disjoint (P.highLowDegreeInfluenceSet d τ)
      (R.highLowDegreeInfluenceSet d τ) ∧
    ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ)
      ≤ 2 * (d : ℝ) / τ ∧
    ∀ i ∈ P.twoFunctionHighInfluenceUnion R d τ,
      min ((P.noise θ).influence i) ((R.noise θ).influence i)
        ≤ smoothedTailInfluenceBudget θ e τ' := by
  have hdisjoint :
      Disjoint (P.highLowDegreeInfluenceSet d τ)
        (R.highLowDegreeInfluenceSet d τ) :=
    P.disjoint_highLowDegreeInfluenceSet_of_min_higherDegree_le R
      hde hτ hmin
  have hcard :
      ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ)
        ≤ 2 * (d : ℝ) / τ := by
    simpa [twoFunctionHighInfluenceUnion] using
      P.highLowDegreeInfluenceSet_union_card_le_two_mul_degree_div R
        d hτ_pos hPvar hRvar
  refine ⟨hdisjoint, hcard, ?_⟩
  intro i hi
  have hi_union :
      i ∈ P.highLowDegreeInfluenceSet d τ ∪
        R.highLowDegreeInfluenceSet d τ := by
    simpa [twoFunctionHighInfluenceUnion] using hi
  rcases Finset.mem_union.mp hi_union with hiP | hiR
  · have hR_low : R.lowDegreeInfluence e i ≤ τ' :=
      lowDegreeInfluence_right_le_of_left_large
        P R hde hτ hmin hiP
    have hR_inf :
        (R.noise θ).influence i
          ≤ R.lowDegreeInfluence e i + θ ^ (2 * e) :=
      R.influence_noise_le_lowDegreeInfluence_add_pow_of_variance_le_one
        hθ0 hθ1 hRvar i
    have hR_bound :
        (R.noise θ).influence i ≤ smoothedTailInfluenceBudget θ e τ' := by
      calc
        (R.noise θ).influence i
            ≤ R.lowDegreeInfluence e i + θ ^ (2 * e) := hR_inf
        _ ≤ τ' + θ ^ (2 * e) :=
            add_le_add hR_low (le_refl (θ ^ (2 * e)))
        _ = smoothedTailInfluenceBudget θ e τ' := rfl
    exact le_trans (min_le_right _ _) hR_bound
  · have hP_low : P.lowDegreeInfluence e i ≤ τ' :=
      lowDegreeInfluence_left_le_of_right_large
        P R hde hτ hmin hiR
    have hP_inf :
        (P.noise θ).influence i
          ≤ P.lowDegreeInfluence e i + θ ^ (2 * e) :=
      P.influence_noise_le_lowDegreeInfluence_add_pow_of_variance_le_one
        hθ0 hθ1 hPvar i
    have hP_bound :
        (P.noise θ).influence i ≤ smoothedTailInfluenceBudget θ e τ' := by
      calc
        (P.noise θ).influence i
            ≤ P.lowDegreeInfluence e i + θ ^ (2 * e) := hP_inf
        _ ≤ τ' + θ ^ (2 * e) :=
            add_le_add hP_low (le_refl (θ ^ (2 * e)))
        _ = smoothedTailInfluenceBudget θ e τ' := rfl
    exact le_trans (min_le_left _ _) hP_bound

theorem twoFunctionHighInfluenceUnion_card_mul_threshold_le_degree_mul_totalVariance
    (P R : VectorMultilinearCoefficientModel n m k) (d : ℕ) (τ : ℝ) :
    ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ) * τ
      ≤ (d : ℝ) * (P.variance + R.variance) := by
  have hlarge :
      ∀ i ∈ P.twoFunctionHighInfluenceUnion R d τ,
        τ ≤ P.lowDegreeInfluence d i + R.lowDegreeInfluence d i := by
    intro i hi
    have hi_union :
        i ∈ P.highLowDegreeInfluenceSet d τ ∪
          R.highLowDegreeInfluenceSet d τ := by
      simpa [twoFunctionHighInfluenceUnion] using hi
    rcases Finset.mem_union.mp hi_union with hiP | hiR
    · have hP : τ < P.lowDegreeInfluence d i :=
        (P.mem_highLowDegreeInfluenceSet_iff).mp hiP
      exact (le_of_lt hP).trans
        (by
          have hR_nonneg := R.lowDegreeInfluence_nonneg d i
          linarith)
    · have hR : τ < R.lowDegreeInfluence d i :=
        (R.mem_highLowDegreeInfluenceSet_iff).mp hiR
      exact (le_of_lt hR).trans
        (by
          have hP_nonneg := P.lowDegreeInfluence_nonneg d i
          linarith)
  have hcard_to_selected :
      ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ) * τ
        ≤ ∑ i ∈ P.twoFunctionHighInfluenceUnion R d τ,
            (P.lowDegreeInfluence d i + R.lowDegreeInfluence d i) :=
    finset_card_mul_le_sum_of_le
      (P.twoFunctionHighInfluenceUnion R d τ)
      (fun i : Fin n => P.lowDegreeInfluence d i + R.lowDegreeInfluence d i)
      hlarge
  have hselected_to_all :
      ∑ i ∈ P.twoFunctionHighInfluenceUnion R d τ,
          (P.lowDegreeInfluence d i + R.lowDegreeInfluence d i)
        ≤
      ∑ i : Fin n, (P.lowDegreeInfluence d i + R.lowDegreeInfluence d i) :=
    finset_sum_le_univ_sum_of_nonneg
      (P.twoFunctionHighInfluenceUnion R d τ)
      (fun i : Fin n => P.lowDegreeInfluence d i + R.lowDegreeInfluence d i)
      (fun i =>
        add_nonneg (P.lowDegreeInfluence_nonneg d i)
          (R.lowDegreeInfluence_nonneg d i))
  calc
    ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ) * τ
        ≤ ∑ i ∈ P.twoFunctionHighInfluenceUnion R d τ,
            (P.lowDegreeInfluence d i + R.lowDegreeInfluence d i) :=
      hcard_to_selected
    _ ≤ ∑ i : Fin n, (P.lowDegreeInfluence d i + R.lowDegreeInfluence d i) :=
      hselected_to_all
    _ = (∑ i : Fin n, P.lowDegreeInfluence d i) +
        ∑ i : Fin n, R.lowDegreeInfluence d i := by
      rw [Finset.sum_add_distrib]
    _ ≤ (d : ℝ) * P.variance + (d : ℝ) * R.variance :=
      add_le_add
        (P.sum_lowDegreeInfluence_le_degree_mul_variance d)
        (R.sum_lowDegreeInfluence_le_degree_mul_variance d)
    _ = (d : ℝ) * (P.variance + R.variance) := by
      ring

theorem twoFunctionHighInfluenceUnion_card_le_degree_mul_totalVariance_div
    (P R : VectorMultilinearCoefficientModel n m k)
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ)
      ≤ ((d : ℝ) * (P.variance + R.variance)) / τ := by
  rw [le_div_iff₀ hτ]
  exact P.twoFunctionHighInfluenceUnion_card_mul_threshold_le_degree_mul_totalVariance R d τ

theorem twoFunctionHighInfluenceUnion_card_le_degree_div_of_totalVariance_le_one
    (P R : VectorMultilinearCoefficientModel n m k)
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hvar : P.variance + R.variance ≤ 1) :
    ((P.twoFunctionHighInfluenceUnion R d τ).card : ℝ) ≤ (d : ℝ) / τ := by
  have hbase :=
    P.twoFunctionHighInfluenceUnion_card_le_degree_mul_totalVariance_div R d hτ
  have hmul : (d : ℝ) * (P.variance + R.variance) ≤ (d : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d)
  have hdiv :
      ((d : ℝ) * (P.variance + R.variance)) / τ
        ≤ ((d : ℝ) * 1) / τ :=
    div_le_div_of_nonneg_right hmul (le_of_lt hτ)
  exact hbase.trans (by simpa using hdiv)

/--
Coordinate dichotomy in the relaxed two-function proof, under the hypotheses of
`twoFunctionHighInfluenceUnion_card_and_smoothed_noCommon`: at every coordinate, either both
degree-`≤ d` influences are at most `τ`, or the smaller smoothed ordinary influence is at most
`τ' + θ^(2e)`.
-/
theorem twoFunction_lowDegreeSmall_or_smoothedNoCommon
    (P R : VectorMultilinearCoefficientModel n m k)
    {d e : ℕ} (hde : d ≤ e) {τ τ' θ : ℝ}
    (hτ_pos : 0 < τ) (hτ : τ' ≤ τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hPvar : P.variance ≤ 1) (hRvar : R.variance ≤ 1)
    (hmin : ∀ i : Fin n,
      min (P.lowDegreeInfluence e i) (R.lowDegreeInfluence e i) ≤ τ')
    (i : Fin n) :
    (P.lowDegreeInfluence d i ≤ τ ∧ R.lowDegreeInfluence d i ≤ τ) ∨
      min ((P.noise θ).influence i) ((R.noise θ).influence i)
        ≤ smoothedTailInfluenceBudget θ e τ' := by
  by_cases hi : i ∈ P.twoFunctionHighInfluenceUnion R d τ
  · right
    exact
      (P.twoFunctionHighInfluenceUnion_card_and_smoothed_noCommon
        R hde hτ_pos hτ hθ0 hθ1 hPvar hRvar hmin).2.2 i hi
  · left
    exact P.lowDegreeInfluence_le_of_not_mem_twoFunctionHighInfluenceUnion R hi

section Family

variable {J : Type*} [Fintype J]

/-- The functions whose degree-`≤ d` influence at coordinate `i` exceeds `τ`. -/
def highFunctionSetAt
    (F : J → VectorMultilinearCoefficientModel n m k)
    (d : ℕ) (τ : ℝ) (i : Fin n) : Finset J := by
  classical
  exact Finset.univ.filter fun j : J => τ < (F j).lowDegreeInfluence d i

theorem mem_highFunctionSetAt_iff
    (F : J → VectorMultilinearCoefficientModel n m k)
    {d : ℕ} {τ : ℝ} {i : Fin n} {j : J} :
    j ∈ highFunctionSetAt F d τ i ↔
      τ < (F j).lowDegreeInfluence d i := by
  classical
  simp [highFunctionSetAt]

/-- Coordinates where at least one member of a family has large degree-`≤ d` influence. -/
def familyHighInfluenceUnion
    (F : J → VectorMultilinearCoefficientModel n m k)
    (d : ℕ) (τ : ℝ) : Finset (Fin n) := by
  classical
  exact (Finset.univ : Finset J).biUnion fun j =>
    (F j).highLowDegreeInfluenceSet d τ

theorem lowDegreeInfluence_le_of_not_mem_familyHighInfluenceUnion
    (F : J → VectorMultilinearCoefficientModel n m k)
    {d : ℕ} {τ : ℝ} {i : Fin n}
    (hi : i ∉ familyHighInfluenceUnion F d τ) :
    ∀ j : J, (F j).lowDegreeInfluence d i ≤ τ := by
  classical
  intro j
  have hij : i ∉ (F j).highLowDegreeInfluenceSet d τ := by
    intro hmem
    apply hi
    unfold familyHighInfluenceUnion
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩
  exact lowDegreeInfluence_le_of_not_mem_highLowDegreeInfluenceSet (F j) hij

/--
Family count of high-influence coordinates: if every family member has variance at most `1`,
the union of all sets of coordinates with degree-`≤ d` influence above `τ > 0` has at most
`|J| d / τ` elements.
-/
theorem familyHighInfluenceUnion_card_le_card_mul_degree_div
    (F : J → VectorMultilinearCoefficientModel n m k)
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hvar : ∀ j : J, (F j).variance ≤ 1) :
    ((familyHighInfluenceUnion F d τ).card : ℝ)
      ≤ (Fintype.card J : ℝ) * (d : ℝ) / τ := by
  classical
  have hcard_nat :
      (familyHighInfluenceUnion F d τ).card
        ≤
      (Finset.univ : Finset J).sum fun j =>
        ((F j).highLowDegreeInfluenceSet d τ).card := by
    unfold familyHighInfluenceUnion
    exact Finset.card_biUnion_le
  have hcard_real :
      ((familyHighInfluenceUnion F d τ).card : ℝ)
        ≤
      ∑ j : J, (((F j).highLowDegreeInfluenceSet d τ).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum_le :
      (∑ j : J, (((F j).highLowDegreeInfluenceSet d τ).card : ℝ))
        ≤ ∑ _j : J, (d : ℝ) / τ := by
    exact Finset.sum_le_sum fun j _hj =>
      (F j).highLowDegreeInfluenceSet_card_le_degree_div_of_variance_le_one
        d hτ (hvar j)
  calc
    ((familyHighInfluenceUnion F d τ).card : ℝ)
        ≤ ∑ j : J, (((F j).highLowDegreeInfluenceSet d τ).card : ℝ) :=
      hcard_real
    _ ≤ ∑ _j : J, (d : ℝ) / τ := hsum_le
    _ = (Fintype.card J : ℝ) * (d : ℝ) / τ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring

/--
Family count of high-influence coordinates via the total variance:
`|⋃ j, S_j| * τ ≤ d * ∑ j Var(F j)`, where `S_j` is the set of coordinates at which the
degree-`≤ d` influence of `F j` exceeds `τ`. The proof sums all degree-`≤ d` influences over the
family, which is at most `d * ∑ j Var(F j)`.
-/
theorem familyHighInfluenceUnion_card_mul_threshold_le_degree_mul_totalVariance
    (F : J → VectorMultilinearCoefficientModel n m k)
    (d : ℕ) (τ : ℝ) :
    ((familyHighInfluenceUnion F d τ).card : ℝ) * τ
      ≤ (d : ℝ) * ∑ j : J, (F j).variance := by
  classical
  have hlarge :
      ∀ i ∈ familyHighInfluenceUnion F d τ,
        τ ≤ ∑ j : J, (F j).lowDegreeInfluence d i := by
    intro i hi
    have hi_union :
        i ∈ (Finset.univ : Finset J).biUnion fun j =>
          (F j).highLowDegreeInfluenceSet d τ := by
      simpa [familyHighInfluenceUnion] using hi
    rw [Finset.mem_biUnion] at hi_union
    rcases hi_union with ⟨j, _hj, hij⟩
    have hj_large : τ < (F j).lowDegreeInfluence d i :=
      ((F j).mem_highLowDegreeInfluenceSet_iff).mp hij
    exact (le_of_lt hj_large).trans
      (Finset.single_le_sum
        (fun a _ha => (F a).lowDegreeInfluence_nonneg d i)
        (Finset.mem_univ j))
  have hcard_to_selected :
      ((familyHighInfluenceUnion F d τ).card : ℝ) * τ
        ≤ ∑ i ∈ familyHighInfluenceUnion F d τ,
            ∑ j : J, (F j).lowDegreeInfluence d i :=
    finset_card_mul_le_sum_of_le
      (familyHighInfluenceUnion F d τ)
      (fun i : Fin n => ∑ j : J, (F j).lowDegreeInfluence d i)
      hlarge
  have hselected_to_all :
      ∑ i ∈ familyHighInfluenceUnion F d τ,
          ∑ j : J, (F j).lowDegreeInfluence d i
        ≤
      ∑ i : Fin n, ∑ j : J, (F j).lowDegreeInfluence d i :=
    finset_sum_le_univ_sum_of_nonneg
      (familyHighInfluenceUnion F d τ)
      (fun i : Fin n => ∑ j : J, (F j).lowDegreeInfluence d i)
      (fun i => Finset.sum_nonneg fun j _hj =>
        (F j).lowDegreeInfluence_nonneg d i)
  calc
    ((familyHighInfluenceUnion F d τ).card : ℝ) * τ
        ≤ ∑ i ∈ familyHighInfluenceUnion F d τ,
            ∑ j : J, (F j).lowDegreeInfluence d i :=
      hcard_to_selected
    _ ≤ ∑ i : Fin n, ∑ j : J, (F j).lowDegreeInfluence d i :=
      hselected_to_all
    _ = ∑ j : J, ∑ i : Fin n, (F j).lowDegreeInfluence d i := by
      rw [Finset.sum_comm]
    _ ≤ ∑ j : J, (d : ℝ) * (F j).variance := by
      exact Finset.sum_le_sum fun j _hj =>
        (F j).sum_lowDegreeInfluence_le_degree_mul_variance d
    _ = (d : ℝ) * ∑ j : J, (F j).variance := by
      rw [Finset.mul_sum]

theorem familyHighInfluenceUnion_card_le_degree_mul_totalVariance_div
    (F : J → VectorMultilinearCoefficientModel n m k)
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((familyHighInfluenceUnion F d τ).card : ℝ)
      ≤ ((d : ℝ) * ∑ j : J, (F j).variance) / τ := by
  rw [le_div_iff₀ hτ]
  exact
    familyHighInfluenceUnion_card_mul_threshold_le_degree_mul_totalVariance
      F d τ

theorem familyHighInfluenceUnion_card_le_degree_div_of_totalVariance_le_one
    (F : J → VectorMultilinearCoefficientModel n m k)
    (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hvar : (∑ j : J, (F j).variance) ≤ 1) :
    ((familyHighInfluenceUnion F d τ).card : ℝ) ≤ (d : ℝ) / τ := by
  have hbase :=
    familyHighInfluenceUnion_card_le_degree_mul_totalVariance_div F d hτ
  have hmul : (d : ℝ) * (∑ j : J, (F j).variance) ≤ (d : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d)
  have hdiv :
      ((d : ℝ) * ∑ j : J, (F j).variance) / τ
        ≤ ((d : ℝ) * 1) / τ :=
    div_le_div_of_nonneg_right hmul (le_of_lt hτ)
  exact hbase.trans (by simpa using hdiv)

/-- The family members whose ordinary influence at coordinate `i`, after smoothing by `θ`,
exceeds `τ' + θ^(2e)`. -/
def smoothedHighInfluenceFunctionSetAt
    (F : J → VectorMultilinearCoefficientModel n m k)
    (θ : ℝ) (e : ℕ) (τ' : ℝ) (i : Fin n) : Finset J := by
  classical
  exact Finset.univ.filter fun j : J =>
    smoothedTailInfluenceBudget θ e τ' < ((F j).noise θ).influence i

theorem mem_smoothedHighInfluenceFunctionSetAt_iff
    (F : J → VectorMultilinearCoefficientModel n m k)
    {θ : ℝ} {e : ℕ} {τ' : ℝ} {i : Fin n} {j : J} :
    j ∈ smoothedHighInfluenceFunctionSetAt F θ e τ' i ↔
      smoothedTailInfluenceBudget θ e τ' < ((F j).noise θ).influence i := by
  classical
  simp [smoothedHighInfluenceFunctionSetAt]

/--
If smoothing makes a family member's ordinary influence larger than
`τ' + θ^(2e)`, then its degree-`≤ e` influence was already larger than `τ'`.
-/
theorem smoothedHighInfluenceFunctionSetAt_subset_highFunctionSetAt
    (F : J → VectorMultilinearCoefficientModel n m k)
    {θ τ' : ℝ} {e : ℕ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hvar : ∀ j : J, (F j).variance ≤ 1) (i : Fin n) :
    smoothedHighInfluenceFunctionSetAt F θ e τ' i
      ⊆ highFunctionSetAt F e τ' i := by
  intro j hj
  have hj_high :
      smoothedTailInfluenceBudget θ e τ' < ((F j).noise θ).influence i :=
    (mem_smoothedHighInfluenceFunctionSetAt_iff F).mp hj
  by_contra hj_not
  have hnot_low : ¬ τ' < (F j).lowDegreeInfluence e i := by
    intro hj_low
    exact hj_not ((mem_highFunctionSetAt_iff F).mpr hj_low)
  have hlow : (F j).lowDegreeInfluence e i ≤ τ' := le_of_not_gt hnot_low
  have hinf :
      ((F j).noise θ).influence i
        ≤ (F j).lowDegreeInfluence e i + θ ^ (2 * e) :=
    (F j).influence_noise_le_lowDegreeInfluence_add_pow_of_variance_le_one
      hθ0 hθ1 (hvar j) i
  have hbudget :
      ((F j).noise θ).influence i
        ≤ smoothedTailInfluenceBudget θ e τ' := by
    calc
      ((F j).noise θ).influence i
          ≤ (F j).lowDegreeInfluence e i + θ ^ (2 * e) := hinf
      _ ≤ τ' + θ ^ (2 * e) :=
          add_le_add hlow (le_refl (θ ^ (2 * e)))
      _ = smoothedTailInfluenceBudget θ e τ' := rfl
  exact not_lt_of_ge hbudget hj_high

/--
Relaxed influence count after smoothing, for the `s`-wise independent case of Mossel's
Proposition 1.15: if `0 ≤ θ ≤ 1`, every family member has variance at most `1`, and at every
coordinate at most `s` members have degree-`≤ e` influence above `τ'`, then at coordinate `i` at
most `s` members have smoothed ordinary influence above `τ' + θ^(2e)`.
-/
theorem smoothedHighInfluenceFunctionSetAt_card_le
    (F : J → VectorMultilinearCoefficientModel n m k)
    {θ τ' : ℝ} {e s : ℕ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hvar : ∀ j : J, (F j).variance ≤ 1)
    (hcount : ∀ i : Fin n, (highFunctionSetAt F e τ' i).card ≤ s)
    (i : Fin n) :
    (smoothedHighInfluenceFunctionSetAt F θ e τ' i).card ≤ s :=
  (Finset.card_le_card
    (smoothedHighInfluenceFunctionSetAt_subset_highFunctionSetAt
      F hθ0 hθ1 hvar i)).trans (hcount i)

end Family

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
