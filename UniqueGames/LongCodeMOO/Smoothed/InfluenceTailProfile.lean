import Mathlib.Analysis.SpecificLimits.Normed
import UniqueGames.LongCodeMOO.Smoothed.InfluenceTail
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic
import UniqueGames.LongCode.PermutationFourier

/-!
# Dimension-free bounds on the summed high-degree influence tail

The estimate in `UniqueGames.LongCodeMOO.Smoothed.InfluenceTail` bounds each coordinate's
high-degree tail by the same number, and so pays a factor `R` after summing over coordinates.
Summing the Fourier tail profile directly gives a bound independent of `R`:

`∑ᵢ rᵢ(h) = ∑_{|S| > d} |S| ρ^{|S|} ĥ(S)^2 ≤ (max_{d < k ≤ R} k ρ^k) · Var h`,

where `rᵢ(h)` is the high-degree part of the `ρ`-weighted influence of coordinate `i`. Since
`k ρ^k → 0` for `0 ≤ ρ < 1`, the cutoff `d` can be chosen, depending only on `ρ` and the target
error, so that the summed tails of two `[0, 1]`-valued functions are at most `ε` in every
dimension `R` (`exists_degree_for_two_longCodeHighDegreeTailProfile_sum_le`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/--
The high-degree tail budget: the maximum of `0` and of `k ρ^k` over `d < k ≤ R`, the finite form
of `sup_{k > d} k ρ^k`.

In the application `ρ = λ^2`, this is `max_{k > d} k λ^{2k}` over the possible long-code degrees.
-/
def longCodeDegreeTailBudget (ρ : ℝ) (d R : ℕ) : ℝ :=
  (Finset.range (R + 1)).sup' (by simp)
    (fun k => if d < k then (k : ℝ) * ρ ^ k else 0)

/-- The high-degree tail profile of `h`: the function sending coordinate `i` to the high-degree
part `∑_{α i ≠ 0, |α| > d} ρ^{|α|} |ĥ(α)|^2` of its weighted influence. -/
def longCodeHighDegreeTailProfile
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) : Fin R → ℝ :=
  fun i => longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i

/-- The sum of the high-degree tail profiles of two functions `f` and `g`, coordinate by
coordinate. -/
def longCodeTwoHighDegreeTailProfile
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) : Fin R → ℝ :=
  fun i =>
    (longCodeHighDegreeTailProfile (q := q) (R := R) ρ d f) i +
      (longCodeHighDegreeTailProfile (q := q) (R := R) ρ d g) i

/-- The high-degree weighted influence of coordinate `i` in the permuted function
`longCodePermuteRealFunc π h` is that of coordinate `π i` in `h`. -/
theorem longCodeHighDegreeWeightedInfluence_permute
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d
        (longCodePermuteRealFunc (q := q) (R := R) π h) i
      =
    longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h (π i) := by
  classical
  unfold longCodeHighDegreeWeightedInfluence
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      α i ≠ 0 ∧ d < longCodeDegree (q := q) α
  let t : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      α (π i) ≠ 0 ∧ d < longCodeDegree (q := q) α
  show Finset.sum s
      (fun α =>
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R)
              (longCodePermuteRealFunc (q := q) (R := R) π h) α))
    =
    Finset.sum t
      (fun α =>
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
  refine Finset.sum_bijective
    (longCodePermuteFreq (q := q) (R := R) π.symm)
    (longCodePermuteFreq_bijective (q := q) (R := R) π.symm)
    ?_ ?_
  · intro α
    constructor
    · intro hα
      simp [s, t, longCodePermuteFreq, longCodeDegree_permuteFreq] at hα ⊢
      exact hα
    · intro hα
      simp [s, t, longCodePermuteFreq, longCodeDegree_permuteFreq] at hα ⊢
      exact hα
  · intro α _hα
    simp [longCodeFourierCoeffReal_permute, longCodeDegree_permuteFreq]

/-- High-degree tail profiles are covariant under a permutation of the coordinates. -/
theorem longCodeHighDegreeTailProfile_permute
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeHighDegreeTailProfile (q := q) (R := R) ρ d
        (longCodePermuteRealFunc (q := q) (R := R) π h) i
      =
    longCodeHighDegreeTailProfile (q := q) (R := R) ρ d h (π i) := by
  exact longCodeHighDegreeWeightedInfluence_permute
    (q := q) (R := R) π ρ d h i

/-- High-degree tail profiles are nonnegative for nonnegative smoothing weights. -/
theorem longCodeHighDegreeTailProfile_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (d : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) :
    0 ≤ longCodeHighDegreeTailProfile (q := q) (R := R) ρ d h i := by
  unfold longCodeHighDegreeTailProfile longCodeHighDegreeWeightedInfluence
  exact Finset.sum_nonneg fun α _hα =>
    mul_nonneg (pow_nonneg hρ0 _) (Complex.normSq_nonneg _)

/-- The finite tail budget is nonnegative because degree `0` contributes `0`. -/
theorem longCodeDegreeTailBudget_nonneg
    (ρ : ℝ) (d R : ℕ) :
    0 ≤ longCodeDegreeTailBudget ρ d R := by
  have hmem : 0 ∈ Finset.range (R + 1) := by simp
  have hle :=
    Finset.le_sup'
      (s := Finset.range (R + 1))
      (f := fun k => if d < k then (k : ℝ) * ρ ^ k else 0)
      hmem
  unfold longCodeDegreeTailBudget
  calc
    0 = if d < 0 then (0 : ℝ) * ρ ^ 0 else 0 := by simp
    _ ≤ _ := hle

/-- Each high-degree long-code frequency is bounded by the finite tail budget. -/
theorem longCodeDegree_mul_pow_le_degreeTailBudget
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (α : LongCodePoint q R)
    (hdeg : d < longCodeDegree (q := q) α) :
    (longCodeDegree (q := q) α : ℝ) * ρ ^ longCodeDegree (q := q) α
      ≤ longCodeDegreeTailBudget ρ d R := by
  have hcard_le : longCodeDegree (q := q) α ≤ R := by
    simpa [longCodeDegree] using
      (Finset.card_le_univ (s := longCodeSupport (q := q) α))
  have hmem : longCodeDegree (q := q) α ∈ Finset.range (R + 1) := by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le hcard_le
  have hle :=
    Finset.le_sup'
      (s := Finset.range (R + 1))
      (f := fun k => if d < k then (k : ℝ) * ρ ^ k else 0)
      hmem
  unfold longCodeDegreeTailBudget
  calc
    (longCodeDegree (q := q) α : ℝ) * ρ ^ longCodeDegree (q := q) α =
        if d < longCodeDegree (q := q) α then
          (longCodeDegree (q := q) α : ℝ) * ρ ^ longCodeDegree (q := q) α
        else 0 := by
      rw [ite_eq_left hdeg]
    _ ≤ _ := hle

/--
Summing a constant over the support of a long-code frequency gives its degree
times that constant.
-/
theorem sum_if_longCodeSupport_eq_degree_mul
    {q R : ℕ} [NeZero q] (α : LongCodePoint q R) (w : ℝ) :
    (∑ i : Fin R, if α i ≠ 0 then w else 0)
      = (longCodeDegree (q := q) α : ℝ) * w := by
  rw [← Finset.sum_filter]
  simp [longCodeDegree, longCodeSupport, nsmul_eq_mul]

/--
The summed high-degree weighted influence profile is controlled by the finite
degree-tail budget times the variance.
-/
theorem sum_longCodeHighDegreeWeightedInfluence_le_degreeTailBudget_mul_variance
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    (∑ i : Fin R,
      longCodeHighDegreeTailProfile (q := q) (R := R) ρ d h i)
      ≤ longCodeDegreeTailBudget ρ d R * longCodeVariance h := by
  classical
  change
    (∑ i : Fin R,
      longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i)
      ≤ longCodeDegreeTailBudget ρ d R * longCodeVariance h
  let mass : LongCodePoint q R → ℝ :=
    fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
  let highSet : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      d < longCodeDegree (q := q) α
  have hsum_reindex :
      (∑ i : Fin R,
        longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i)
        =
      ∑ α : LongCodePoint q R,
        if d < longCodeDegree (q := q) α then
          (longCodeDegree (q := q) α : ℝ) *
            (ρ ^ longCodeDegree (q := q) α * mass α)
        else
          0 := by
    unfold longCodeHighDegreeWeightedInfluence
    calc
      (∑ i : Fin R,
        Finset.sum
          (Finset.univ.filter fun α : LongCodePoint q R =>
            α i ≠ 0 ∧ d < longCodeDegree (q := q) α)
          (fun α =>
            ρ ^ longCodeDegree (q := q) α *
              Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)))
          =
        ∑ i : Fin R, ∑ α : LongCodePoint q R,
          if α i ≠ 0 ∧ d < longCodeDegree (q := q) α then
            ρ ^ longCodeDegree (q := q) α * mass α
          else
            0 := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [← Finset.sum_filter]
      _ =
        ∑ α : LongCodePoint q R, ∑ i : Fin R,
          if α i ≠ 0 ∧ d < longCodeDegree (q := q) α then
            ρ ^ longCodeDegree (q := q) α * mass α
          else
            0 := by
          rw [Finset.sum_comm]
      _ =
        ∑ α : LongCodePoint q R,
          if d < longCodeDegree (q := q) α then
            (longCodeDegree (q := q) α : ℝ) *
              (ρ ^ longCodeDegree (q := q) α * mass α)
          else
            0 := by
          refine Finset.sum_congr rfl ?_
          intro α _hα
          by_cases hdeg : d < longCodeDegree (q := q) α
          · have hsupport :=
              sum_if_longCodeSupport_eq_degree_mul
                (q := q) (R := R) α
                (ρ ^ longCodeDegree (q := q) α * mass α)
            simpa [hdeg] using hsupport
          · simp [hdeg]
  have hsum_filter :
      (∑ α : LongCodePoint q R,
        if d < longCodeDegree (q := q) α then
          (longCodeDegree (q := q) α : ℝ) *
            (ρ ^ longCodeDegree (q := q) α * mass α)
        else
          0)
        =
      ∑ α ∈ highSet,
        (longCodeDegree (q := q) α : ℝ) *
          (ρ ^ longCodeDegree (q := q) α * mass α) := by
    rw [← Finset.sum_filter]
  have hbudget_sum :
      (∑ α ∈ highSet,
        (longCodeDegree (q := q) α : ℝ) *
          (ρ ^ longCodeDegree (q := q) α * mass α))
        ≤
      ∑ α ∈ highSet,
        longCodeDegreeTailBudget ρ d R * mass α := by
    refine Finset.sum_le_sum ?_
    intro α hα
    have hdeg : d < longCodeDegree (q := q) α := by
      exact (Finset.mem_filter.mp hα).2
    have hbudget :
        (longCodeDegree (q := q) α : ℝ) *
            ρ ^ longCodeDegree (q := q) α
          ≤ longCodeDegreeTailBudget ρ d R :=
      longCodeDegree_mul_pow_le_degreeTailBudget
        (q := q) (R := R) ρ d α hdeg
    have hmass_nonneg : 0 ≤ mass α := Complex.normSq_nonneg _
    calc
      (longCodeDegree (q := q) α : ℝ) *
          (ρ ^ longCodeDegree (q := q) α * mass α)
          =
        ((longCodeDegree (q := q) α : ℝ) *
          ρ ^ longCodeDegree (q := q) α) * mass α := by ring
      _ ≤ longCodeDegreeTailBudget ρ d R * mass α :=
        mul_le_mul_of_nonneg_right hbudget hmass_nonneg
  have hbudget_mass :
      (∑ α ∈ highSet, longCodeDegreeTailBudget ρ d R * mass α)
        =
      longCodeDegreeTailBudget ρ d R *
        longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
    unfold longCodeHighDegreeFourierMass
    simp [highSet, mass, Finset.mul_sum]
  have hmass_le :
      longCodeDegreeTailBudget ρ d R *
          longCodeHighDegreeFourierMass (q := q) (R := R) d h
        ≤ longCodeDegreeTailBudget ρ d R * longCodeVariance h :=
    mul_le_mul_of_nonneg_left
      (longCodeHighDegreeFourierMass_le_variance (q := q) (R := R) d h)
      (longCodeDegreeTailBudget_nonneg ρ d R)
  calc
    (∑ i : Fin R,
      longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i)
        =
      ∑ α : LongCodePoint q R,
        if d < longCodeDegree (q := q) α then
          (longCodeDegree (q := q) α : ℝ) *
            (ρ ^ longCodeDegree (q := q) α * mass α)
        else
          0 := hsum_reindex
    _ =
      ∑ α ∈ highSet,
        (longCodeDegree (q := q) α : ℝ) *
          (ρ ^ longCodeDegree (q := q) α * mass α) := hsum_filter
    _ ≤ ∑ α ∈ highSet,
        longCodeDegreeTailBudget ρ d R * mass α := hbudget_sum
    _ =
      longCodeDegreeTailBudget ρ d R *
        longCodeHighDegreeFourierMass (q := q) (R := R) d h := hbudget_mass
    _ ≤ longCodeDegreeTailBudget ρ d R * longCodeVariance h := hmass_le

/--
For a bounded long-code function, the summed high-degree tail profile is at
most the finite degree-tail budget.
-/
theorem sum_longCodeHighDegreeWeightedInfluence_le_degreeTailBudget_of_unitInterval
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    (∑ i : Fin R,
      longCodeHighDegreeTailProfile (q := q) (R := R) ρ d h i)
      ≤ longCodeDegreeTailBudget ρ d R := by
  have hmain :=
    sum_longCodeHighDegreeWeightedInfluence_le_degreeTailBudget_mul_variance
      (q := q) (R := R) ρ d h
  have hvar : longCodeVariance h ≤ 1 :=
    longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
  have hbudget_nonneg : 0 ≤ longCodeDegreeTailBudget ρ d R :=
    longCodeDegreeTailBudget_nonneg ρ d R
  have htail :
      longCodeDegreeTailBudget ρ d R * longCodeVariance h
        ≤ longCodeDegreeTailBudget ρ d R := by
    calc
      longCodeDegreeTailBudget ρ d R * longCodeVariance h
          ≤ longCodeDegreeTailBudget ρ d R * 1 :=
        mul_le_mul_of_nonneg_left hvar hbudget_nonneg
      _ = longCodeDegreeTailBudget ρ d R := by ring
  exact hmain.trans htail

/--
For `[0, 1]`-valued `f` and `g`, the summed high-degree tail profiles of `f` and `g` together are
at most twice the tail budget.
-/
theorem sum_two_longCodeHighDegreeWeightedInfluence_le_two_degreeTailBudget_of_unitInterval
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    (∑ i : Fin R,
      longCodeTwoHighDegreeTailProfile (q := q) (R := R) ρ d f g i)
      ≤ 2 * longCodeDegreeTailBudget ρ d R := by
  have hf :=
    sum_longCodeHighDegreeWeightedInfluence_le_degreeTailBudget_of_unitInterval
      (q := q) (R := R) (ρ := ρ) (d := d) (h := f) hf0 hf1
  have hg :=
    sum_longCodeHighDegreeWeightedInfluence_le_degreeTailBudget_of_unitInterval
      (q := q) (R := R) (ρ := ρ) (d := d) (h := g) hg0 hg1
  simp only [longCodeTwoHighDegreeTailProfile]
  rw [Finset.sum_add_distrib]
  linarith

/--
For `0 ≤ ρ < 1`, one can choose the high-degree cutoff so that the finite
budget `max_{k>d, k≤R} k ρ^k` is small uniformly in the ambient dimension.
-/
theorem exists_degree_for_longCodeDegreeTailBudget_le
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ d : ℕ, ∀ R : ℕ, longCodeDegreeTailBudget ρ d R ≤ ε := by
  have hsmall_eventually :
      ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) * ρ ^ k < ε :=
    (tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1) (Iio_mem_nhds hε)
  rcases Filter.eventually_atTop.mp hsmall_eventually with ⟨d, hd⟩
  refine ⟨d, fun R => ?_⟩
  unfold longCodeDegreeTailBudget
  rw [Finset.sup'_le_iff]
  intro k _hk
  by_cases hdk : d < k
  · exact le_of_lt (by
      simpa [hdk] using hd k (Nat.le_of_lt hdk))
  · simp [hdk, hε.le]

/-- For `0 ≤ ρ < 1` and `ε > 0` there is a cutoff `d` with `2 · (tail budget) ≤ ε` in every
dimension `R`. -/
theorem exists_degree_for_two_longCodeDegreeTailBudget_le
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ d : ℕ, ∀ R : ℕ, 2 * longCodeDegreeTailBudget ρ d R ≤ ε := by
  have hhalf : 0 < ε / 2 := by linarith
  rcases exists_degree_for_longCodeDegreeTailBudget_le hρ0 hρ1 hhalf with ⟨d, hd⟩
  refine ⟨d, fun R => ?_⟩
  have hR := hd R
  linarith

/--
Uniform high-degree truncation for two bounded functions: for `0 ≤ ρ < 1` and `ε > 0` there is a
cutoff `d`, depending only on `ρ` and `ε`, such that for every dimension `R` and all
`[0, 1]`-valued `f`, `g`, the summed high-degree tail profile of `f` and `g` is at most `ε`.
-/
theorem exists_degree_for_two_longCodeHighDegreeTailProfile_sum_le
    {q : ℕ} [NeZero q] {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ d : ℕ,
      ∀ R : ℕ, ∀ f g : LongCodeRealFunc q R,
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
          (∑ i : Fin R,
            longCodeTwoHighDegreeTailProfile (q := q) (R := R) ρ d f g i)
            ≤ ε := by
  rcases exists_degree_for_two_longCodeDegreeTailBudget_le hρ0 hρ1 hε with ⟨d, hd⟩
  refine ⟨d, fun R f g hf0 hf1 hg0 hg1 => ?_⟩
  exact
    (sum_two_longCodeHighDegreeWeightedInfluence_le_two_degreeTailBudget_of_unitInterval
      (q := q) (R := R) ρ d f g hf0 hf1 hg0 hg1).trans (hd R)

end

end
end UniqueGames
