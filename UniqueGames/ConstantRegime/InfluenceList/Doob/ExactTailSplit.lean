import UniqueGames.ConstantRegime.InfluenceList.TailAware.Increment
import UniqueGames.LongCodeMOO.Smoothed.LastCoordBlock

/-!
# Exact last-support tail split for smoothed long-code Doob increments

The old high-degree tail-profile budget summed ordinary coordinate influences,
so a Fourier character of degree `r` was counted `r` times.  Rao's Doob reveal
chain counts each nonconstant character exactly once, at its largest support
coordinate.  This file packages that last-support profile and proves the
dimension-free tail budget used by the tail-aware Doob increment theorem:

`sum_i tail_i <= rho^(d+1) * Var(h)`.

For smoothed endpoints one uses `rho = lambda^2`, giving the paper's
`lambda^(2(d+1))` high-degree tail scale without any ambient-dimension or
degree factor.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- High-degree frequencies whose largest support coordinate is `i`. -/
def longCodeHighDegreeLastCoordBlockPred
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (α : LongCodePoint q R) : Prop :=
  α i ≠ 0 ∧ d < longCodeDegree (q := q) α ∧ ∀ j : Fin R, i < j → α j = 0

instance decidableLongCodeHighDegreeLastCoordBlockPred
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) :
    DecidablePred (longCodeHighDegreeLastCoordBlockPred (q := q) d i) := by
  classical
  intro α
  infer_instance

/--
Low-degree last-support weighted profile.  This is the scalar `a_i`/`b_i`
profile for the low-degree part of a smoothed Doob increment.
-/
def longCodeLowDegreeLastCoordProfile
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R =>
      longCodeLastCoordBlockPred (q := q) d i α)
    (fun α =>
      ρ ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/--
High-degree last-support weighted profile.  This is the scalar `h_i`/`n_i`
profile for the high-degree tail of a smoothed Doob increment.
-/
def longCodeHighDegreeLastCoordTailProfile
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R =>
      longCodeHighDegreeLastCoordBlockPred (q := q) d i α)
    (fun α =>
      ρ ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- Low-degree last-support profile, indexed by natural coordinates for finite tensor sums. -/
def longCodeLowDegreeLastCoordProfileNat
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) : ℕ → ℝ :=
  fun k =>
    if hk : k < R then
      longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d h ⟨k, hk⟩
    else 0

/-- High-degree last-support tail profile, indexed by natural coordinates for finite tensor sums. -/
def longCodeHighDegreeLastCoordTailProfileNat
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) : ℕ → ℝ :=
  fun k =>
    if hk : k < R then
      longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d h ⟨k, hk⟩
    else 0

theorem longCodeHighDegreeLastCoordBlockPred_unique
    {q R : ℕ} [NeZero q] {d : ℕ} {α : LongCodePoint q R} {i j : Fin R}
    (hi : longCodeHighDegreeLastCoordBlockPred (q := q) d i α)
    (hj : longCodeHighDegreeLastCoordBlockPred (q := q) d j α) :
    i = j := by
  by_contra hne
  have hij_or_hji : i < j ∨ j < i := lt_or_gt_of_ne hne
  cases hij_or_hji with
  | inl hij =>
      have hzero := hi.2.2 j hij
      exact hj.1 hzero
  | inr hji =>
      have hzero := hj.2.2 i hji
      exact hi.1 hzero

theorem longCodeLastCoordBlockPred_unique
    {q R : ℕ} [NeZero q] {d : ℕ} {α : LongCodePoint q R} {i j : Fin R}
    (hi : longCodeLastCoordBlockPred (q := q) d i α)
    (hj : longCodeLastCoordBlockPred (q := q) d j α) :
    i = j := by
  by_contra hne
  have hij_or_hji : i < j ∨ j < i := lt_or_gt_of_ne hne
  cases hij_or_hji with
  | inl hij =>
      have hzero := hi.2.2 j hij
      exact hj.1 hzero
  | inr hji =>
      have hzero := hj.2.2 i hji
      exact hi.1 hzero

theorem card_filter_longCodeLastCoordBlockPred_le_one
    {q R : ℕ} [NeZero q] (d : ℕ) (α : LongCodePoint q R) :
    ((Finset.univ : Finset (Fin R)).filter
        (fun i : Fin R => longCodeLastCoordBlockPred (q := q) d i α)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact longCodeLastCoordBlockPred_unique (q := q) hi hj

theorem card_filter_longCodeHighDegreeLastCoordBlockPred_le_one
    {q R : ℕ} [NeZero q] (d : ℕ) (α : LongCodePoint q R) :
    ((Finset.univ : Finset (Fin R)).filter
        (fun i : Fin R => longCodeHighDegreeLastCoordBlockPred (q := q) d i α)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact longCodeHighDegreeLastCoordBlockPred_unique (q := q) hi hj

theorem sum_if_longCodeHighDegreeLastCoordBlockPred_le
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (d : ℕ) (α : LongCodePoint q R) (mass : ℝ) (hmass : 0 ≤ mass) :
    (∑ i : Fin R,
        if longCodeHighDegreeLastCoordBlockPred (q := q) d i α then
          ρ ^ longCodeDegree (q := q) α * mass
        else 0)
      ≤
    if d < longCodeDegree (q := q) α then
      ρ ^ longCodeDegree (q := q) α * mass
    else 0 := by
  by_cases hdeg : d < longCodeDegree (q := q) α
  · let s : Finset (Fin R) :=
      Finset.univ.filter fun i : Fin R =>
        longCodeHighDegreeLastCoordBlockPred (q := q) d i α
    have hsum :
        (∑ i : Fin R,
            if longCodeHighDegreeLastCoordBlockPred (q := q) d i α then
              ρ ^ longCodeDegree (q := q) α * mass
            else 0)
          = (s.card : ℝ) * (ρ ^ longCodeDegree (q := q) α * mass) := by
      rw [← Finset.sum_filter]
      simp [s, nsmul_eq_mul]
    have hcard :
        (s.card : ℝ) ≤ 1 := by
      exact_mod_cast
        card_filter_longCodeHighDegreeLastCoordBlockPred_le_one
          (q := q) (R := R) d α
    have hw_nonneg : 0 ≤ ρ ^ longCodeDegree (q := q) α * mass :=
      mul_nonneg (pow_nonneg hρ0 _) hmass
    rw [hsum]
    simp [hdeg]
    nlinarith
  · have hzero :
        (∑ i : Fin R,
            if longCodeHighDegreeLastCoordBlockPred (q := q) d i α then
              ρ ^ longCodeDegree (q := q) α * mass
            else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _hi
      simp [longCodeHighDegreeLastCoordBlockPred, hdeg]
    rw [hzero]
    simp [hdeg]

theorem sum_if_longCodeLastCoordBlockPred_le
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (α : LongCodePoint q R) (mass : ℝ) (hmass : 0 ≤ mass) :
    (∑ i : Fin R,
        if longCodeLastCoordBlockPred (q := q) d i α then
          ρ ^ longCodeDegree (q := q) α * mass
        else 0)
      ≤
    if α ≠ 0 then mass else 0 := by
  by_cases hα : α ≠ 0
  · let s : Finset (Fin R) :=
      Finset.univ.filter fun i : Fin R =>
        longCodeLastCoordBlockPred (q := q) d i α
    have hsum :
        (∑ i : Fin R,
            if longCodeLastCoordBlockPred (q := q) d i α then
              ρ ^ longCodeDegree (q := q) α * mass
            else 0)
          = (s.card : ℝ) * (ρ ^ longCodeDegree (q := q) α * mass) := by
      rw [← Finset.sum_filter]
      simp [s, nsmul_eq_mul]
    have hcard :
        (s.card : ℝ) ≤ 1 := by
      exact_mod_cast
        card_filter_longCodeLastCoordBlockPred_le_one
          (q := q) (R := R) d α
    have hpow : ρ ^ longCodeDegree (q := q) α ≤ 1 :=
      pow_le_one₀ hρ0 hρ1
    have hw_nonneg : 0 ≤ ρ ^ longCodeDegree (q := q) α * mass :=
      mul_nonneg (pow_nonneg hρ0 _) hmass
    rw [hsum]
    simp [hα]
    nlinarith
  · have hzero :
        (∑ i : Fin R,
            if longCodeLastCoordBlockPred (q := q) d i α then
              ρ ^ longCodeDegree (q := q) α * mass
            else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _hi
      have hnotpred :
          ¬ longCodeLastCoordBlockPred (q := q) d i α := by
        intro hp
        apply hα
        intro hzero_alpha
        rw [hzero_alpha] at hp
        exact hp.1 rfl
      simp [hnotpred]
    rw [hzero]
    simp [hα]

theorem longCodeLowDegreeLastCoordProfile_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    0 ≤ longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d h i := by
  unfold longCodeLowDegreeLastCoordProfile
  exact Finset.sum_nonneg fun α _hα =>
    mul_nonneg (pow_nonneg hρ0 _)
      (Complex.normSq_nonneg (longCodeFourierCoeffReal (q := q) (R := R) h α))

theorem longCodeHighDegreeLastCoordTailProfile_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    0 ≤ longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d h i := by
  unfold longCodeHighDegreeLastCoordTailProfile
  exact Finset.sum_nonneg fun α _hα =>
    mul_nonneg (pow_nonneg hρ0 _)
      (Complex.normSq_nonneg (longCodeFourierCoeffReal (q := q) (R := R) h α))

theorem longCodeLowDegreeLastCoordProfileNat_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (d : ℕ) (h : LongCodeRealFunc q R) :
    ∀ k, k < R →
      0 ≤ longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d h k := by
  intro k hk
  simp [longCodeLowDegreeLastCoordProfileNat, hk,
    longCodeLowDegreeLastCoordProfile_nonneg (q := q) (R := R) hρ0 d h ⟨k, hk⟩]

theorem longCodeHighDegreeLastCoordTailProfileNat_nonneg
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (d : ℕ) (h : LongCodeRealFunc q R) :
    ∀ k, k < R →
      0 ≤ longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d h k := by
  intro k hk
  simp [longCodeHighDegreeLastCoordTailProfileNat, hk,
    longCodeHighDegreeLastCoordTailProfile_nonneg (q := q) (R := R) hρ0 d h ⟨k, hk⟩]

theorem sum_range_longCodeLowDegreeLastCoordProfileNat_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    (Finset.range R).sum
        (fun k => longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d h k)
      =
    ∑ i : Fin R, longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d h i := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d h k) R]
  simp [longCodeLowDegreeLastCoordProfileNat]

theorem sum_range_longCodeHighDegreeLastCoordTailProfileNat_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    (Finset.range R).sum
        (fun k =>
          longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d h k)
      =
    ∑ i : Fin R,
      longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d h i := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d h k) R]
  simp [longCodeHighDegreeLastCoordTailProfileNat]

theorem sum_longCodeLowDegreeLastCoordProfile_le_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) :
    (∑ i : Fin R, longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d h i)
      ≤ longCodeVariance h := by
  classical
  let mass : LongCodePoint q R → ℝ :=
    fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
  have hsum_reindex :
      (∑ i : Fin R, longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d h i)
        =
      ∑ α : LongCodePoint q R,
        ∑ i : Fin R,
          if longCodeLastCoordBlockPred (q := q) d i α then
            ρ ^ longCodeDegree (q := q) α * mass α
          else 0 := by
    unfold longCodeLowDegreeLastCoordProfile
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  have hinner :
      (∑ α : LongCodePoint q R,
        ∑ i : Fin R,
          if longCodeLastCoordBlockPred (q := q) d i α then
            ρ ^ longCodeDegree (q := q) α * mass α
          else 0)
        ≤
      ∑ α : LongCodePoint q R, if α ≠ 0 then mass α else 0 := by
    exact Finset.sum_le_sum fun α _hα =>
      sum_if_longCodeLastCoordBlockPred_le
        (q := q) (R := R) hρ0 hρ1 d α (mass α)
        (Complex.normSq_nonneg _)
  have hvariance_filter :
      (∑ α : LongCodePoint q R, if α ≠ 0 then mass α else 0)
        =
      longCodeVariance h := by
    rw [longCodeVariance_eq_sum_nonzero_fourierMass (q := q) (R := R) h]
    rw [← Finset.sum_filter]
  calc
    (∑ i : Fin R, longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d h i)
        =
      ∑ α : LongCodePoint q R,
        ∑ i : Fin R,
          if longCodeLastCoordBlockPred (q := q) d i α then
            ρ ^ longCodeDegree (q := q) α * mass α
          else 0 := hsum_reindex
    _ ≤ ∑ α : LongCodePoint q R, if α ≠ 0 then mass α else 0 := hinner
    _ = longCodeVariance h := hvariance_filter

theorem sum_longCodeHighDegreeLastCoordTailProfile_le_powTail_mul_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) :
    (∑ i : Fin R,
      longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d h i)
      ≤ ρ ^ (d + 1) * longCodeVariance h := by
  classical
  let mass : LongCodePoint q R → ℝ :=
    fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
  let highSet : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      d < longCodeDegree (q := q) α
  have hsum_reindex :
      (∑ i : Fin R,
        longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d h i)
        =
      ∑ α : LongCodePoint q R,
        ∑ i : Fin R,
          if longCodeHighDegreeLastCoordBlockPred (q := q) d i α then
            ρ ^ longCodeDegree (q := q) α * mass α
          else 0 := by
    unfold longCodeHighDegreeLastCoordTailProfile
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  have hinner :
      (∑ α : LongCodePoint q R,
        ∑ i : Fin R,
          if longCodeHighDegreeLastCoordBlockPred (q := q) d i α then
            ρ ^ longCodeDegree (q := q) α * mass α
          else 0)
        ≤
      ∑ α : LongCodePoint q R,
        if d < longCodeDegree (q := q) α then
          ρ ^ longCodeDegree (q := q) α * mass α
        else 0 := by
    exact Finset.sum_le_sum fun α _hα =>
      sum_if_longCodeHighDegreeLastCoordBlockPred_le
        (q := q) (R := R) hρ0 d α (mass α)
        (Complex.normSq_nonneg _)
  have hfilter :
      (∑ α : LongCodePoint q R,
        if d < longCodeDegree (q := q) α then
          ρ ^ longCodeDegree (q := q) α * mass α
        else 0)
        =
      ∑ α ∈ highSet, ρ ^ longCodeDegree (q := q) α * mass α := by
    rw [← Finset.sum_filter]
  have hpow_sum :
      (∑ α ∈ highSet, ρ ^ longCodeDegree (q := q) α * mass α)
        ≤
      ∑ α ∈ highSet, ρ ^ (d + 1) * mass α := by
    refine Finset.sum_le_sum ?_
    intro α hα
    have hdeg : d < longCodeDegree (q := q) α := by
      exact (Finset.mem_filter.mp hα).2
    have hpow : ρ ^ longCodeDegree (q := q) α ≤ ρ ^ (d + 1) :=
      pow_le_pow_of_le_one hρ0 hρ1 (Nat.succ_le_of_lt hdeg)
    exact mul_le_mul_of_nonneg_right hpow (Complex.normSq_nonneg _)
  have hmass_eq :
      (∑ α ∈ highSet, ρ ^ (d + 1) * mass α)
        =
      ρ ^ (d + 1) * longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
    unfold longCodeHighDegreeFourierMass
    simp [highSet, mass, Finset.mul_sum]
  have hmass_le :
      ρ ^ (d + 1) * longCodeHighDegreeFourierMass (q := q) (R := R) d h
        ≤ ρ ^ (d + 1) * longCodeVariance h :=
    mul_le_mul_of_nonneg_left
      (longCodeHighDegreeFourierMass_le_variance (q := q) (R := R) d h)
      (pow_nonneg hρ0 _)
  calc
    (∑ i : Fin R,
      longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d h i)
        =
      ∑ α : LongCodePoint q R,
        ∑ i : Fin R,
          if longCodeHighDegreeLastCoordBlockPred (q := q) d i α then
            ρ ^ longCodeDegree (q := q) α * mass α
          else 0 := hsum_reindex
    _ ≤
      ∑ α : LongCodePoint q R,
        if d < longCodeDegree (q := q) α then
          ρ ^ longCodeDegree (q := q) α * mass α
        else 0 := hinner
    _ = ∑ α ∈ highSet, ρ ^ longCodeDegree (q := q) α * mass α := hfilter
    _ ≤ ∑ α ∈ highSet, ρ ^ (d + 1) * mass α := hpow_sum
    _ = ρ ^ (d + 1) * longCodeHighDegreeFourierMass (q := q) (R := R) d h := hmass_eq
    _ ≤ ρ ^ (d + 1) * longCodeVariance h := hmass_le

theorem sum_longCodeHighDegreeLastCoordTailProfile_le_powTail_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R)
    (hh0 : ∀ x : LongCodePoint q R, 0 ≤ h x)
    (hh1 : ∀ x : LongCodePoint q R, h x ≤ 1) :
    (∑ i : Fin R,
      longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d h i)
      ≤ ρ ^ (d + 1) := by
  have hmain :=
    sum_longCodeHighDegreeLastCoordTailProfile_le_powTail_mul_variance
      (q := q) (R := R) hρ0 hρ1 d h
  have hvar : longCodeVariance h ≤ 1 :=
    longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
  have hpow_nonneg : 0 ≤ ρ ^ (d + 1) := pow_nonneg hρ0 _
  calc
    (∑ i : Fin R,
      longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d h i)
        ≤ ρ ^ (d + 1) * longCodeVariance h := hmain
    _ ≤ ρ ^ (d + 1) * 1 :=
        mul_le_mul_of_nonneg_left hvar hpow_nonneg
    _ = ρ ^ (d + 1) := by ring

theorem sum_two_longCodeHighDegreeLastCoordTailProfile_le_two_powTail_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1) :
    (∑ i : Fin R,
      longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d f i) +
        (∑ i : Fin R,
          longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d g i)
      ≤ 2 * ρ ^ (d + 1) := by
  have hf :=
    sum_longCodeHighDegreeLastCoordTailProfile_le_powTail_of_unitInterval
      (q := q) (R := R) hρ0 hρ1 d f hf0 hf1
  have hg :=
    sum_longCodeHighDegreeLastCoordTailProfile_le_powTail_of_unitInterval
      (q := q) (R := R) hρ0 hρ1 d g hg0 hg1
  linarith

theorem longCodeLowDegreeLastCoordProfile_le_lowDegreeInfluence
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d h i
      ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  let mass : LongCodePoint q R → ℝ :=
    fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
  have hweighted :
      longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d h i
        ≤
      Finset.sum
        (Finset.univ.filter fun α : LongCodePoint q R =>
          longCodeLastCoordBlockPred (q := q) d i α)
        (fun α => mass α) := by
    unfold longCodeLowDegreeLastCoordProfile
    refine Finset.sum_le_sum ?_
    intro α _hα
    have hpow : ρ ^ longCodeDegree (q := q) α ≤ 1 :=
      pow_le_one₀ hρ0 hρ1
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hpow
  have hsubset :
      Finset.sum
        (Finset.univ.filter fun α : LongCodePoint q R =>
          longCodeLastCoordBlockPred (q := q) d i α)
        (fun α => mass α)
        ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
    unfold longCodeLowDegreeInfluence
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by
        intro α hα
        simp only [Finset.mem_filter] at ⊢
        have hα' :
            α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d ∧
              ∀ j : Fin R, i < j → α j = 0 := by
          exact (Finset.mem_filter.mp hα).2
        exact ⟨by simp, hα'.1, hα'.2.1⟩)
      (by
        intro α _hα _hnot
        exact Complex.normSq_nonneg _)
  exact hweighted.trans hsubset

/--
Concrete scalar tail-aware Doob bound for the smoothed long-code Fourier split.

The low-degree scalars are the last-support low-degree Fourier masses, while
the high-degree scalars are the last-support smoothed tail masses.  Since a
high-degree Fourier character is charged only to its largest support coordinate,
the total tail budget is `2 * ρ^(d+1)` for the two endpoints, with no factor
depending on the ambient dimension or on the degree.
-/
theorem sum_tailAwareDoobMixedScale_le_longCodeLastCoordProfiles
    {q R : ℕ} [NeZero q] {ρ K τ Rtail : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hK : 0 ≤ K)
    (d : ℕ) (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g i)
            ≤ τ)
    (htail : 2 * ρ ^ (d + 1) ≤ Rtail)
    (hRtail_le_one : Rtail ≤ 1) :
    (Finset.range R).sum
        (fun k =>
          tailAwareDoobMixedScale K
            (longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d f k)
            (longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d g k)
            (longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d f k)
            (longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d g k))
      ≤ tailAwareDoobConstant K * (Real.sqrt τ + Real.sqrt Rtail) := by
  let a : ℕ → ℝ := longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d f
  let b : ℕ → ℝ := longCodeLowDegreeLastCoordProfileNat (q := q) (R := R) ρ d g
  let tailF : ℕ → ℝ :=
    longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d f
  let tailG : ℕ → ℝ :=
    longCodeHighDegreeLastCoordTailProfileNat (q := q) (R := R) ρ d g
  have ha_nonneg : ∀ k, k < R → 0 ≤ a k := by
    intro k hk
    simpa [a] using
      longCodeLowDegreeLastCoordProfileNat_nonneg (q := q) (R := R) hρ0 d f k hk
  have hb_nonneg : ∀ k, k < R → 0 ≤ b k := by
    intro k hk
    simpa [b] using
      longCodeLowDegreeLastCoordProfileNat_nonneg (q := q) (R := R) hρ0 d g k hk
  have htailF_nonneg : ∀ k, k < R → 0 ≤ tailF k := by
    intro k hk
    simpa [tailF] using
      longCodeHighDegreeLastCoordTailProfileNat_nonneg (q := q) (R := R) hρ0 d f k hk
  have htailG_nonneg : ∀ k, k < R → 0 ≤ tailG k := by
    intro k hk
    simpa [tailG] using
      longCodeHighDegreeLastCoordTailProfileNat_nonneg (q := q) (R := R) hρ0 d g k hk
  have hmin : ∀ k, k < R → min (a k) (b k) ≤ τ := by
    intro k hk
    have hf_profile :
        longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d f ⟨k, hk⟩
          ≤ longCodeLowDegreeInfluence (q := q) (R := R) d f ⟨k, hk⟩ :=
      longCodeLowDegreeLastCoordProfile_le_lowDegreeInfluence
        (q := q) (R := R) hρ0 hρ1 d f ⟨k, hk⟩
    have hg_profile :
        longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d g ⟨k, hk⟩
          ≤ longCodeLowDegreeInfluence (q := q) (R := R) d g ⟨k, hk⟩ :=
      longCodeLowDegreeLastCoordProfile_le_lowDegreeInfluence
        (q := q) (R := R) hρ0 hρ1 d g ⟨k, hk⟩
    have hmin_profile :
        min (a k) (b k) ≤
          min
            (longCodeLowDegreeInfluence (q := q) (R := R) d f ⟨k, hk⟩)
            (longCodeLowDegreeInfluence (q := q) (R := R) d g ⟨k, hk⟩) := by
      simpa [a, b, longCodeLowDegreeLastCoordProfileNat, hk] using
        min_le_min hf_profile hg_profile
    exact hmin_profile.trans (hno ⟨k, hk⟩)
  have hasum : (Finset.range R).sum (fun k => a k) ≤ 1 := by
    have hfin :
        (∑ i : Fin R,
          longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d f i)
          ≤ 1 :=
      (sum_longCodeLowDegreeLastCoordProfile_le_variance
        (q := q) (R := R) hρ0 hρ1 d f).trans
        (longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hf0 hf1)
    dsimp [a]
    rw [sum_range_longCodeLowDegreeLastCoordProfileNat_eq]
    exact hfin
  have hbsum : (Finset.range R).sum (fun k => b k) ≤ 1 := by
    have hfin :
        (∑ i : Fin R,
          longCodeLowDegreeLastCoordProfile (q := q) (R := R) ρ d g i)
          ≤ 1 :=
      (sum_longCodeLowDegreeLastCoordProfile_le_variance
        (q := q) (R := R) hρ0 hρ1 d g).trans
        (longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hg0 hg1)
    dsimp [b]
    rw [sum_range_longCodeLowDegreeLastCoordProfileNat_eq]
    exact hfin
  have htail_sum :
      (Finset.range R).sum (fun k => tailF k) +
          (Finset.range R).sum (fun k => tailG k) ≤ Rtail := by
    have htwo :
        (∑ i : Fin R,
          longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d f i) +
            (∑ i : Fin R,
              longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d g i)
          ≤ 2 * ρ ^ (d + 1) :=
      sum_two_longCodeHighDegreeLastCoordTailProfile_le_two_powTail_of_unitInterval
        (q := q) (R := R) hρ0 hρ1 d f g hf0 hf1 hg0 hg1
    calc
      (Finset.range R).sum (fun k => tailF k) +
          (Finset.range R).sum (fun k => tailG k)
          =
        (∑ i : Fin R,
          longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d f i) +
            (∑ i : Fin R,
              longCodeHighDegreeLastCoordTailProfile (q := q) (R := R) ρ d g i) := by
          dsimp [tailF, tailG]
          rw [sum_range_longCodeHighDegreeLastCoordTailProfileNat_eq,
            sum_range_longCodeHighDegreeLastCoordTailProfileNat_eq]
      _ ≤ 2 * ρ ^ (d + 1) := htwo
      _ ≤ Rtail := htail
  have hmain :=
    sum_tailAwareDoobMixedScale_le
      R a b tailF tailG hK ha_nonneg hb_nonneg htailF_nonneg htailG_nonneg
      hmin hasum hbsum htail_sum hRtail_le_one
  simpa [a, b, tailF, tailG] using hmain

end

end UniqueGames.ConstantRegime
