import UniqueGames.DKKMS.Reduction.Weight

/-!
# Approximating a probability weight by integer multiplicities

A weighted game is simulated by an unweighted one by giving each weighted edge `e` a whole number
`m e` of copies; the simulated weight is then `m e / ∑ m`.  This file supplies the rounding
(`exists_round_weights`), used by `Blowup.exists_game_aux`.

The completeness side of the simulation must be exact (the unweighted game must satisfy `Yes t`
whenever the weighted one does), so it is not enough for `m / ∑ m` to be close to `w` in `ℓ¹`.
`exists_round_weights` therefore takes a distinguished set `U` (in the application: the edges
satisfied by an optimal assignment) and rounds *up* on `U` and *down* off it, which makes the
simulated mass of `U` at least its true mass.  Both properties hold simultaneously because rounding
up on `U` and down elsewhere moves the ratio `∑_U m / ∑ m` in the right direction. At scale `M₀`,
each unnormalized multiplicity differs from `w e * M₀` by at most one. With `n = s.card` and
`M = ∑ m`, the normalized error is bounded by `(1 + w e * n) / M`; summing these bounds and choosing
the scale sufficiently large gives the required `ℓ¹` estimate.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-- The ceiling and the floor both lie within `1` of the value. -/
theorem round_mult_bounds {x : ℝ} (hx : 0 ≤ x) :
    (x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) ≤ x + 1) ∧ (x - 1 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x) := by
  have hc1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hf1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hf2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  exact ⟨⟨hc1, by linarith⟩, ⟨by linarith, hf1⟩⟩

/-- **Rounding a probability weight to integer multiplicities.**

Given a probability weight `w` on a finite set `s`, a subset `U ⊆ s` and `ε > 0`, there are
multiplicities `m` supported on `s`, with positive total, whose normalization is within `ε` of `w`
in `ℓ¹` and whose normalized mass on `U` is at least `∑_{e ∈ U} w e`. -/
theorem exists_round_weights {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ e ∈ s, 0 ≤ w e) (hsum : ∑ e ∈ s, w e = 1) {U : Finset ι} (hU : U ⊆ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ι → ℕ, (∀ e, e ∉ s → m e = 0) ∧ 0 < ∑ e ∈ s, m e ∧
      (∑ e ∈ U, w e) * (∑ e ∈ s, (m e : ℝ)) ≤ ∑ e ∈ U, (m e : ℝ) ∧
      ∑ e ∈ s, |(m e : ℝ) / (∑ e' ∈ s, (m e' : ℝ)) - w e| ≤ ε := by
  classical
  have hsne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with rfl | h
    · simp at hsum
    · exact h
  set n : ℝ := (s.card : ℝ) with hn
  have hnpos : (0 : ℝ) < n := by
    rw [hn]; exact_mod_cast Finset.card_pos.2 hsne
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (n + 2 * n / ε)
  have hquot : (0 : ℝ) < 2 * n / ε := by positivity
  set m : ι → ℕ := fun e => if e ∈ U then ⌈w e * M₀⌉₊ else if e ∈ s then ⌊w e * M₀⌋₊ else 0
    with hmdef
  -- pointwise bounds
  have hbound : ∀ e ∈ s, w e * M₀ - 1 ≤ (m e : ℝ) ∧ (m e : ℝ) ≤ w e * M₀ + 1 := by
    intro e he
    have hx : (0 : ℝ) ≤ w e * M₀ := mul_nonneg (hw e he) (Nat.cast_nonneg _)
    obtain ⟨⟨hc1, hc2⟩, ⟨hf1, hf2⟩⟩ := round_mult_bounds hx
    by_cases hU' : e ∈ U
    · simp only [hmdef, ite_eq_left hU']; exact ⟨by linarith, hc2⟩
    · simp only [hmdef, ite_eq_right hU', ite_eq_left he]; exact ⟨hf1, by linarith⟩
  have hUlow : ∀ e ∈ U, w e * M₀ ≤ (m e : ℝ) := by
    intro e he
    have hx : (0 : ℝ) ≤ w e * M₀ := mul_nonneg (hw e (hU he)) (Nat.cast_nonneg _)
    simp only [hmdef, ite_eq_left he]
    exact (round_mult_bounds hx).1.1
  have hUhigh : ∀ e ∈ s, e ∉ U → (m e : ℝ) ≤ w e * M₀ := by
    intro e he hne
    have hx : (0 : ℝ) ≤ w e * M₀ := mul_nonneg (hw e he) (Nat.cast_nonneg _)
    simp only [hmdef, ite_eq_right hne, ite_eq_left he]
    exact (round_mult_bounds hx).2.2
  set M : ℝ := ∑ e ∈ s, (m e : ℝ) with hMdef
  -- `M` is within `#s` of `M₀`
  have hMlow : (M₀ : ℝ) - n ≤ M := by
    have h1 : ∑ e ∈ s, (w e * M₀ - 1) ≤ M := Finset.sum_le_sum fun e he => (hbound e he).1
    have h2 : ∑ e ∈ s, (w e * M₀ - 1) = (M₀ : ℝ) - n := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      simp [hn]
    linarith [h2 ▸ h1]
  have hMhigh : M ≤ (M₀ : ℝ) + n := by
    have h1 : M ≤ ∑ e ∈ s, (w e * M₀ + 1) := Finset.sum_le_sum fun e he => (hbound e he).2
    have h2 : ∑ e ∈ s, (w e * M₀ + 1) = (M₀ : ℝ) + n := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      simp [hn]
    linarith [h2 ▸ h1]
  have hMbig : 2 * n / ε ≤ M := by linarith
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hquot hMbig
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro e he
    have hne : e ∉ U := fun h => he (hU h)
    simp only [hmdef, ite_eq_right hne, ite_eq_right he]
  · have : ((∑ e ∈ s, m e : ℕ) : ℝ) = M := by rw [hMdef, Nat.cast_sum]
    exact_mod_cast this ▸ hMpos
  · -- the mass of `U` is not lost
    set p : ℝ := ∑ e ∈ U, w e with hp
    set A : ℝ := ∑ e ∈ U, (m e : ℝ) with hA
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun e he => hw e (hU he)
    have hp1 : p ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hU fun e he _ => hw e he
    have hAlow : p * M₀ ≤ A := by
      rw [hp, Finset.sum_mul]
      exact Finset.sum_le_sum hUlow
    have hBhigh : M - A ≤ (1 - p) * M₀ := by
      have hsplit : M - A = ∑ e ∈ s \ U, (m e : ℝ) := by
        rw [hMdef, hA, ← Finset.sum_sdiff hU]; ring
      have hwsplit : (1 : ℝ) - p = ∑ e ∈ s \ U, w e := by
        rw [hp, ← hsum, ← Finset.sum_sdiff hU]; ring
      rw [hsplit, hwsplit, Finset.sum_mul]
      exact Finset.sum_le_sum fun e he =>
        hUhigh e (Finset.mem_sdiff.1 he).1 (Finset.mem_sdiff.1 he).2
    nlinarith [hAlow, hBhigh, hp0, hp1]
  · -- the `ℓ¹` bound
    have hkey : ∀ e ∈ s, |(m e : ℝ) / M - w e| ≤ (1 + w e * n) / M := by
      intro e he
      have hsub : (m e : ℝ) / M - w e = ((m e : ℝ) - w e * M) / M := by
        field_simp
      have hb : |(m e : ℝ) - w e * M| ≤ 1 + w e * n := by
        have h1 : |(m e : ℝ) - w e * M₀| ≤ 1 := by
          obtain ⟨hl, hr⟩ := hbound e he
          rw [abs_le]; constructor <;> linarith
        have h2 : |w e * ((M₀ : ℝ) - M)| ≤ w e * n := by
          rw [abs_mul, abs_of_nonneg (hw e he)]
          exact mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith)
            (hw e he)
        calc |(m e : ℝ) - w e * M| = |((m e : ℝ) - w e * M₀) + w e * ((M₀ : ℝ) - M)| := by
              ring_nf
          _ ≤ |(m e : ℝ) - w e * M₀| + |w e * ((M₀ : ℝ) - M)| := abs_add_le _ _
          _ ≤ 1 + w e * n := by linarith
      rw [hsub, abs_div, abs_of_pos hMpos]
      gcongr
    calc ∑ e ∈ s, |(m e : ℝ) / M - w e| ≤ ∑ e ∈ s, (1 + w e * n) / M :=
          Finset.sum_le_sum hkey
      _ = (2 * n) / M := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
          simp [hn]; ring
      _ ≤ ε := by
          rw [div_le_iff₀ hMpos]
          have : 2 * n / ε * ε ≤ M * ε := by
            exact mul_le_mul_of_nonneg_right hMbig (le_of_lt hε)
          rw [div_mul_cancel₀] at this
          · linarith
          · exact ne_of_gt hε

end UniqueGames.DKKMS
