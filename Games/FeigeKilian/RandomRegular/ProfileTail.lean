import Games.FeigeKilian.RandomRegular.BadCountProfile

/-!
# Feige--Kilian: the geometric tail of the bad-pairing profile sum

The ratio of consecutive terms of the factorial profile `configurationPairingProfile N a j` is
`configurationPairingRatio (N/2) a j`, which decreases in `j`. This file bounds the profile sum
over bad strata (`j > k |Q| / 8`) by a geometric series starting at the first bad index `j₀`:
if the ratio at `j₀` is at most `ρ < 1`, the sum is at most `profile(j₀) / (1 - ρ)`. For
`4 ≤ d`, `16 ≤ k` and `d |Q| ≤ n` the ratio at `j₀ = k |Q| / 8 + 1` is at most `1/2`, so the number
of simple pairings bad at `Q` is at most `2 · profile(j₀)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `2j + 2 ≤ a` and the profile ratio at `j` is at most `ρ`, then
`profile(j + 1) ≤ ρ · profile(j)`. -/
theorem configurationPairingProfile_succ_le_mul_of_ratio
    {N a j : ℕ} {ρ : ℚ}
    (hstep : 2 * j + 2 ≤ a)
    (hρ : configurationPairingRatio (N / 2) a j ≤ ρ) :
    configurationPairingProfile N a (j + 1) ≤
      ρ * configurationPairingProfile N a j := by
  have hdiv :=
    configurationPairingProfile_succ_div (N := N) (a := a) (j := j) hstep
  have hdiv' :
      configurationPairingProfile N a (j + 1) /
          configurationPairingProfile N a j =
        configurationPairingRatio (N / 2) a j := by
    simpa [configurationPairingRatio] using hdiv
  have hpos : 0 < configurationPairingProfile N a j := by
    unfold configurationPairingProfile
    positivity
  have heq :=
    (div_eq_iff (ne_of_gt hpos)).mp hdiv'
  calc
    configurationPairingProfile N a (j + 1) =
        configurationPairingRatio (N / 2) a j *
          configurationPairingProfile N a j := heq
    _ ≤ ρ * configurationPairingProfile N a j :=
      mul_le_mul_of_nonneg_right hρ hpos.le

/-- If `a ≤ N/2`, `j₀ ≤ a/2` and the profile ratio at `j₀` is at most `ρ ∈ [0, 1)`, then the sum of
`profile(j)` over `j₀ ≤ j ≤ a/2` is at most `profile(j₀) / (1 - ρ)`. -/
theorem configurationPairingProfile_shifted_tail_le_geometric
    {N a j₀ : ℕ} {ρ : ℚ}
    (haHalf : a ≤ N / 2)
    (hstart : j₀ ≤ a / 2)
    (hfirst : configurationPairingRatio (N / 2) a j₀ ≤ ρ)
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    ∑ t ∈ Finset.range (a / 2 - j₀ + 1),
        configurationPairingProfile N a (j₀ + t) ≤
      configurationPairingProfile N a j₀ / (1 - ρ) := by
  have hratio_le :
      ∀ j, j₀ ≤ j → j < a / 2 →
        configurationPairingRatio (N / 2) a j ≤ ρ := by
    intro j hj₀
    induction j, hj₀ using Nat.le_induction with
    | base =>
        intro hjM
        exact hfirst
    | succ j hj₀ ih =>
        intro hjM
        apply (configurationPairingRatio_succ_le haHalf (by omega)).trans
        exact ih (by omega)
  have hprofile_le :
      ∀ t, t < a / 2 - j₀ + 1 →
        configurationPairingProfile N a (j₀ + t) ≤
          configurationPairingProfile N a j₀ * ρ ^ t := by
    intro t ht
    induction t with
    | zero =>
        simp
    | succ t ih =>
        have hih := ih (by omega)
        have hcurrent : j₀ + t < a / 2 := by omega
        have hstep : 2 * (j₀ + t) + 2 ≤ a := by omega
        have hdec :=
          configurationPairingProfile_succ_le_mul_of_ratio hstep
            (hratio_le (j₀ + t) (by omega) hcurrent)
        calc
          configurationPairingProfile N a (j₀ + (t + 1)) =
              configurationPairingProfile N a ((j₀ + t) + 1) := by
                rfl
          _ ≤ ρ * configurationPairingProfile N a (j₀ + t) := hdec
          _ ≤ ρ * (configurationPairingProfile N a j₀ * ρ ^ t) :=
            mul_le_mul_of_nonneg_left hih hρ0
          _ = configurationPairingProfile N a j₀ * ρ ^ (t + 1) := by
            rw [pow_succ]
            ring
  have hpointwise :
      ∀ t ∈ Finset.range (a / 2 - j₀ + 1),
        configurationPairingProfile N a (j₀ + t) ≤
          configurationPairingProfile N a j₀ * ρ ^ t := by
    intro t ht
    exact hprofile_le t (Finset.mem_range.mp ht)
  calc
    ∑ t ∈ Finset.range (a / 2 - j₀ + 1),
        configurationPairingProfile N a (j₀ + t) ≤
        ∑ t ∈ Finset.range (a / 2 - j₀ + 1),
          configurationPairingProfile N a j₀ * ρ ^ t :=
      Finset.sum_le_sum hpointwise
    _ = configurationPairingProfile N a j₀ *
        (∑ t ∈ Finset.range (a / 2 - j₀ + 1), ρ ^ t) := by
      rw [Finset.mul_sum]
    _ ≤ configurationPairingProfile N a j₀ / (1 - ρ) := by
      have hP : 0 ≤ configurationPairingProfile N a j₀ := by
        unfold configurationPairingProfile
        positivity
      have hden : 0 < 1 - ρ := by linarith
      have hgeom :=
        geom_sum_mul_neg ρ (a / 2 - j₀ + 1)
      have hgeom_le' :
          (∑ t ∈ Finset.range (a / 2 - j₀ + 1), ρ ^ t) ≤
            1 / (1 - ρ) := by
        apply (le_div_iff₀ hden).2
        calc
          (∑ t ∈ Finset.range (a / 2 - j₀ + 1), ρ ^ t) * (1 - ρ) =
              1 - ρ ^ (a / 2 - j₀ + 1) := hgeom
          _ ≤ 1 := by
            have hpow : 0 ≤ ρ ^ (a / 2 - j₀ + 1) := by positivity
            linarith
      have hgeom_le :
          (∑ t ∈ Finset.range (a / 2 - j₀ + 1), ρ ^ t) ≤
            (1 - ρ)⁻¹ := by
        simpa [one_div] using hgeom_le'
      have hmul := mul_le_mul_of_nonneg_left hgeom_le hP
      simpa [div_eq_mul_inv] using hmul

/-- If every bad index `j` (with `k q < 8 j`) satisfies `j₀ ≤ j`, the guarded profile sum over bad
feasible strata is at most the sum of `profile(j)` over `j₀ ≤ j ≤ a/2`. -/
theorem configurationBadProfileSum_le_shifted_tail
    {N a q k j₀ : ℕ}
    (hstart : j₀ ≤ a / 2)
    (hthreshold : ∀ j, ¬ (8 * j ≤ k * q) → j₀ ≤ j) :
    (∑ j : Fin (a + 1),
        if ¬ (8 * (j : ℕ) ≤ k * q) then
          if 2 * (j : ℕ) ≤ a then
            configurationPairingProfile N a j.1
          else 0
        else 0) ≤
      ∑ t ∈ Finset.range (a / 2 - j₀ + 1),
        configurationPairingProfile N a (j₀ + t) := by
  let B : Finset ℕ :=
    (Finset.range (a + 1)).filter
      (fun j : ℕ => ¬ (8 * j ≤ k * q) ∧ 2 * j ≤ a)
  have hsource :
      (∑ j : Fin (a + 1),
          if ¬ (8 * (j : ℕ) ≤ k * q) then
            if 2 * (j : ℕ) ≤ a then
              configurationPairingProfile N a j.1
            else 0
          else 0) =
        ∑ j ∈ B, configurationPairingProfile N a j := by
    have hsum :
        (∑ j : Fin (a + 1),
            if ¬ (8 * (j : ℕ) ≤ k * q) then
              if 2 * (j : ℕ) ≤ a then
                configurationPairingProfile N a j.1
              else 0
            else 0) =
          ∑ j ∈ Finset.range (a + 1),
            if ¬ (8 * j ≤ k * q) then
              if 2 * j ≤ a then
                configurationPairingProfile N a j
              else 0
            else 0 := by
      simpa using
        (Fin.sum_univ_eq_sum_range
          (fun j : ℕ =>
            if ¬ (8 * j ≤ k * q) then
              if 2 * j ≤ a then
                configurationPairingProfile N a j
              else 0
            else 0) (a + 1))
    rw [hsum]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_filter]
    rw [Finset.filter_filter]
  let T : Finset ℕ := Finset.range (a / 2 - j₀ + 1)
  have himage :
      (∑ j ∈ B, configurationPairingProfile N a j) =
        ∑ t ∈ B.image (fun j => j - j₀),
          configurationPairingProfile N a (j₀ + t) := by
    symm
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      have hjB := Finset.mem_filter.mp hj
      have hjlower := hthreshold j hjB.2.1
      have hjsimp : j₀ + (j - j₀) = j := by omega
      rw [hjsimp]
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁B := Finset.mem_filter.mp hj₁
      have hj₂B := Finset.mem_filter.mp hj₂
      have h₁ := hthreshold j₁ hj₁B.2.1
      have h₂ := hthreshold j₂ hj₂B.2.1
      change j₁ - j₀ = j₂ - j₀ at heq
      omega
  have hsubset : B.image (fun j => j - j₀) ⊆ T := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    have hjB := Finset.mem_filter.mp hj
    have hjlower := hthreshold j hjB.2.1
    have hjupper : j ≤ a / 2 := by omega
    exact Finset.mem_range.mpr (by omega)
  have hle :
      (∑ t ∈ B.image (fun j => j - j₀),
          configurationPairingProfile N a (j₀ + t)) ≤
        ∑ t ∈ T, configurationPairingProfile N a (j₀ + t) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro t ht hnot
    unfold configurationPairingProfile
    positivity
  rw [hsource, himage]
  exact hle

/-- If every bad index is at least `j₀ ≤ |Q| d / 2` and the profile ratio at `j₀` is at most
`ρ ∈ [0, 1)`, the number of simple pairings bad at `Q` is at most `profile(j₀) / (1 - ρ)`. -/
theorem simplePairingBadCarrier_rat_le_firstBadProfile_div
    {n d k : ℕ} (Q : Finset (Fin n)) {j₀ : ℕ} {ρ : ℚ}
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2)
    (hstart : j₀ ≤ (Q.card * d) / 2)
    (hthreshold : ∀ j, ¬ (8 * j ≤ k * Q.card) → j₀ ≤ j)
    (hfirst :
      configurationPairingRatio ((n * d) / 2) (Q.card * d) j₀ ≤ ρ)
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
      configurationPairingProfile (n * d) (Q.card * d) j₀ / (1 - ρ) := by
  calc
    (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
        ∑ j : Fin (Q.card * d + 1),
          if ¬ (8 * (j : ℕ) ≤ k * Q.card) then
            if 2 * (j : ℕ) ≤ Q.card * d then
              configurationPairingProfile (n * d) (Q.card * d) j.1
          else 0
        else 0 :=
      simplePairingBadCarrier_rat_le_configurationPairingProfile_sum Q hN haHalf
    _ ≤ ∑ t ∈ Finset.range ((Q.card * d) / 2 - j₀ + 1),
        configurationPairingProfile (n * d) (Q.card * d) (j₀ + t) := by
      exact configurationBadProfileSum_le_shifted_tail hstart hthreshold
    _ ≤ configurationPairingProfile (n * d) (Q.card * d) j₀ / (1 - ρ) :=
      configurationPairingProfile_shifted_tail_le_geometric haHalf hstart hfirst hρ0 hρ1

/-- If `2 ∣ n d`, `4 ≤ d`, `16 ≤ k` and `d q ≤ n`, the profile ratio at the first bad index
`k q / 8 + 1` is at most `1/2`. -/
theorem configurationPairingRatio_firstBad_le_half_of_small_set
    {n d k q : ℕ}
    (hN : 2 ∣ n * d)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * q ≤ n) :
    configurationPairingRatio (n * d / 2) (q * d) (k * q / 8 + 1) ≤ (1 : ℚ) / 2 := by
  have hsmall' : q * d ≤ n := by
    simpa [Nat.mul_comm] using hsmall
  have hdeg2 : 2 * n ≤ n * d := by
    have h := Nat.mul_le_mul_left n (show 2 ≤ d by omega)
    simpa [Nat.mul_comm] using h
  have h2qd : 2 * (q * d) ≤ n * d := by omega
  have hqdhalf : q * d ≤ n * d / 2 := by
    obtain ⟨r, hr⟩ := hN
    rw [hr] at h2qd ⊢
    omega
  have hdeg4 : 4 * n ≤ n * d := by
    have h := Nat.mul_le_mul_left n hd
    simpa [Nat.mul_comm] using h
  have h4qd : 4 * (q * d) ≤ n * d := by
    have hsmall4 : 4 * (q * d) ≤ 4 * n :=
      Nat.mul_le_mul_left 4 hsmall'
    omega
  have h16 : 16 * (q * d) ≤ k * n := by
    have hleft : 16 * (q * d) ≤ 16 * n :=
      Nat.mul_le_mul_left 16 hsmall'
    have hright : 16 * n ≤ k * n := by
      exact Nat.mul_le_mul_right n hk
    exact hleft.trans hright
  have hhalfQ :
      ((n * d / 2 : ℕ) : ℚ) = (n : ℚ) * (d : ℚ) / 2 := by
    rw [Nat.cast_div hN (by norm_num)]
    norm_num
  by_cases hj : 2 * (k * q / 8 + 1) ≤ q * d
  · unfold configurationPairingRatio
    have hden :
        0 < (4 : ℚ) * ((k * q / 8 + 1 + 1 : ℕ) : ℚ) *
          ((n * d / 2 - q * d + (k * q / 8 + 1) + 1 : ℕ) : ℚ) := by
      positivity
    apply (div_le_iff₀ hden).2
    have hnum1 :
        ((q * d - 2 * (k * q / 8 + 1) : ℕ) : ℚ) ≤ (q * d : ℚ) := by
      exact_mod_cast Nat.sub_le _ _
    have hnum2nat :
        q * d - 2 * (k * q / 8 + 1) - 1 ≤ q * d := by omega
    have hnum2 :
        ((q * d - 2 * (k * q / 8 + 1) - 1 : ℕ) : ℚ) ≤ (q * d : ℚ) := by
      exact_mod_cast hnum2nat
    have hnum1nonneg :
        0 ≤ ((q * d - 2 * (k * q / 8 + 1) : ℕ) : ℚ) := by positivity
    have hnum2nonneg :
        0 ≤ ((q * d - 2 * (k * q / 8 + 1) - 1 : ℕ) : ℚ) := by positivity
    have hprod :
        ((q * d - 2 * (k * q / 8 + 1) : ℕ) : ℚ) *
            ((q * d - 2 * (k * q / 8 + 1) - 1 : ℕ) : ℚ) ≤
          (q * d : ℚ) * (q * d : ℚ) := by
      exact mul_le_mul hnum1 hnum2 hnum2nonneg (by positivity)
    have hres_cast :
        ((n * d / 2 - q * d + (k * q / 8 + 1) + 1 : ℕ) : ℚ) =
          (n : ℚ) * (d : ℚ) / 2 - (q * d : ℚ) +
            (k * q / 8 + 1 : ℕ) + 1 := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hqdhalf, hhalfQ]
      norm_num
    have h4qdQ : (4 : ℚ) * (q * d : ℚ) ≤ (n : ℚ) * (d : ℚ) := by
      exact_mod_cast h4qd
    have hresQ :
        (n : ℚ) * (d : ℚ) / 4 ≤
          ((n * d / 2 - q * d + (k * q / 8 + 1) + 1 : ℕ) : ℚ) := by
      rw [hres_cast]
      have hj0nonneg : 0 ≤ ((k * q / 8 + 1 : ℕ) : ℚ) := by positivity
      nlinarith
    have hjlower_nat :
        k * q ≤ 8 * (k * q / 8 + 1 + 1) := by omega
    have hjlower :
        (k * q : ℚ) ≤ 8 * ((k * q / 8 + 1 + 1 : ℕ) : ℚ) := by
      exact_mod_cast hjlower_nat
    have hjlowerQ :
        (k * q : ℚ) / 8 ≤ ((k * q / 8 + 1 + 1 : ℕ) : ℚ) := by
      nlinarith
    have hJnonneg :
        0 ≤ ((k * q / 8 + 1 + 1 : ℕ) : ℚ) := by positivity
    have hresnonneg :
        0 ≤ ((n * d / 2 - q * d + (k * q / 8 + 1) + 1 : ℕ) : ℚ) := by
      positivity
    have hmulJR :
        (k * q : ℚ) / 8 * ((n : ℚ) * (d : ℚ) / 4) ≤
          ((k * q / 8 + 1 + 1 : ℕ) : ℚ) *
            ((n * d / 2 - q * d + (k * q / 8 + 1) + 1 : ℕ) : ℚ) := by
      exact mul_le_mul hjlowerQ hresQ (by positivity) hJnonneg
    have hdenLower :
        (k * q : ℚ) * ((n : ℚ) * (d : ℚ)) / 8 ≤
          (4 : ℚ) * ((k * q / 8 + 1 + 1 : ℕ) : ℚ) *
            ((n * d / 2 - q * d + (k * q / 8 + 1) + 1 : ℕ) : ℚ) := by
      nlinarith [hmulJR]
    have hqdnonneg : 0 ≤ (q * d : ℚ) := by positivity
    have h16Q : (16 : ℚ) * (q * d : ℚ) ≤ (k : ℚ) * (n : ℚ) := by
      exact_mod_cast h16
    have hquad :
        2 * ((q * d : ℚ) * (q * d : ℚ)) ≤
          (k * q : ℚ) * ((n : ℚ) * (d : ℚ)) / 8 := by
      have hmul := mul_le_mul_of_nonneg_left h16Q hqdnonneg
      nlinarith only [hmul]
    have hnum2le :
        2 * (((q * d - 2 * (k * q / 8 + 1) : ℕ) : ℚ) *
          ((q * d - 2 * (k * q / 8 + 1) - 1 : ℕ) : ℚ)) ≤
          (4 : ℚ) * ((k * q / 8 + 1 + 1 : ℕ) : ℚ) *
            ((n * d / 2 - q * d + (k * q / 8 + 1) + 1 : ℕ) : ℚ) := by
      nlinarith only [hprod, hquad, hdenLower]
    nlinarith only [hnum2le]
  · unfold configurationPairingRatio
    have hzero : q * d - 2 * (k * q / 8 + 1) = 0 := by omega
    have hzeroQ :
        ((q * d - 2 * (k * q / 8 + 1) : ℕ) : ℚ) = 0 := by
      exact_mod_cast hzero
    rw [hzeroQ]
    simp only [zero_mul, zero_div]
    norm_num

/-- If `2 ∣ n d`, `|Q| d ≤ n d / 2`, `4 ≤ d`, `16 ≤ k`, `d |Q| ≤ n` and the first bad index
`j₀ = k |Q| / 8 + 1` is at most `|Q| d / 2`, the number of simple pairings bad at `Q` is at most
`2 · configurationPairingProfile (n d) (|Q| d) j₀`. -/
theorem simplePairingBadCarrier_rat_le_two_mul_firstBadProfile_of_small_set
    {n d k : ℕ} (Q : Finset (Fin n))
    (hN : 2 ∣ n * d)
    (haHalf : Q.card * d ≤ (n * d) / 2)
    (hd : 4 ≤ d)
    (hk : 16 ≤ k)
    (hsmall : d * Q.card ≤ n)
    (hstart : k * Q.card / 8 + 1 ≤ (Q.card * d) / 2) :
    (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
      2 * configurationPairingProfile (n * d) (Q.card * d) (k * Q.card / 8 + 1) := by
  have hthreshold : ∀ j, ¬ (8 * j ≤ k * Q.card) → k * Q.card / 8 + 1 ≤ j := by
    intro j hj
    omega
  have hfirst :
      configurationPairingRatio ((n * d) / 2) (Q.card * d) (k * Q.card / 8 + 1) ≤
        (1 : ℚ) / 2 := by
    exact configurationPairingRatio_firstBad_le_half_of_small_set hN hd hk hsmall
  have hbound :=
    simplePairingBadCarrier_rat_le_firstBadProfile_div
      (k := k) (j₀ := k * Q.card / 8 + 1) (ρ := (1 : ℚ) / 2)
      Q hN haHalf hstart hthreshold hfirst (by norm_num) (by norm_num)
  calc
    (Fintype.card (simplePairingBadCarrier n d k Q) : ℚ) ≤
        configurationPairingProfile (n * d) (Q.card * d) (k * Q.card / 8 + 1) /
          (1 - (1 : ℚ) / 2) := hbound
    _ = 2 * configurationPairingProfile (n * d) (Q.card * d) (k * Q.card / 8 + 1) := by
      ring

end
end
end Games.FeigeKilian
