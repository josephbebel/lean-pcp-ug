import Games.FeigeKilian.McKayWormald.ReverseY3.GuardedAggregate

/-!
# McKay–Wormald: the reverse `Y₃` estimate

This file combines the inclusion–exclusion bound of
`Games.FeigeKilian.McKayWormald.ReverseY3.GuardedAggregate` with the raw main term and the
normalized clean-overlap bound, giving the estimate for case `Y₃` of Lemma 4.4 of McKay–Wormald
at the paper's error scale.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Case `Y₃` of Lemma 4.4 of McKay–Wormald for `d`-regular pairings: if `S` is the class sum of
the guarded reverse-`Y₃` counts over the predecessor class, `C` its size, `M = n d` and
`M₂ = n d (d - 1)`, then `|S / C / M₂² - 2 M₂² / M³| ≤ 2000000000026 (d² + δ) / M₂`, where `δ`
is the number of double links of `i`. -/
theorem mckayWormaldDSwitchingReverseY3_classAggregate_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hdelta : 0 < i.2.1.1)
    (hscaleRaw : d ^ 2 ≤ n)
    (hscaleClean :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    let Cn : ℕ := Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))
    let Sn : ℕ :=
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
        Fintype.card
          {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3 q.1.1 z}
    let M2n : ℕ := n * d * (d - 1)
    let Mn : ℕ := n * d
    let C : ℝ := Cn
    let S : ℝ := Sn
    let M2 : ℝ := M2n
    let M : ℝ := Mn
    abs (S / C / M2 ^ 2 - 2 * M2 ^ 2 / M ^ 3) ≤
      2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
  let Cn : ℕ := Fintype.card
    (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
  let Sn : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3 q.1.1 z}
  let Tn : ℕ :=
    (∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) +
    (∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z})
  let Rn : ℕ :=
    2 * (n * d * (d - 1) * d -
      d * (d - 1) * (2 * (i.2.1.1 - 1))) *
      (d * (d - 1))
  let B1n : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let In : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY1 q.1.1 z ∧
            (mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)}
  let On : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}
  let Kn : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}
  let C : ℝ := Cn
  let S : ℝ := Sn
  let T : ℝ := Tn
  let R : ℝ := Rn
  let B1 : ℝ := B1n
  let K : ℝ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      (Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z} : ℝ)
  let M2n : ℕ := n * d * (d - 1)
  let Mn : ℕ := n * d
  let M2 : ℝ := M2n
  let M : ℝ := Mn
  let D : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)) : ℝ) *
      (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)
  let E : ℝ := ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  have hCn : 0 < Cn := by simpa [Cn] using hpred
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hCn
  have hM2 : 0 < M2 := by
    dsimp [M2, M2n]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hM : 0 < M := by
    dsimp [M, Mn]
    exact_mod_cast (Nat.mul_pos hn (by omega))
  have hD : 0 < D := by
    exact mul_pos hC (sq_pos_of_pos hM2)
  have hrawMain :
      abs (T / C / M2 ^ 2 - 2 * M2 ^ 2 / M ^ 3) ≤
        8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
    dsimp [T, C, M2, M]
    exact mckayWormaldDSwitchingReverseY3Raw_classAggregate_paperScale
      i hn (by omega) hdelta hdeltaN hscaleRaw hloop htriple hpred
  have hrawEq : Tn = Cn * Rn := by
    simpa [Tn, Cn, Rn, Nat.mul_assoc] using
      (mckayWormaldDSwitchingReverseY3Raw_classAggregate_eq_explicit
        i hloop htriple)
  have hidentity : Sn + In + On = Tn := by
    calc
      Sn + In + On = Cn * Rn := by
        simpa [Sn, In, On, Cn, Rn, Nat.mul_assoc] using
          (mckayWormaldDSwitchingReverseY3_classAggregate_add_y1Raw_add_overlap_eq_explicit
            i hloop htriple)
      _ = Tn := hrawEq.symm
  have hupperNat : Sn ≤ Tn := by
    omega
  have hupper : S ≤ T := by
    dsimp [S, T]
    exact_mod_cast hupperNat
  have hlowerNat :
      Cn * Rn - (Cn * B1n + Cn * B1n) - Kn ≤ Sn := by
    simpa [Cn, Rn, B1n, Kn, Sn] using
      (mckayWormaldDSwitchingReverseY3_classAggregate_ge_rawMinus_y1Twice_clean
        i hloop htriple)
  have hlowerAdd :
      Cn * Rn ≤ Sn + (Cn * B1n + Cn * B1n) + Kn := by
    omega
  have hlowerReal0 :
      C * R ≤ S + (C * B1 + C * B1) + (Kn : ℝ) := by
    dsimp [C, R, B1, K, S]
    exact_mod_cast hlowerAdd
  have hKcast : (Kn : ℝ) = K := by
    dsimp [Kn, K]
    rw [Nat.cast_sum]
  have hlowerReal :
      C * R ≤ S + (C * B1 + C * B1) + K := by
    rw [← hKcast]
    exact hlowerReal0
  have hTR : T = C * R := by
    dsimp [T, C, R]
    exact_mod_cast hrawEq
  rw [← hTR] at hlowerReal
  have hupperD : S / D - 2 * M2 ^ 2 / M ^ 3 ≤ 8 * E := by
    have hquot : S / D ≤ T / D :=
      div_le_div_of_nonneg_right hupper (le_of_lt hD)
    have hrawUpper : T / D - 2 * M2 ^ 2 / M ^ 3 ≤ 8 * E := by
      have h := (abs_le.mp (by simpa only [div_div] using hrawMain)).2
      dsimp [D, E]
      have hscale :
          8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 =
            8 * (((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2) := by
        ring
      rw [← hscale]
      exact h
    linarith
  have hquotLower :
      T / D ≤ (S + (C * B1 + C * B1) + K) / D :=
    div_le_div_of_nonneg_right hlowerReal (le_of_lt hD)
  have hsplit :
      (S + (C * B1 + C * B1) + K) / D =
        S / D + B1 / M2 ^ 2 + B1 / M2 ^ 2 + K / D := by
    dsimp [D, C, M2, M2n]
    field_simp [ne_of_gt hC, ne_of_gt hM2]
    ring
  rw [hsplit] at hquotLower
  have hrawLower :
      -(8 * E) ≤ T / D - 2 * M2 ^ 2 / M ^ 3 := by
    have h := (abs_le.mp (by simpa only [div_div] using hrawMain)).1
    dsimp [D, E]
    have hscale :
        -(8 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2) =
          -(8 * (((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2)) := by
      ring
    rw [← hscale]
    exact h
  have hB1eq :
      B1 = M2 * ((d : ℝ) * ((d : ℝ) - 1) +
        8 * (d : ℝ) ^ 2 + 8 * ((i.2.1.1 : ℝ) - 1)) := by
    dsimp [B1, B1n, M2, M2n]
    have hdCast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hdeltaCast : ((i.2.1.1 - 1 : ℕ) : ℝ) =
        (i.2.1.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    push_cast
    simp only [hdCast, hdeltaCast]
    ring
  have hcoeff :
      (d : ℝ) * ((d : ℝ) - 1) + 8 * (d : ℝ) ^ 2 +
          8 * ((i.2.1.1 : ℝ) - 1) ≤
        9 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
    calc
      (d : ℝ) * ((d : ℝ) - 1) + 8 * (d : ℝ) ^ 2 +
          8 * ((i.2.1.1 : ℝ) - 1) =
          9 * (d : ℝ) ^ 2 + 8 * (i.2.1.1 : ℝ) - (d : ℝ) - 8 := by ring
      _ = 9 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) -
          ((i.2.1.1 : ℝ) + (d : ℝ) + 8) := by ring
      _ ≤ 9 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
        exact sub_le_self _ (by positivity)
  have hB1le : B1 ≤ 9 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) * M2 := by
    rw [hB1eq]
    calc
      M2 * ((d : ℝ) * ((d : ℝ) - 1) + 8 * (d : ℝ) ^ 2 +
          8 * ((i.2.1.1 : ℝ) - 1)) ≤
          M2 * (9 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hcoeff (le_of_lt hM2)
      _ = 9 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) * M2 := by ring
  have hB1norm : B1 / M2 ^ 2 ≤ 9 * E := by
    calc
      B1 / M2 ^ 2 ≤
          (9 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) * M2) / M2 ^ 2 :=
        div_le_div_of_nonneg_right hB1le (le_of_lt (sq_pos_of_pos hM2))
      _ = 9 * E := by
        dsimp [E]
        field_simp [ne_of_gt hM2]
  have hclean : K / D ≤
      10 ^ 12 * ((d : ℝ) ^ 2 + (d : ℝ)) / M2 := by
    have hclean0 :
        ((∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card
            {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) /
            ((Fintype.card (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) *
              (((n * d * (d - 1) : ℕ) : ℝ) ^ 2)) ≤
          10 ^ 12 * ((d : ℝ) ^ 2 + (d : ℝ)) /
            (((n * d * (d - 1) : ℕ) : ℝ)) := by
      exact
        mckayWormaldDSwitchingReverseY3CleanOverlap_doublePred_classAggregate_normalized_le
          i hn hn2 hd hparity hscaleClean hquad hdeltaN hBscale hloop htriple hpred
    dsimp [K, D, M2, M2n]
    exact hclean0
  have hdsquare : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hdreal : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have hdm1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    have hprod : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) :=
      mul_nonneg (by exact_mod_cast (show 0 ≤ d from by omega)) hdm1
    apply sub_nonneg.mp
    calc
      0 ≤ (d : ℝ) * ((d : ℝ) - 1) := hprod
      _ = (d : ℝ) ^ 2 - (d : ℝ) := by ring
  have hcleanToE :
      10 ^ 12 * ((d : ℝ) ^ 2 + (d : ℝ)) / M2 ≤
        2 * 10 ^ 12 * E := by
    calc
      10 ^ 12 * ((d : ℝ) ^ 2 + (d : ℝ)) / M2 ≤
          2 * 10 ^ 12 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hM2)
        have hsum : (d : ℝ) ^ 2 + (d : ℝ) ≤
            2 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
          linarith only [hdsquare, show (0 : ℝ) ≤ i.2.1.1 by positivity]
        calc
          10 ^ 12 * ((d : ℝ) ^ 2 + (d : ℝ)) ≤
              10 ^ 12 * (2 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * 10 ^ 12 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by ring
      _ = 2 * 10 ^ 12 * E := by
        dsimp [E]
        ring
  have hcorrection :
      B1 / M2 ^ 2 + B1 / M2 ^ 2 + K / D ≤
        18 * E + 2 * 10 ^ 12 * E := by
    linarith [hB1norm, hclean, hcleanToE]
  have hlowerD :
      2 * M2 ^ 2 / M ^ 3 - S / D ≤
        8 * E + (B1 / M2 ^ 2 + B1 / M2 ^ 2 + K / D) := by
    linarith [hquotLower, hrawLower]
  have hlowerFinal :
      2 * M2 ^ 2 / M ^ 3 - S / D ≤ 2000000000026 * E := by
    linarith [hlowerD, hcorrection]
  have hupperFinal :
      S / D - 2 * M2 ^ 2 / M ^ 3 ≤ 2000000000026 * E := by
    linarith [hupperD]
  have hfinal :
      abs (S / C / M2 ^ 2 - 2 * M2 ^ 2 / M ^ 3) ≤
        2000000000026 * E := by
    rw [div_div]
    exact (abs_le).2 ⟨by linarith, hupperFinal⟩
  dsimp [Cn, Sn, M2n, Mn, C, S, M2, M, E] at hfinal ⊢
  convert hfinal using 1; ring

end
end
end Games.FeigeKilian
