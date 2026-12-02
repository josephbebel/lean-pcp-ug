import Games.FeigeKilian.Explicit.CompleteGraph
import Games.FeigeKilian.Digit.Softness
import Games.FeigeKilian.Digit.XYSoftness

/-!
# Feige--Kilian: a polynomial value bound for the complete-graph family

The complete graph on `q ^ (2 * h) + 1` vertices has degree `q ^ (2 * h)`.  This file combines the
finite Section 5.3 decay estimate with the size comparison needed to state a polynomial value
bound `N ^ (-c)` for the digitized orientation games on this dense-degree family, and pairs it with
the softness properties of the same games.  This is an explicit instance; it is not the random
small-degree family used in the paper.
-/

namespace Games.FeigeKilian

noncomputable section

section

open Classical

/-- On the complete graph with `N = q ^ (2 * h) + 1` vertices, `q = 5k` and `h ≥ 16`, there are
digit codes for which the digitized orientation game has value at most `N ^ (-c)` for some
`c > 0`. -/
theorem feigeKilian_completeGraph_digit_orientation_value_le_nat_rpow
    (q k h : ℕ) (hh : 16 ≤ h) (hk : 0 < k) (hq : q = 5 * k) :
    letI : Nat.AtLeastTwo (q ^ (2 * h) + 1) := ⟨by
      have hqpos : 0 < q := by omega
      have hp : 0 < q ^ (2 * h) := Nat.pow_pos hqpos
      omega⟩
    ∃ codeLeft codeRight :
        (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1))).Dart →
          Fin (2 * h) → Fin q,
      ∃ c : ℝ, 0 < c ∧
        (digitOrientationGame (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1)))
          q (2 * h) h k codeLeft codeRight).value ≤
          (Fintype.card (Fin (q ^ (2 * h) + 1)) : ℝ) ^ (-c) := by
  let N : ℕ := q ^ (2 * h) + 1
  have hqpos : 0 < q := by omega
  have hqgt : 1 < q := by omega
  have hq5 : 5 ≤ q := by omega
  have hqpow_ge : q ≤ q ^ (2 * h) := by
    have hexp : 1 ≤ 2 * h := by omega
    simpa using (Nat.pow_le_pow_right hqpos hexp)
  have hqpow_two : 2 ≤ q ^ (2 * h) := le_trans (by omega) hqpow_ge
  have hNtwo : 2 ≤ N := by
    dsimp [N]
    omega
  let : Nat.AtLeastTwo N := ⟨hNtwo⟩
  have hreg : (⊤ : SimpleGraph (Fin N)).IsRegularOfDegree (q ^ (2 * h)) := by
    have htop := SimpleGraph.IsRegularOfDegree.top (V := Fin N)
    simpa [N] using htop
  obtain ⟨codeLeft, codeRight, hfinite⟩ :=
    feigeKilian_digit_orientation_value_le_five_k_of_regular
      (⊤ : SimpleGraph (Fin N)) q h k (by omega) hk hq hreg
  let c : ℝ := Real.log (5 / 4) / (8 * Real.log q)
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqgt
  have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hpowSquare : q ^ (2 * h) + 1 ≤ (q ^ (2 * h)) ^ 2 := by
    nlinarith
  have hNleNat : N ≤ q ^ (4 * h) := by
    calc
      N = q ^ (2 * h) + 1 := by rfl
      _ ≤ (q ^ (2 * h)) ^ 2 := hpowSquare
      _ = q ^ (4 * h) := by
        rw [← pow_mul]
        congr 1
        omega
  have hNreal : (N : ℝ) ≤ (q : ℝ) ^ (4 * h) := by
    exact_mod_cast hNleNat
  have hQidentity :
      ((q : ℝ) ^ (4 * h)) ^ (-c) =
        ((4 : ℝ) / 5) ^ ((h : ℝ) / 2) := by
    dsimp [c]
    have hqposR : 0 < (q : ℝ) := by positivity
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ (4 * h))]
    rw [Real.log_pow]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    have hlog : Real.log (4 / 5) = -Real.log (5 / 4) := by
      rw [show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]
    rw [hlog]
    congr 1
    field_simp
    norm_num [Nat.cast_mul]
    ring
  have hNpow :
      (N : ℝ) ^ c ≤ ((q : ℝ) ^ (4 * h)) ^ c :=
    Real.rpow_le_rpow (by positivity) hNreal hc.le
  have hQpowpos : 0 < ((q : ℝ) ^ (4 * h)) ^ c :=
    Real.rpow_pos_of_pos (by positivity) c
  have hNpowpos : 0 < (N : ℝ) ^ c :=
    Real.rpow_pos_of_pos (by positivity) c
  have hinv :
      (((q : ℝ) ^ (4 * h)) ^ c)⁻¹ ≤ ((N : ℝ) ^ c)⁻¹ :=
    (inv_le_inv₀ hQpowpos hNpowpos).2 hNpow
  have hQneg :
      ((q : ℝ) ^ (4 * h)) ^ (-c) =
        (((q : ℝ) ^ (4 * h)) ^ c)⁻¹ :=
    Real.rpow_neg (by positivity) c
  have hNneg :
      (N : ℝ) ^ (-c) = ((N : ℝ) ^ c)⁻¹ :=
    Real.rpow_neg (by positivity) c
  have hbound :
      (digitOrientationGame (⊤ : SimpleGraph (Fin N))
        q (2 * h) h k codeLeft codeRight).value ≤ (N : ℝ) ^ (-c) := by
    calc
      (digitOrientationGame (⊤ : SimpleGraph (Fin N))
          q (2 * h) h k codeLeft codeRight).value ≤
          2 * ((4 : ℝ) / 5) ^ h := hfinite
      _ ≤ ((4 : ℝ) / 5) ^ ((h : ℝ) / 2) :=
        feigeKilian_factor_absorption_of_half hh
      _ = ((q : ℝ) ^ (4 * h)) ^ (-c) := hQidentity.symm
      _ = (((q : ℝ) ^ (4 * h)) ^ c)⁻¹ := hQneg
      _ ≤ ((N : ℝ) ^ c)⁻¹ := hinv
      _ = (N : ℝ) ^ (-c) := hNneg.symm
  refine ⟨codeLeft, codeRight, c, hc, ?_⟩
  simpa [N, Fintype.card_fin] using hbound

/-- The bound of `feigeKilian_completeGraph_digit_orientation_value_le_nat_rpow` for the
straight-repetition game `digitOrientationStraightGame`. -/
theorem feigeKilian_completeGraph_digit_orientation_straight_value_le_nat_rpow
    (q k h : ℕ) (hh : 16 ≤ h) (hk : 0 < k) (hq : q = 5 * k) :
    letI : Nat.AtLeastTwo (q ^ (2 * h) + 1) := ⟨by
      have hqpos : 0 < q := by omega
      have hp : 0 < q ^ (2 * h) := Nat.pow_pos hqpos
      omega⟩
    ∃ codeLeft codeRight :
        (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1))).Dart →
          Fin (2 * h) → Fin q,
      ∃ c : ℝ, 0 < c ∧
        (digitOrientationStraightGame
          (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1)))
          q (2 * h) k codeLeft codeRight).value ≤
          (Fintype.card (Fin (q ^ (2 * h) + 1)) : ℝ) ^ (-c) := by
  let N : ℕ := q ^ (2 * h) + 1
  have hqpos : 0 < q := by omega
  have hqgt : 1 < q := by omega
  have hqpow_ge : q ≤ q ^ (2 * h) := by
    have hexp : 1 ≤ 2 * h := by omega
    simpa using (Nat.pow_le_pow_right hqpos hexp)
  have hqpow_two : 2 ≤ q ^ (2 * h) := le_trans (by omega) hqpow_ge
  have hNtwo : 2 ≤ N := by
    dsimp [N]
    omega
  let : Nat.AtLeastTwo N := ⟨hNtwo⟩
  have hreg : (⊤ : SimpleGraph (Fin N)).IsRegularOfDegree (q ^ (2 * h)) := by
    have htop := SimpleGraph.IsRegularOfDegree.top (V := Fin N)
    simpa [N] using htop
  let e : (⊤ : SimpleGraph (Fin N)).Dart :=
    ⟨(0, 1), by
      have h01 : (0 : Fin N) ≠ 1 := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simpa [SimpleGraph.top_adj] using h01⟩
  let : Nonempty (⊤ : SimpleGraph (Fin N)).Dart := ⟨e⟩
  obtain ⟨codeLeft, codeRight, hfinite⟩ :=
    feigeKilian_digit_orientation_straight_value_le_five_k_of_regular
      (⊤ : SimpleGraph (Fin N)) q h k (by omega) hk hq hreg
  let c : ℝ := Real.log (5 / 4) / (8 * Real.log q)
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqgt
  have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hpowSquare : q ^ (2 * h) + 1 ≤ (q ^ (2 * h)) ^ 2 := by
    nlinarith
  have hNleNat : N ≤ q ^ (4 * h) := by
    calc
      N = q ^ (2 * h) + 1 := by rfl
      _ ≤ (q ^ (2 * h)) ^ 2 := hpowSquare
      _ = q ^ (4 * h) := by
        rw [← pow_mul]
        congr 1
        omega
  have hNreal : (N : ℝ) ≤ (q : ℝ) ^ (4 * h) := by
    exact_mod_cast hNleNat
  have hQidentity :
      ((q : ℝ) ^ (4 * h)) ^ (-c) =
        ((4 : ℝ) / 5) ^ ((h : ℝ) / 2) := by
    dsimp [c]
    have hqposR : 0 < (q : ℝ) := by positivity
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ (4 * h))]
    rw [Real.log_pow]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    have hlog : Real.log (4 / 5) = -Real.log (5 / 4) := by
      rw [show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]
    rw [hlog]
    congr 1
    field_simp
    norm_num [Nat.cast_mul]
    ring
  have hNpow :
      (N : ℝ) ^ c ≤ ((q : ℝ) ^ (4 * h)) ^ c :=
    Real.rpow_le_rpow (by positivity) hNreal hc.le
  have hQpowpos : 0 < ((q : ℝ) ^ (4 * h)) ^ c :=
    Real.rpow_pos_of_pos (by positivity) c
  have hNpowpos : 0 < (N : ℝ) ^ c :=
    Real.rpow_pos_of_pos (by positivity) c
  have hinv :
      (((q : ℝ) ^ (4 * h)) ^ c)⁻¹ ≤ ((N : ℝ) ^ c)⁻¹ :=
    (inv_le_inv₀ hQpowpos hNpowpos).2 hNpow
  have hQneg :
      ((q : ℝ) ^ (4 * h)) ^ (-c) =
        (((q : ℝ) ^ (4 * h)) ^ c)⁻¹ :=
    Real.rpow_neg (by positivity) c
  have hNneg :
      (N : ℝ) ^ (-c) = ((N : ℝ) ^ c)⁻¹ :=
    Real.rpow_neg (by positivity) c
  have hbound :
      (digitOrientationStraightGame (⊤ : SimpleGraph (Fin N))
        q (2 * h) k codeLeft codeRight).value ≤ (N : ℝ) ^ (-c) := by
    calc
      (digitOrientationStraightGame (⊤ : SimpleGraph (Fin N))
          q (2 * h) k codeLeft codeRight).value ≤
          2 * ((4 : ℝ) / 5) ^ h := hfinite
      _ ≤ ((4 : ℝ) / 5) ^ ((h : ℝ) / 2) :=
        feigeKilian_factor_absorption_of_half hh
      _ = ((q : ℝ) ^ (4 * h)) ^ (-c) := hQidentity.symm
      _ = (((q : ℝ) ^ (4 * h)) ^ c)⁻¹ := hQneg
      _ ≤ ((N : ℝ) ^ c)⁻¹ := hinv
      _ = (N : ℝ) ^ (-c) := hNneg.symm
  refine ⟨codeLeft, codeRight, c, hc, ?_⟩
  simpa [N, Fintype.card_fin] using hbound

/-- On the complete graph with `N = q ^ (2 * h) + 1` vertices, one choice of digit codes gives
both Section 5.3 conclusions for the digitized orientation game: value at most `N ^ (-c)` for some
`c > 0`, and `Y`-softness with parameter `t` (when `7t < 2m` and `4 (m - 1) ≤ k`). -/
theorem feigeKilian_completeGraph_digit_orientation_endpoint
    (q k h m t : ℕ) (hh : 16 ≤ h) (hk : 0 < k) (hq : q = 5 * k)
    (hsize : 7 * t < 2 * m) (hexpand : 4 * (m - 1) ≤ k) :
    letI : Nat.AtLeastTwo (q ^ (2 * h) + 1) := ⟨by
      have hqpos : 0 < q := by omega
      have hp : 0 < q ^ (2 * h) := Nat.pow_pos hqpos
      omega⟩
    ∃ codeLeft codeRight :
        (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1))).Dart →
          Fin (2 * h) → Fin q,
      ∃ c : ℝ, 0 < c ∧
        (digitOrientationGame (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1)))
          q (2 * h) h k codeLeft codeRight).value ≤
          (Fintype.card (Fin (q ^ (2 * h) + 1)) : ℝ) ^ (-c) ∧
        YSoftExtension
          (orientationGameSupport (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1))))
          (digitOrientationPairAccept
            (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1)))
            q (2 * h) h k codeLeft codeRight) t := by
  let N : ℕ := q ^ (2 * h) + 1
  have hqpos : 0 < q := by omega
  have hNtwo : 2 ≤ N := by
    dsimp [N]
    have hp : 0 < q ^ (2 * h) := Nat.pow_pos hqpos
    omega
  let : Nat.AtLeastTwo N := ⟨hNtwo⟩
  obtain ⟨codeLeft, codeRight, c, hc, hvalue⟩ :=
    feigeKilian_completeGraph_digit_orientation_value_le_nat_rpow q k h hh hk hq
  let e : (⊤ : SimpleGraph (Fin N)).Dart :=
    ⟨(0, 1), by
      have h01 : (0 : Fin N) ≠ 1 := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simpa [SimpleGraph.top_adj] using h01⟩
  let : Nonempty (⊤ : SimpleGraph (Fin N)).Dart := ⟨e⟩
  have horient :=
    completeGraph_orientation_game_y_soft_of_small_set
      (n := N) (k := k) (m := m) (t := t) hk hsize hexpand
  have hdigit :=
    feigeKilian_digit_orientation_y_soft_of_orientation
      (⊤ : SimpleGraph (Fin N)) q (2 * h) h k t (by omega)
      codeLeft codeRight horient
  refine ⟨codeLeft, codeRight, c, hc, ?_, ?_⟩
  · simpa [N, Fintype.card_fin] using hvalue
  · simpa [N] using hdigit

/-- The straight-repetition game on the complete graph: for one choice of digit codes, value at most
`N ^ (-c)` for some `c > 0`, together with softness in both directions (`XYSoftExtension`) with
parameter `t`. -/
theorem feigeKilian_completeGraph_digit_orientation_straight_endpoint
    (q k h m t : ℕ) (hh : 16 ≤ h) (hk : 0 < k) (hq : q = 5 * k)
    (hsize : 7 * t < 2 * m) (hexpand : 4 * (m - 1) ≤ k) :
    letI : Nat.AtLeastTwo (q ^ (2 * h) + 1) := ⟨by
      have hqpos : 0 < q := by omega
      have hp : 0 < q ^ (2 * h) := Nat.pow_pos hqpos
      omega⟩
    ∃ codeLeft codeRight :
        (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1))).Dart →
          Fin (2 * h) → Fin q,
      ∃ c : ℝ, 0 < c ∧
        (digitOrientationStraightGame
          (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1)))
          q (2 * h) k codeLeft codeRight).value ≤
          (Fintype.card (Fin (q ^ (2 * h) + 1)) : ℝ) ^ (-c) ∧
        XYSoftExtension
          (orientationGameSupport (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1))))
          (digitOrientationStraightPairAccept
            (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1)))
            q (2 * h) k codeLeft codeRight) t := by
  let N : ℕ := q ^ (2 * h) + 1
  have hqpos : 0 < q := by omega
  have hNtwo : 2 ≤ N := by
    dsimp [N]
    have hp : 0 < q ^ (2 * h) := Nat.pow_pos hqpos
    omega
  let : Nat.AtLeastTwo N := ⟨hNtwo⟩
  obtain ⟨codeLeft, codeRight, c, hc, hvalue⟩ :=
    feigeKilian_completeGraph_digit_orientation_straight_value_le_nat_rpow q k h hh hk hq
  have hreg : (⊤ : SimpleGraph (Fin N)).IsRegularOfDegree (q ^ (2 * h)) := by
    have htop := SimpleGraph.IsRegularOfDegree.top (V := Fin N)
    simpa [N] using htop
  let e : (⊤ : SimpleGraph (Fin N)).Dart :=
    ⟨(0, 1), by
      have h01 : (0 : Fin N) ≠ 1 := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simpa [SimpleGraph.top_adj] using h01⟩
  let : Nonempty (⊤ : SimpleGraph (Fin N)).Dart := ⟨e⟩
  have hexpandN : ∀ Q : Finset (Fin N), Q.card ≤ m →
      edgeExpansionAtLeast (⊤ : SimpleGraph (Fin N)) (q ^ (2 * h)) k Q := by
    intro Q hQ
    have hQ' := completeGraph_expansion_of_small_set
      (n := N) (k := k) (m := m) hexpand Q hQ
    simpa [N] using hQ'
  have hxy := feigeKilian_digit_orientation_xy_soft_of_expansion_range
    (⊤ : SimpleGraph (Fin N)) q (2 * h) k (q ^ (2 * h)) m t
    hreg hk hsize hexpandN codeLeft codeRight
  refine ⟨codeLeft, codeRight, c, hc, ?_, ?_⟩
  · simpa [N, Fintype.card_fin] using hvalue
  · simpa [N] using hxy

end

end

end Games.FeigeKilian
