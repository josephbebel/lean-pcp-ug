import Games.FeigeKilian.McKayWormald.P1.ErrorScale

/-!
# McKay--Wormald: a two-sided window for the averaged forward d-switchings

The lower bound `2 δ (d - 2) - 384 δ² / n` on the normalized `P₁` profile gives an upper bound on
the averaged number of forward d-switchings in Lemma 4.4 of McKay--Wormald. This file converts it
into the explicit polynomial `mckayWormaldRegularForwardPaperScaleUpperEndpoint n d δ`, and
combines it with the lower bound `mckayWormaldRegularForwardPaperScaleEndpoint n d δ` into a
two-sided window, eventually in `n` and uniformly over classes with `0 < δ ≤ N₂` double links, no
loops and no triple links.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Polynomial comparison: an upper bound `E` of the form produced by the profile estimate
implies `E ≤ mckayWormaldRegularForwardPaperScaleUpperEndpoint`, written with `N`, `D`, `K` in
place of `n`, `d`, `δ`. -/
lemma mckayWormaldRegularForwardPaperScaleEndpoint_upper_error
    {N D K E : ℝ} (hN : N ≠ 0)
    (hE :
      E ≤
        4 * K * (N * D - 4 * K) ^ 2 -
          11 * (4 * K) * D * (N * D - 4 * K) -
          4 * D * (N * D) *
            (2 * K * D + (2 * K * (D - 2) - 384 * K ^ 2 / N))) :
    E ≤
      (4 * K * (N * D) ^ 2 -
          16 * K * (N * D) * (D - 1) * (D - 2) -
          32 * K ^ 2 * (N * D) -
          80 * K * (N * D) * D) +
        (4 * K * (N * D) * D +
          32 * K * (N * D) +
          176 * K ^ 2 * D +
          64 * K ^ 3 +
          1536 * K ^ 2 * D ^ 2) := by
  calc
    E ≤
        4 * K * (N * D - 4 * K) ^ 2 -
          11 * (4 * K) * D * (N * D - 4 * K) -
          4 * D * (N * D) *
            (2 * K * D + (2 * K * (D - 2) - 384 * K ^ 2 / N)) := hE
    _ =
        (4 * K * (N * D) ^ 2 -
            16 * K * (N * D) * (D - 1) * (D - 2) -
            32 * K ^ 2 * (N * D) -
            80 * K * (N * D) * D) +
          (4 * K * (N * D) * D +
            32 * K * (N * D) +
            176 * K ^ 2 * D +
            64 * K ^ 3 +
            1536 * K ^ 2 * D ^ 2) := by
              field_simp [hN]
              ring

/-- For a class with no loops and no triple links and `4 δ ≤ n d`, if the normalized profile is at
least `2 δ (d - 2) - 384 δ² / n`, then the averaged number of forward d-switchings is at most
`mckayWormaldRegularForwardPaperScaleUpperEndpoint n d δ`. The hypothesis `4 δ ≤ n d` turns the
natural-number subtraction `n d - 4 δ` into a real one. -/
lemma mckayWormaldDSwitching_cleanAveragedForwardEndpoint_le_regularPaperScale_additive_error
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hA : 0 < mckayWormaldDSwitching_cleanAveragedForwardEndpoint i)
    (hn : 0 < n)
    (hres : 4 * i.2.1.1 ≤ n * d)
    (hP1 :
      2 * (i.2.1.1 : ℝ) * ((d : ℝ) - 2) -
          384 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ) ≤
        ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) :
    ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
      mckayWormaldRegularForwardPaperScaleUpperEndpoint n d i.2.1.1 := by
  let K : ℕ := i.2.1.1
  let L : ℝ :=
    2 * (K : ℝ) * ((d : ℝ) - 2) -
      384 * (K : ℝ) ^ 2 / (n : ℝ)
  have hP1' : L ≤
      ((mckayWormaldConfigurationClass_p1ProfileSum i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    dsimp [L, K]
    exact hP1
  have hendpoint :=
    mckayWormaldDSwitching_cleanAveragedForwardEndpoint_le_of_normalizedP1Profile_ge
      (n := n) (d := d) i hloop htriple hcard hA L hP1'
  have hx :
      (((n * d - 4 * K : ℕ) : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) - 4 * (K : ℝ) := by
    rw [Nat.cast_sub (by simpa [K, Nat.mul_comm] using hres)]
    push_cast
    ring
  have hxy :
      (((n * d - 4 * K) ^ 2 : ℕ) : ℝ) =
        ((n : ℝ) * (d : ℝ) - 4 * (K : ℝ)) ^ 2 := by
    rw [Nat.cast_pow, hx]
  have hendpoint' :
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        4 * (K : ℝ) * ((n : ℝ) * (d : ℝ) - 4 * (K : ℝ)) ^ 2 -
          11 * (4 * (K : ℝ)) * (d : ℝ) *
            ((n : ℝ) * (d : ℝ) - 4 * (K : ℝ)) -
          4 * (d : ℝ) * ((n : ℝ) * (d : ℝ)) *
            (2 * (K : ℝ) * (d : ℝ) + L) := by
    simpa only [K, hxy, hx] using hendpoint
  dsimp [L] at hendpoint'
  have hbound :=
    mckayWormaldRegularForwardPaperScaleEndpoint_upper_error
      (N := (n : ℝ)) (D := (d : ℝ)) (K := (K : ℝ))
      (E := ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))
      (by exact_mod_cast (Nat.ne_of_gt hn)) hendpoint'
  dsimp [mckayWormaldRegularForwardPaperScaleUpperEndpoint,
    mckayWormaldRegularForwardPaperScaleEndpoint]
  convert hbound using 1
  all_goals simp only [K]
  all_goals ring

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
averaged number of forward d-switchings is at most
`mckayWormaldRegularForwardPaperScaleUpperEndpoint n d δ`. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_le_regularPaperScale_additive_error_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
          mckayWormaldRegularForwardPaperScaleUpperEndpoint n (d n) i.2.1.1 := by
  have hupper :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_le_of_normalizedP1Profile_ge_of_simpleRegularGraph
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hupper, hbudget, hd, Filter.eventually_gt_atTop (0 : ℕ)] with
      n hupper hbudget hdn hn
  intro i hi hpos hiell hit
  have hsmall : 4 * mckayWormaldN2 n (d n) < n := by
    omega
  have hdelta : 4 * i.2.1.1 ≤ 4 * mckayWormaldN2 n (d n) :=
    Nat.mul_le_mul_left 4 hi
  have hnd : n ≤ n * d n := by
    have hd1 : 1 ≤ d n := by omega
    simpa using Nat.mul_le_mul_left n hd1
  have hres : 4 * i.2.1.1 ≤ n * d n := by
    exact le_trans (Nat.le_of_lt (lt_of_le_of_lt hdelta hsmall)) hnd
  have hu := hupper i hi hpos hiell hit
  dsimp only at hu
  have hx :
      (((n * d n - 4 * i.2.1.1 : ℕ) : ℕ) : ℝ) =
        (n : ℝ) * (d n : ℝ) - 4 * (i.2.1.1 : ℝ) := by
    rw [Nat.cast_sub (by simpa [Nat.mul_comm] using hres)]
    push_cast
    ring
  have hxy :
      (((n * d n - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) =
        ((n : ℝ) * (d n : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 := by
    rw [Nat.cast_pow, hx]
  have hendpoint :
      ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
        4 * (i.2.1.1 : ℝ) *
            ((n : ℝ) * (d n : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 -
          11 * (4 * (i.2.1.1 : ℝ)) * (d n : ℝ) *
            ((n : ℝ) * (d n : ℝ) - 4 * (i.2.1.1 : ℝ)) -
          4 * (d n : ℝ) * ((n : ℝ) * (d n : ℝ)) *
            (2 * (i.2.1.1 : ℝ) * (d n : ℝ) +
              (2 * (i.2.1.1 : ℝ) * ((d n : ℝ) - 2) -
                384 * (i.2.1.1 : ℝ) ^ 2 / (n : ℝ))) := by
    simpa only [hxy, hx] using hu
  have hbound :=
    mckayWormaldRegularForwardPaperScaleEndpoint_upper_error
      (N := (n : ℝ)) (D := (d n : ℝ)) (K := (i.2.1.1 : ℝ))
      (E := ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))
      (by exact_mod_cast (Nat.ne_of_gt hn)) hendpoint
  dsimp [mckayWormaldRegularForwardPaperScaleUpperEndpoint,
    mckayWormaldRegularForwardPaperScaleEndpoint]
  convert hbound using 1
  all_goals ring

/-- If eventually `4 ≤ d n` and `2 ∣ n * d n`, and `d n = o(√n)`, then for all large `n`
and every class `i` with `0 < δ ≤ N₂(n, d n)` double links, no loops and no triple links, the
averaged number of forward d-switchings lies between
`mckayWormaldRegularForwardPaperScaleEndpoint n d δ` and
`mckayWormaldRegularForwardPaperScaleUpperEndpoint n d δ`. -/
theorem mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_between_regularPaperScale_and_additive_error_of_simpleRegularGraph
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        mckayWormaldRegularForwardPaperScaleEndpoint n (d n) i.2.1.1 ≤
          ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ∧
        ((mckayWormaldDSwitching_cleanAveragedForwardEndpoint i : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) ≤
          mckayWormaldRegularForwardPaperScaleUpperEndpoint n (d n) i.2.1.1 := by
  have hlower :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_ge_regularPaperScale_of_simpleRegularGraph
      d hd hpar hdegree
  have hupper :=
    mckayWormaldSelectors_eventually_cleanAveragedForwardEndpoint_le_regularPaperScale_additive_error_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hlower, hupper] with n hlower hupper
  intro i hi hpos hiell hit
  exact ⟨hlower i hi hpos hiell hit, hupper i hi hpos hiell hit⟩

end
end
end Games.FeigeKilian
