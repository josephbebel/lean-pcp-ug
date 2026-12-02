import Games.FeigeKilian.McKayWormald.Reverse.Y4Lower
import Games.FeigeKilian.McKayWormald.ReverseY3.GuardedScale
import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P1P5UniformClean
import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P4P8UniformClean

/-!
# McKay--Wormald: the reverse `Y₂ ∪ Y₃ ∪ Y₄` aggregate

In the reverse double-link switching of McKay--Wormald Lemma 4.4, the bad initial choices that
are not of type `Y₁` fall into the cases `Y₂`, `Y₃`, `Y₄` (`mckayWormaldDSwitchingReverseY2`,
`mckayWormaldDSwitchingReverseY3`, `mckayWormaldDSwitchingReverseY4`).  This file bounds the class
average of `|Y₂ ∪ Y₃ ∪ Y₄|` from below by inclusion-exclusion: it combines the separate lower
bounds on `Y₂`, `Y₃` and `Y₄` with upper bounds on the three pairwise intersections, all with
relative errors of order `(d² + δ) / M₂`, where `M₂ = nd(d-1)` and `δ` is the double-link count
(the error scale of the paper).  The bound is then transferred to degree functions
`d(n) = o(√n)`.

## Main results
* `mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale_sub_pairwise`:
  inclusion-exclusion, with the pairwise intersections still explicit.
* `mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale_with_y4`: the finite lower
  bound with every correction term estimated.
* `mckayWormaldSelectors_eventually_reverseY234_classAggregate_ge_paperScale_with_y4`: the same
  bound for all large `n`, when `d(n) = o(√n)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators

set_option maxHeartbeats 2400000 in
/-- Inclusion-exclusion lower bound for the class average of `|Y₂ ∪ Y₃ ∪ Y₄|` in Lemma 4.4: the
lower bounds for `Y₂`, `Y₃` and the signed lower polynomial `Y4Lower` for `Y₄`, minus the three
pairwise intersection aggregates `I23`, `I24`, `I34`, all normalized by `C M₂²`. -/
theorem mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale_sub_pairwise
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
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let R := mckayWormaldDSwitchingReverseInitialChoice n d
    let C : ℝ := Fintype.card P
    let M : ℝ := (n * d : ℕ)
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
    let I23 : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY3 q.1.1 z}) : ℕ)
    let I24 : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
    let I34 : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
    let U : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
    let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let E3 : ℝ :=
      2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
      (n * d * (d - 1))
    let B4 : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) *
          (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let A4 : ℕ :=
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
    let M4 : ℕ :=
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1)
    let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let Y4Lower : ℝ :=
      4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
        8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
        4 * (R4 : ℝ) ^ 2
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
        (2 * M2 ^ 2 / M ^ 3 - E3) + Y4Lower / M2 ^ 2 -
        I23 / (C * M2 ^ 2) - I24 / (C * M2 ^ 2) -
        I34 / (C * M2 ^ 2) ≤ U / (C * M2 ^ 2) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let C : ℝ := Fintype.card P
  let M : ℝ := (n * d : ℕ)
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
  let S2 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z}) : ℕ)
  let S3 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3 q.1.1 z}) : ℕ)
  let S4 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let I23 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3 q.1.1 z}) : ℕ)
  let I24 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let I34 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let U : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let E3 : ℝ :=
    2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
    (n * d * (d - 1))
  let B4 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let A4 : ℕ :=
    Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M4 : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let Y4Lower : ℝ :=
    4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
      8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
      4 * (R4 : ℝ) ^ 2
  change M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) + Y4Lower / M2 ^ 2 -
      I23 / (C * M2 ^ 2) - I24 / (C * M2 ^ 2) -
      I34 / (C * M2 ^ 2) ≤ U / (C * M2 ^ 2)
  have hC : 0 < C := by
    dsimp [C, P]
    exact_mod_cast hpred
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast (Nat.mul_pos hn (by omega))
  have hM2sq : 0 < M2 ^ 2 := sq_pos_of_pos hM2
  have hden : 0 < C * M2 ^ 2 := mul_pos hC hM2sq
  have h2abs :
      abs (S2 / C / M2 ^ 2 - M3 ^ 2 / (M * M2 ^ 2)) ≤ E2 := by
    simpa [S2, C, P, R, M, M2, M3, E2] using
      (mckayWormaldDSwitchingReverseY2_classAggregate_paperScale
        i hn (by omega) hdelta hdeltaN hscaleRaw hloop htriple hpred)
  have h2lower :
      M3 ^ 2 / (M * M2 ^ 2) - E2 ≤ S2 / (C * M2 ^ 2) := by
    have hneg := neg_le_of_abs_le h2abs
    have hrewrite : S2 / C / M2 ^ 2 = S2 / (C * M2 ^ 2) := by
      field_simp [ne_of_gt hC, ne_of_gt hM2]
    rw [hrewrite] at hneg
    linarith
  have h3abs :
      abs (S3 / C / M2 ^ 2 - 2 * M2 ^ 2 / M ^ 3) ≤ E3 := by
    simpa [S3, C, P, R, M, M2, E3] using
      (mckayWormaldDSwitchingReverseY3_classAggregate_paperScale
        i hn hn2 hd hparity hdelta hscaleRaw hscaleClean hquad
        hdeltaN hBscale hloop htriple hpred)
  have h3lower :
      2 * M2 ^ 2 / M ^ 3 - E3 ≤ S3 / (C * M2 ^ 2) := by
    have hneg := neg_le_of_abs_le h3abs
    have hrewrite : S3 / C / M2 ^ 2 = S3 / (C * M2 ^ 2) := by
      field_simp [ne_of_gt hC, ne_of_gt hM2]
    rw [hrewrite] at hneg
    linarith
  have h4raw : Y4Lower ≤ S4 / C := by
    have h4raw0 :=
      mckayWormaldDSwitching_reverseY4_classAggregate_ge_target_sub_y1_sub_intersection_normalized_signed
        i hloop htriple hpred
    change Y4Lower ≤ S4 / C at h4raw0
    exact h4raw0
  have h4lower : Y4Lower / M2 ^ 2 ≤ S4 / (C * M2 ^ 2) := by
    calc
      Y4Lower / M2 ^ 2 ≤ (S4 / C) / M2 ^ 2 :=
        div_le_div_of_nonneg_right h4raw hM2sq.le
      _ = S4 / (C * M2 ^ 2) := by
        field_simp [ne_of_gt hC, ne_of_gt hM2]
  have hunion : S2 + S3 + S4 - I23 - I24 - I34 ≤ U := by
    have hunion0 := mckayWormaldDSwitching_reverseY234_classAggregate_ge_pairwise i
    simpa only [S2, S3, S4, I23, I24, I34, U, P, R,
      Nat.cast_sum] using hunion0
  have hunionNorm :
      (S2 + S3 + S4 - I23 - I24 - I34) / (C * M2 ^ 2) ≤
        U / (C * M2 ^ 2) :=
    div_le_div_of_nonneg_right hunion hden.le
  have hunionNorm' :
      S2 / (C * M2 ^ 2) + S3 / (C * M2 ^ 2) +
          S4 / (C * M2 ^ 2) - I23 / (C * M2 ^ 2) -
          I24 / (C * M2 ^ 2) - I34 / (C * M2 ^ 2) ≤
        U / (C * M2 ^ 2) := by
    have heq :
        S2 / (C * M2 ^ 2) + S3 / (C * M2 ^ 2) +
            S4 / (C * M2 ^ 2) - I23 / (C * M2 ^ 2) -
            I24 / (C * M2 ^ 2) - I34 / (C * M2 ^ 2) =
          (S2 + S3 + S4 - I23 - I24 - I34) / (C * M2 ^ 2) := by
      field_simp [ne_of_gt hC, ne_of_gt hM2]
    rw [heq]
    exact hunionNorm
  linarith

set_option maxHeartbeats 2400000 in
/-- The `Y₂ ∩ Y₄` correction: its class average, normalized by `C M₂²`, is at most
`16 (d² + δ) / M₂`.  The proof splits the `Y₄` disjunction into its four cases. -/
theorem mckayWormaldDSwitching_reverseY2Y4_classAggregate_intersection_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 4 ≤ d)
    (hdelta : 0 < i.2.1.1)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ)) (hzero : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let R := mckayWormaldDSwitchingReverseInitialChoice n d
    let C : ℝ := Fintype.card P
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let I24 : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
    I24 / (C * M2 ^ 2) ≤
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let C : ℝ := Fintype.card P
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let S24 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4 q.1.1 z}
  let S24P1P2 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}
  let S24P2P4 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}
  let S24P5P6 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}
  let S24P6P8 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}
  change (S24 : ℝ) / (C * M2 ^ 2) ≤
    16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  have hC : 0 < C := by
    dsimp [C, P]
    exact_mod_cast hpred
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hM2sq : 0 < M2 ^ 2 := sq_pos_of_pos hM2
  have hden : 0 < C * M2 ^ 2 := mul_pos hC hM2sq
  have hterm : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} := by
    intro q
    let α := mckayWormaldDSwitchingReverseInitialChoice n d
    let f :
        {z : α //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4 q.1.1 z} →
          {z : α //
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z)} :=
      fun z =>
        ⟨z.1, by
          have hz := z.2.2
          change
            ¬ mckayWormaldDSwitchingReverseY1 q.1.1 z.1 ∧
              mckayWormaldDSwitchingReverseY4Raw q.1.1 z.1 at hz
          rcases hz with ⟨hY1, hraw⟩
          change
            pairingCellMultiplicity q.1.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p1.1
                (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p2.1 ≠ 1 ∨
              pairingCellMultiplicity q.1.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p2.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p4.1 ≠ 1 ∨
              pairingCellMultiplicity q.1.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p5.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p6.1 ≠ 1 ∨
              pairingCellMultiplicity q.1.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p6.1
                  (mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1).p8.1 ≠ 1 at hraw
          rcases hraw with h | h | h | h
          · exact Or.inl ⟨z.2.1, ⟨hY1, h⟩⟩
          · exact Or.inr (Or.inl ⟨z.2.1, ⟨hY1, h⟩⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨z.2.1, ⟨hY1, h⟩⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨z.2.1, ⟨hY1, h⟩⟩))⟩
    have hcard :
        Fintype.card {z : α //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
          Fintype.card {z : α //
              (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z) ∨
              (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z) ∨
              (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z) ∨
              (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z)} :=
      Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
    have h56 :
        Fintype.card {z : α //
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z)} ≤
          Fintype.card {z : α //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card {z : α //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} :=
      Fintype.card_subtype_or _ _
    have h246 :
        Fintype.card {z : α //
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z)} ≤
          Fintype.card {z : α //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
            Fintype.card {z : α //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card {z : α //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} := by
      calc
        _ ≤ Fintype.card {z : α //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
            Fintype.card {z : α //
                (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                  mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z) ∨
                (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                  mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z)} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := by
          simpa only [Nat.add_assoc] using Nat.add_le_add_left h56 _
    calc
      _ ≤ Fintype.card {z : α //
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z)} := hcard
      _ ≤ Fintype.card {z : α //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
          Fintype.card {z : α //
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z)} :=
        Fintype.card_subtype_or _ _
      _ ≤ _ := by
        have h := Nat.add_le_add_left h246
          (Fintype.card {z : α //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z})
        simpa only [Nat.add_assoc] using h
  have h12 :=
    mckayWormaldDSwitching_reverseY2_Y4P1P2_intersection_classAggregate_le
      i hzero
  have h24 :=
    mckayWormaldDSwitching_reverseY2_Y4P2P4_intersection_classAggregate_le
      i hzero
  have h56 :=
    mckayWormaldDSwitching_reverseY2_Y4P5P6_intersection_classAggregate_le
      i hzero
  have h68 :=
    mckayWormaldDSwitching_reverseY2_Y4P6P8_intersection_classAggregate_le
      i hzero
  have h12' : S24P1P2 ≤ Fintype.card P *
      (4 * (i.2.1.1 - 1) * d ^ 4) := by
    simpa only [S24P1P2, P, R] using h12
  have h24' : S24P2P4 ≤ Fintype.card P *
      (4 * (i.2.1.1 - 1) * d ^ 4) := by
    simpa only [S24P2P4, P, R] using h24
  have h56' : S24P5P6 ≤ Fintype.card P *
      (4 * (i.2.1.1 - 1) * d ^ 4) := by
    simpa only [S24P5P6, P, R] using h56
  have h68' : S24P6P8 ≤ Fintype.card P *
      (4 * (i.2.1.1 - 1) * d ^ 4) := by
    simpa only [S24P6P8, P, R] using h68
  have hsum : S24 ≤ S24P1P2 + S24P2P4 + S24P5P6 + S24P6P8 := by
    calc
      S24 ≤ ∑ q : P,
          (Fintype.card {z : R //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
            Fintype.card {z : R //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
            Fintype.card {z : R //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
            Fintype.card {z : R //
              mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
                mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) := by
        dsimp [S24]
        exact Finset.sum_le_sum (fun q hq => hterm q)
      _ = S24P1P2 + S24P2P4 + S24P5P6 + S24P6P8 := by
        simp only [S24P1P2, S24P2P4, S24P5P6, S24P6P8,
          Finset.sum_add_distrib]
  have hboundNat : S24 ≤ Fintype.card P *
      (16 * (i.2.1.1 - 1) * d ^ 4) := by
    calc
      S24 ≤ S24P1P2 + S24P2P4 + S24P5P6 + S24P6P8 := hsum
      _ ≤ Fintype.card P * (4 * (i.2.1.1 - 1) * d ^ 4) +
          Fintype.card P * (4 * (i.2.1.1 - 1) * d ^ 4) +
          Fintype.card P * (4 * (i.2.1.1 - 1) * d ^ 4) +
          Fintype.card P * (4 * (i.2.1.1 - 1) * d ^ 4) := by
        omega
      _ = Fintype.card P * (16 * (i.2.1.1 - 1) * d ^ 4) := by ring
  have hboundR0 : (S24 : ℝ) ≤
      ((Fintype.card P * (16 * (i.2.1.1 - 1) * d ^ 4) : ℕ) : ℝ) := by
    exact_mod_cast hboundNat
  have hboundR : (S24 : ℝ) ≤ C *
      (16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4) := by
    calc
      (S24 : ℝ) ≤
          ((Fintype.card P * (16 * (i.2.1.1 - 1) * d ^ 4) : ℕ) : ℝ) :=
        hboundR0
      _ = C * (16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4) := by
        norm_num [C, Nat.cast_mul, Nat.cast_pow]
  have hnorm : (S24 : ℝ) / (C * M2 ^ 2) ≤
      16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 / M2 ^ 2 := by
    calc
      (S24 : ℝ) / (C * M2 ^ 2) ≤
          (C * (16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4)) /
            (C * M2 ^ 2) :=
        div_le_div_of_nonneg_right hboundR hden.le
      _ = 16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 / M2 ^ 2 := by
        field_simp [ne_of_gt hC, ne_of_gt hM2]
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd
  have hdeltaSub : ((i.2.1.1 - 1 : ℕ) : ℝ) =
      (i.2.1.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i.2.1.1)]
    norm_num
  have hM2eq : M2 = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    dsimp [M2]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    rfl
  have hM2lower : (d : ℝ) ^ 4 ≤ M2 := by
    rw [hM2eq]
    have hlin : (d : ℝ) ≤ 1024 * ((d : ℝ) - 1) := by
      linarith [hdR]
    have hmul := mul_le_mul_of_nonneg_left hlin
      (by positivity : 0 ≤ (d : ℝ) ^ 3)
    have hbase : (d : ℝ) ^ 4 ≤
        1024 * (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := by
      calc
        (d : ℝ) ^ 4 = (d : ℝ) ^ 3 * (d : ℝ) := by ring
        _ ≤ (d : ℝ) ^ 3 * (1024 * ((d : ℝ) - 1)) := hmul
        _ = 1024 * (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := by ring
    have hdnonneg : 0 ≤ (d : ℝ) := by linarith [hdR]
    have hd1nonneg : 0 ≤ (d : ℝ) - 1 := by linarith [hdR]
    have hfactor : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) :=
      mul_nonneg hdnonneg hd1nonneg
    have hmul' := mul_le_mul_of_nonneg_right hquad hfactor
    exact hbase.trans (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul')
  have hdeltaSub_le : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤
      (i.2.1.1 : ℝ) := by
    rw [hdeltaSub]
    linarith
  have hscale :
      ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤
        ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) * M2 := by
    calc
      ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤
          (i.2.1.1 : ℝ) * (d : ℝ) ^ 4 := by
        exact mul_le_mul_of_nonneg_right hdeltaSub_le (by positivity)
      _ ≤ (i.2.1.1 : ℝ) * M2 := by
        exact mul_le_mul_of_nonneg_left hM2lower (by positivity)
      _ ≤ ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) * M2 := by
        apply mul_le_mul_of_nonneg_right
        · linarith [sq_nonneg (d : ℝ)]
        · exact hM2.le
  have hfinal :
      16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 / M2 ^ 2 ≤
        16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
    have hscale' :
        16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤
          16 * (((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) * M2) := by
      have h16 : (0 : ℝ) ≤ 16 := by norm_num
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hscale h16
    calc
      16 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 / M2 ^ 2 ≤
          (16 * (((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) * M2)) / M2 ^ 2 :=
        div_le_div_of_nonneg_right hscale' hM2sq.le
      _ = 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
        field_simp [ne_of_gt hM2]
  exact hnorm.trans hfinal

set_option maxHeartbeats 2400000 in
/-- The `P₁P₅` source moment, multiplied by its factorial normalization, is at most
`10¹² nd(d-1)(d² + δ)` for `d`-regular degree sequences with `1024 d² ≤ n`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_sourceMoment_factorial_paperScale
    {n d delta : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ)) :
    ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
        ((Nat.factorial d) ^ n : ℕ) : ℝ) *
        mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt
          (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
          (g := d) (M := n * d / 2) delta ≤
      10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (delta : ℝ)) := by
  have hdpos : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hdreal4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1real : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hMpos : 0 < n * d / 2 := by
    apply Nat.div_pos
    · have hnd : 0 < n * d := Nat.mul_pos hn hdpos
      omega
    · norm_num
  have hMreal : (0 : ℝ) < ((n * d / 2 : ℕ) : ℝ) := by
    exact_mod_cast hMpos
  have hcast :
      2 * ((n * d / 2 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) := by
    have hdiv : 2 * (n * d / 2) = n * d := Nat.mul_div_cancel' hparity
    exact_mod_cast hdiv
  have hfac :
      ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ) : ℝ) =
        1 / ((d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2) := by
    have hnexp : n - 2 + 2 = n := Nat.sub_add_cancel hn2
    have hdfac : Nat.factorial d = Nat.factorial (d - 2) * (d - 1) * d := by
      calc
        Nat.factorial d = Nat.factorial ((d - 1) + 1) := by
          rw [show (d - 1) + 1 = d by omega]
        _ = ((d - 1) + 1) * Nat.factorial (d - 1) := Nat.factorial_succ _
        _ = d * ((d - 2) + 1) * Nat.factorial (d - 2) := by
          rw [show d - 1 = (d - 2) + 1 by omega, Nat.factorial_succ]
          rw [show (d - 2) + 1 + 1 = d by omega]
          ring
        _ = Nat.factorial (d - 2) * (d - 1) * d := by
          rw [show d - 1 = (d - 2) + 1 by omega]
          ring
    push_cast
    rw [← hnexp, pow_add, hdfac]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    field_simp [ne_of_gt hdreal, ne_of_gt hdm1real]
    ring
  have hratio :
      ((8 * (d * (d + (d + 2))) : ℕ) : ℝ) /
          ((n * d / 2 : ℕ) : ℝ) =
        32 * ((d : ℝ) + 1) / (n : ℝ) := by
    push_cast
    field_simp [ne_of_gt hnreal, ne_of_gt hdreal, ne_of_gt hMreal]
    nlinarith [hcast]
  have hsource :
      ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ) : ℝ) *
          mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt
            (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
            (g := d) (M := n * d / 2) delta =
        ((n : ℝ) * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2 * (d : ℝ)) ^ 4 *
          (1024 * ((d : ℝ) + 1) ^ 2 + (delta : ℝ) *
            (4 * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2)) := by
    rw [hfac]
    dsimp [mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt]
    rw [hratio]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    field_simp [ne_of_gt hnreal, ne_of_gt hdreal, ne_of_gt hMreal,
      ne_of_gt hdm1real]
    ring
  have hx : 32 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hnreal).2
    nlinarith [hquad, sq_nonneg ((d : ℝ) - 1)]
  have hnx :
      (n : ℝ) * (32 * ((d : ℝ) + 1) / (n : ℝ)) =
        32 * ((d : ℝ) + 1) := by
    field_simp [ne_of_gt hnreal]
  have ht :
      (n : ℝ) * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2 * (d : ℝ) ≤
        42 * (d : ℝ) := by
    rw [hnx]
    nlinarith [hdreal4]
  have hcoef :
      1024 * ((d : ℝ) + 1) ^ 2 + (delta : ℝ) *
          (4 * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2) ≤
        1600 * (d : ℝ) ^ 2 + 6 * (delta : ℝ) := by
    have hsmall :
        4 * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2 ≤ 6 := by
      nlinarith [hx]
    have hmul :
        (delta : ℝ) * (4 * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2) ≤
          6 * (delta : ℝ) := by
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_left hsmall (by positivity : (0 : ℝ) ≤ delta)
    have hbase : 1024 * ((d : ℝ) + 1) ^ 2 ≤
        1600 * (d : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((d : ℝ) - 4)]
    exact add_le_add hbase hmul
  have hdown :
      512 * (d : ℝ) ^ 6 ≤
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
          (d : ℝ) ^ 2 := by
    calc
      512 * (d : ℝ) ^ 6 ≤ 1024 * (d : ℝ) ^ 5 * ((d : ℝ) - 1) := by
        have hpow : 0 ≤ (d : ℝ) ^ 5 := by positivity
        have hlin : 512 * (d : ℝ) ≤ 1024 * ((d : ℝ) - 1) := by
          nlinarith [hdreal4]
        have hmul := mul_le_mul_of_nonneg_left hlin hpow
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmul
      _ = 1024 * (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) *
          (d : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
          (d : ℝ) ^ 2 := by
        have hfactor :
            0 ≤ (d : ℝ) * ((d : ℝ) - 1) * (d : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hquad hfactor
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hM2lower : (d : ℝ) ^ 4 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    have hlin : (d : ℝ) ≤ 1024 * ((d : ℝ) - 1) := by
      nlinarith [hdreal4]
    have hmul := mul_le_mul_of_nonneg_left hlin
      (by positivity : 0 ≤ (d : ℝ) ^ 3)
    have hbase : (d : ℝ) ^ 4 ≤
        1024 * (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := by
      calc
        (d : ℝ) ^ 4 = (d : ℝ) ^ 3 * (d : ℝ) := by ring
        _ ≤ (d : ℝ) ^ 3 * (1024 * ((d : ℝ) - 1)) := hmul
        _ = 1024 * (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := by ring
    have hmul' := mul_le_mul_of_nonneg_right hquad
      (by positivity : 0 ≤ (d : ℝ) * ((d : ℝ) - 1))
    exact hbase.trans (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul')
  have hdownDelta :
      (delta : ℝ) * (d : ℝ) ^ 4 ≤
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (delta : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hM2lower
      (by positivity : (0 : ℝ) ≤ delta)
    simpa [mul_comm] using hmul
  have hconst :
      (42 * (d : ℝ)) ^ 4 *
          (1600 * (d : ℝ) ^ 2 + 6 * (delta : ℝ)) ≤
        10 ^ 12 * (512 * (d : ℝ) ^ 6 +
          (delta : ℝ) * (d : ℝ) ^ 4) := by
    have hnum1 : (42 : ℝ) ^ 4 * 1600 ≤ (10 : ℝ) ^ 12 * 512 := by
      norm_num
    have hnum2 : (42 : ℝ) ^ 4 * 6 ≤ (10 : ℝ) ^ 12 := by
      norm_num
    calc
      (42 * (d : ℝ)) ^ 4 *
          (1600 * (d : ℝ) ^ 2 + 6 * (delta : ℝ)) =
          ((42 : ℝ) ^ 4 * 1600) * (d : ℝ) ^ 6 +
            ((42 : ℝ) ^ 4 * 6) * ((delta : ℝ) * (d : ℝ) ^ 4) := by ring
      _ ≤ ((10 : ℝ) ^ 12 * 512) * (d : ℝ) ^ 6 +
            (10 : ℝ) ^ 12 * ((delta : ℝ) * (d : ℝ) ^ 4) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hnum1 (by positivity))
          (mul_le_mul_of_nonneg_right hnum2 (by positivity))
      _ = 10 ^ 12 * (512 * (d : ℝ) ^ 6 +
          (delta : ℝ) * (d : ℝ) ^ 4) := by ring
  have hmajor :
      ((n : ℝ) * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2 * (d : ℝ)) ^ 4 *
          (1024 * ((d : ℝ) + 1) ^ 2 + (delta : ℝ) *
            (4 * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2)) ≤
        10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
          ((d : ℝ) ^ 2 + (delta : ℝ)) := by
    have hpow :
        ((n : ℝ) * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2 * (d : ℝ)) ^ 4 ≤
          (42 * (d : ℝ)) ^ 4 := by
      gcongr
    have hprod := mul_le_mul hpow hcoef (by positivity) (by positivity)
    calc
      ((n : ℝ) * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2 * (d : ℝ)) ^ 4 *
          (1024 * ((d : ℝ) + 1) ^ 2 + (delta : ℝ) *
            (4 * (32 * ((d : ℝ) + 1) / (n : ℝ)) + 2)) ≤
          (42 * (d : ℝ)) ^ 4 *
            (1600 * (d : ℝ) ^ 2 + 6 * (delta : ℝ)) := hprod
      _ ≤ 10 ^ 12 * (512 * (d : ℝ) ^ 6 +
          (delta : ℝ) * (d : ℝ) ^ 4) := hconst
      _ ≤ 10 ^ 12 * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
          ((d : ℝ) ^ 2 + (delta : ℝ))) := by
        have hsum := add_le_add hdown hdownDelta
        have hsum' : 512 * (d : ℝ) ^ 6 +
            (delta : ℝ) * (d : ℝ) ^ 4 ≤
            (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
              ((d : ℝ) ^ 2 + (delta : ℝ)) := by
          have hsum'' : 512 * (d : ℝ) ^ 6 + (delta : ℝ) * (d : ℝ) ^ 4 ≤
              (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (d : ℝ) ^ 2 +
                (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (delta : ℝ) := hsum
          calc
            512 * (d : ℝ) ^ 6 + (delta : ℝ) * (d : ℝ) ^ 4 ≤
                (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (d : ℝ) ^ 2 +
                  (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (delta : ℝ) := hsum''
            _ = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
                ((d : ℝ) ^ 2 + (delta : ℝ)) := by ring
        exact mul_le_mul_of_nonneg_left hsum'
          (by norm_num : (0 : ℝ) ≤ 10 ^ 12)
      _ = 10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
          ((d : ℝ) ^ 2 + (delta : ℝ)) := by ring
  rw [hsource]
  rw [Nat.cast_sub (by omega : 1 ≤ d)]
  simpa only [Nat.cast_one] using hmajor

/-- The `P₄P₈` source moment satisfies the same bound `10¹² nd(d-1)(d² + δ)` as the `P₁P₅`
moment. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_sourceMoment_factorial_paperScale
    {n d delta : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ)) :
    ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
        ((Nat.factorial d) ^ n : ℕ) : ℝ) *
        mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
          (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
          (g := d) (M := n * d / 2) delta ≤
      10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (delta : ℝ)) := by
  simpa only [mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt,
    mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt] using
    (mckayWormaldDSwitchingReverseY2Y3P1P5_sourceMoment_factorial_paperScale
      (n := n) (d := d) (delta := delta) hn hn2 hd hparity hquad)

/-- The source moment is a sum of nonnegative terms. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt_nonneg
    {n d Gamma g M delta : ℕ} :
    0 ≤ mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt
      (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) delta := by
  dsimp [mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt]
  positivity

/-- The class aggregate of `Y₂ ∩ Y₃`: the number of reverse initial choices in both cases, summed
over the class with one fewer double link than `i`. -/
def mckayWormaldDSwitchingReverseY2Y3_classAggregate_I23
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3 q.1.1 z}

/-- The class aggregate of `Y₂` intersected with the `{p1,p5}` case of `Y₃`. -/
def mckayWormaldDSwitchingReverseY2Y3_classAggregate_I15
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}

/-- The class aggregate of `Y₂` intersected with the `{p4,p8}` case of `Y₃`. -/
def mckayWormaldDSwitchingReverseY2Y3_classAggregate_I48
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}

/-- The class aggregate of `Y₃ ∩ Y₄`, summed over the class with one fewer double link than `i`.
It splits into the eight aggregates below, indexed by the case of `Y₃` (`P15` for `{p1,p5}`,
`P48` for `{p4,p8}`) and the case of `Y₄` (`P12`, `P24`, `P56`, `P68` for the old links
`{p1,p2}`, `{p3,p4}`, `{p5,p6}`, `{p7,p8}` lying on a cell pair of multiplicity other than
one). -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4 q.1.1 z}

/-- The class aggregate of the `Y₃` case `{p1,p5}` intersected with the `Y₄` case `{p1,p2}`. -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P12
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}

/-- The class aggregate of the `Y₃` case `{p1,p5}` intersected with the `Y₄` case `{p3,p4}`. -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P24
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}

/-- The class aggregate of the `Y₃` case `{p1,p5}` intersected with the `Y₄` case `{p5,p6}`. -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P56
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}

/-- The class aggregate of the `Y₃` case `{p1,p5}` intersected with the `Y₄` case `{p7,p8}`. -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P68
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}

/-- The class aggregate of the `Y₃` case `{p4,p8}` intersected with the `Y₄` case `{p1,p2}`. -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P12
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}

/-- The class aggregate of the `Y₃` case `{p4,p8}` intersected with the `Y₄` case `{p3,p4}`. -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P24
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}

/-- The class aggregate of the `Y₃` case `{p4,p8}` intersected with the `Y₄` case `{p5,p6}`. -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P56
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}

/-- The class aggregate of the `Y₃` case `{p4,p8}` intersected with the `Y₄` case `{p7,p8}`. -/
def mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P68
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℕ :=
  ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}

/-- For a fixed cell `u`, at most `d³` ordered same-cell pairs have their first point matched into
a cell joined to `u`.  The port of `u` carrying the joining pair, the port of the first point's
mate, and the second port of the pair determine the pair, by involutivity. -/
theorem mckayWormaldDSwitchingReverseY3Y4_supportCellFirst_card_le
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} (u : Fin n) :
    Fintype.card
        {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
          pairingCellMultiplicity q u
            (q.1 (a.1, a.2.1.1)).1 ≠ 0} ≤ d ^ 3 := by
  let B :=
    {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
      pairingCellMultiplicity q u
        (q.1 (a.1, a.2.1.1)).1 ≠ 0}
  let witness : ∀ a : B,
      pairingCellFiber q u (q.1 (a.1.1, a.1.2.1.1)).1 :=
    fun a =>
      Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by
        simpa [pairingCellMultiplicity] using a.2)))
  let f : B → Fin d × (Fin d × Fin d) := fun a =>
    ((witness a).1,
      ((q.1 (a.1.1, a.1.2.1.1)).2, a.1.2.1.2))
  have hf : Function.Injective f := by
    intro x y h
    have hw : (witness x).1 = (witness y).1 :=
      congrArg Prod.fst h
    have hr :
        (q.1 (x.1.1, x.1.2.1.1)).2 =
          (q.1 (y.1.1, y.1.2.1.1)).2 :=
      congrArg (fun r : Fin d × (Fin d × Fin d) => r.2.1) h
    have hs : x.1.2.1.2 = y.1.2.1.2 :=
      congrArg (fun r : Fin d × (Fin d × Fin d) => r.2.2) h
    have hv :
        (q.1 (x.1.1, x.1.2.1.1)).1 =
          (q.1 (y.1.1, y.1.2.1.1)).1 := by
      calc
        (q.1 (x.1.1, x.1.2.1.1)).1 =
            (q.1 (u, (witness x).1)).1 := (witness x).2.symm
        _ = (q.1 (u, (witness y).1)).1 := by rw [hw]
        _ = (q.1 (y.1.1, y.1.2.1.1)).1 := (witness y).2
    have hmate :
        q.1 (x.1.1, x.1.2.1.1) =
          q.1 (y.1.1, y.1.2.1.1) := Prod.ext hv hr
    have hfirst :
        (x.1.1, x.1.2.1.1) = (y.1.1, y.1.2.1.1) :=
      mckayWormaldPairing_injective q hmate
    have hcell : x.1.1 = y.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hfirst
    have hport : x.1.2.1.1 = y.1.2.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hfirst
    have hpair : x.1.2 = y.1.2 := by
      apply Subtype.ext
      exact Prod.ext hport hs
    apply Subtype.ext
    exact Prod.ext hcell hpair
  change Fintype.card B ≤ d ^ 3
  calc
    Fintype.card B ≤ Fintype.card (Fin d × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = d ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- Counting target for the joint `Y₃`/`Y₄` cases: a double-link endpoint `e`, a port, and an
ordered same-cell pair whose first point is matched into a cell joined to the cell of `e`'s mate.
It has at most `(number of double-link endpoints) · d⁴` elements. -/
def mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :=
  Σ e : mckayWormaldDoubleLinkEndpoint q,
    Fin d ×
      {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
        pairingCellMultiplicity q (q.1 e.1).1
          (q.1 (a.1, a.2.1.1)).1 ≠ 0}

noncomputable instance
    mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirstFintype
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q) := by
  unfold mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst
  infer_instance

theorem mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst_card_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q) ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
  unfold mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst
  rw [Fintype.card_sigma]
  have hcard (e : mckayWormaldDoubleLinkEndpoint q) :
      Fintype.card
          {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
            pairingCellMultiplicity q (q.1 e.1).1
              (q.1 (a.1, a.2.1.1)).1 ≠ 0} ≤ d ^ 3 :=
    mckayWormaldDSwitchingReverseY3Y4_supportCellFirst_card_le
      (q := q) (q.1 e.1).1
  have hterm (e : mckayWormaldDoubleLinkEndpoint q) :
      Fintype.card
          (Fin d ×
            {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
              pairingCellMultiplicity q (q.1 e.1).1
                (q.1 (a.1, a.2.1.1)).1 ≠ 0}) ≤ d ^ 4 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    calc
      d * Fintype.card
            {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
              pairingCellMultiplicity q (q.1 e.1).1
                (q.1 (a.1, a.2.1.1)).1 ≠ 0} ≤ d * d ^ 3 :=
        Nat.mul_le_mul_left d (hcard e)
      _ = d ^ 4 := by ring
  calc
    (∑ e : mckayWormaldDoubleLinkEndpoint q,
        Fintype.card
          (Fin d ×
            {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
              pairingCellMultiplicity q (q.1 e.1).1
                (q.1 (a.1, a.2.1.1)).1 ≠ 0})) ≤
        ∑ _e : mckayWormaldDoubleLinkEndpoint q, d ^ 4 := by
      apply Finset.sum_le_sum
      intro e he
      exact hterm e
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
      simp

theorem mckayWormaldDSwitchingReverseY3Y4_supportCellSecond_card_le
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} (u : Fin n) :
    Fintype.card
        {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
          pairingCellMultiplicity q u
            (q.1 (a.1, a.2.1.2)).1 ≠ 0} ≤ d ^ 3 := by
  let B :=
    {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
      pairingCellMultiplicity q u
        (q.1 (a.1, a.2.1.2)).1 ≠ 0}
  let witness : ∀ a : B,
      pairingCellFiber q u (q.1 (a.1.1, a.1.2.1.2)).1 :=
    fun a =>
      Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by
        simpa [pairingCellMultiplicity] using a.2)))
  let f : B → Fin d × (Fin d × Fin d) := fun a =>
    ((witness a).1,
      ((q.1 (a.1.1, a.1.2.1.2)).2, a.1.2.1.1))
  have hf : Function.Injective f := by
    intro x y h
    have hw : (witness x).1 = (witness y).1 :=
      congrArg Prod.fst h
    have hr :
        (q.1 (x.1.1, x.1.2.1.2)).2 =
          (q.1 (y.1.1, y.1.2.1.2)).2 :=
      congrArg (fun r : Fin d × (Fin d × Fin d) => r.2.1) h
    have hs : x.1.2.1.1 = y.1.2.1.1 :=
      congrArg (fun r : Fin d × (Fin d × Fin d) => r.2.2) h
    have hv :
        (q.1 (x.1.1, x.1.2.1.2)).1 =
          (q.1 (y.1.1, y.1.2.1.2)).1 := by
      calc
        (q.1 (x.1.1, x.1.2.1.2)).1 =
            (q.1 (u, (witness x).1)).1 := (witness x).2.symm
        _ = (q.1 (u, (witness y).1)).1 := by rw [hw]
        _ = (q.1 (y.1.1, y.1.2.1.2)).1 := (witness y).2
    have hmate :
        q.1 (x.1.1, x.1.2.1.2) =
          q.1 (y.1.1, y.1.2.1.2) := Prod.ext hv hr
    have hsecond :
        (x.1.1, x.1.2.1.2) = (y.1.1, y.1.2.1.2) :=
      mckayWormaldPairing_injective q hmate
    have hcell : x.1.1 = y.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hsecond
    have hport : x.1.2.1.2 = y.1.2.1.2 :=
      congrArg (fun p : Fin n × Fin d => p.2) hsecond
    have hpair : x.1.2 = y.1.2 := by
      apply Subtype.ext
      exact Prod.ext hs hport
    apply Subtype.ext
    exact Prod.ext hcell hpair
  change Fintype.card B ≤ d ^ 3
  calc
    Fintype.card B ≤ Fintype.card (Fin d × (Fin d × Fin d)) :=
      Fintype.card_le_of_injective f hf
    _ = d ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- Counting target for the joint `Y₃`/`Y₄` cases: a double-link endpoint `e`, a port `b` of
`e`'s cell, and an ordered same-cell pair whose first point is matched into a cell joined to the
cell of the mate of `(e's cell, b)`. -/
def mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :=
  Σ e : mckayWormaldDoubleLinkEndpoint q, Σ b : Fin d,
    {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
      pairingCellMultiplicity q (q.1 (e.1.1, b)).1
        (q.1 (a.1, a.2.1.1)).1 ≠ 0}

noncomputable instance
    mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirstFintype
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q) := by
  unfold mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst
  infer_instance

theorem mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst_card_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q) ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
  unfold mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst
  simp_rw [Fintype.card_sigma]
  have hterm (e : mckayWormaldDoubleLinkEndpoint q) :
      (∑ b : Fin d,
        Fintype.card
          {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
            pairingCellMultiplicity q (q.1 (e.1.1, b)).1
              (q.1 (a.1, a.2.1.1)).1 ≠ 0}) ≤ d ^ 4 := by
    calc
      (∑ b : Fin d,
          Fintype.card
            {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
              pairingCellMultiplicity q (q.1 (e.1.1, b)).1
                (q.1 (a.1, a.2.1.1)).1 ≠ 0}) ≤
          ∑ _b : Fin d, d ^ 3 := by
        apply Finset.sum_le_sum
        intro b hb
        exact mckayWormaldDSwitchingReverseY3Y4_supportCellFirst_card_le
          (q := q) (q.1 (e.1.1, b)).1
      _ = d ^ 4 := by
        simp
        ring
  calc
    (∑ e : mckayWormaldDoubleLinkEndpoint q, ∑ b : Fin d,
        Fintype.card
          {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
            pairingCellMultiplicity q (q.1 (e.1.1, b)).1
              (q.1 (a.1, a.2.1.1)).1 ≠ 0}) ≤
        ∑ _e : mckayWormaldDoubleLinkEndpoint q, d ^ 4 := by
      apply Finset.sum_le_sum
      intro e he
      exact hterm e
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
      simp

/-- As `mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst`, but for the second point of the
same-cell pair. -/
def mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :=
  Σ e : mckayWormaldDoubleLinkEndpoint q,
    Fin d ×
      {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
        pairingCellMultiplicity q (q.1 e.1).1
          (q.1 (a.1, a.2.1.2)).1 ≠ 0}

noncomputable instance
    mckayWormaldDSwitchingReverseY3Y4SupportTargetESecondFintype
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q) := by
  unfold mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond
  infer_instance

theorem mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond_card_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q) ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
  unfold mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond
  rw [Fintype.card_sigma]
  have hcard (e : mckayWormaldDoubleLinkEndpoint q) :
      Fintype.card
          {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
            pairingCellMultiplicity q (q.1 e.1).1
              (q.1 (a.1, a.2.1.2)).1 ≠ 0} ≤ d ^ 3 :=
    mckayWormaldDSwitchingReverseY3Y4_supportCellSecond_card_le
      (q := q) (q.1 e.1).1
  have hterm (e : mckayWormaldDoubleLinkEndpoint q) :
      Fintype.card
          (Fin d ×
            {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
              pairingCellMultiplicity q (q.1 e.1).1
                (q.1 (a.1, a.2.1.2)).1 ≠ 0}) ≤ d ^ 4 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    calc
      d * Fintype.card
            {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
              pairingCellMultiplicity q (q.1 e.1).1
                (q.1 (a.1, a.2.1.2)).1 ≠ 0} ≤ d * d ^ 3 :=
        Nat.mul_le_mul_left d (hcard e)
      _ = d ^ 4 := by ring
  calc
    (∑ e : mckayWormaldDoubleLinkEndpoint q,
        Fintype.card
          (Fin d ×
            {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
              pairingCellMultiplicity q (q.1 e.1).1
                (q.1 (a.1, a.2.1.2)).1 ≠ 0})) ≤
        ∑ _e : mckayWormaldDoubleLinkEndpoint q, d ^ 4 := by
      apply Finset.sum_le_sum
      intro e he
      exact hterm e
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
      simp

/-- As `mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst`, but for the second point of the
same-cell pair. -/
def mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :=
  Σ e : mckayWormaldDoubleLinkEndpoint q, Σ b : Fin d,
    {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
      pairingCellMultiplicity q (q.1 (e.1.1, b)).1
        (q.1 (a.1, a.2.1.2)).1 ≠ 0}

noncomputable instance
    mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecondFintype
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q) := by
  unfold mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond
  infer_instance

theorem mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond_card_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q) ≤
      Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
  unfold mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond
  simp_rw [Fintype.card_sigma]
  have hterm (e : mckayWormaldDoubleLinkEndpoint q) :
      (∑ b : Fin d,
        Fintype.card
          {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
            pairingCellMultiplicity q (q.1 (e.1.1, b)).1
              (q.1 (a.1, a.2.1.2)).1 ≠ 0}) ≤ d ^ 4 := by
    calc
      (∑ b : Fin d,
          Fintype.card
            {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
              pairingCellMultiplicity q (q.1 (e.1.1, b)).1
                (q.1 (a.1, a.2.1.2)).1 ≠ 0}) ≤
          ∑ _b : Fin d, d ^ 3 := by
        apply Finset.sum_le_sum
        intro b hb
        exact mckayWormaldDSwitchingReverseY3Y4_supportCellSecond_card_le
          (q := q) (q.1 (e.1.1, b)).1
      _ = d ^ 4 := by
        simp
        ring
  calc
    (∑ e : mckayWormaldDoubleLinkEndpoint q, ∑ b : Fin d,
        Fintype.card
          {a : mckayWormaldDSwitchingOrderedSameCellPair n d //
            pairingCellMultiplicity q (q.1 (e.1.1, b)).1
              (q.1 (a.1, a.2.1.2)).1 ≠ 0}) ≤
        ∑ _e : mckayWormaldDoubleLinkEndpoint q, d ^ 4 := by
      apply Finset.sum_le_sum
      intro e he
      exact hterm e
    _ = Fintype.card (mckayWormaldDoubleLinkEndpoint q) * d ^ 4 := by
      simp

/-- The joint `{p1,p5}`/`{p1,p2}` case of `Y₃ ∩ Y₄` injects into
`mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst`: the choice is determined by the
double-link endpoint, the remaining port of the selected pair, and the other same-cell pair. -/
theorem mckayWormaldDSwitching_reverseY3Y4P15P12_card_le_support
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
            mckayWormaldDSwitchingReverseY4P1P2 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q) := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
          mckayWormaldDSwitchingReverseY4P1P2 q z} →
      mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p2 : Fin n × Fin d := (z.1.1.1, z.1.1.2.1.1)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z.1 := by
          intro h
          exact z.2.2.1 (Or.inl h)
        have hdiag' :=
          mckayWormaldDSwitching_reverseInitialChoice_not_diagonalBadChoice
            q z.1 hdiag
        have hAB : p2.1 ≠ (q.1 p2).1 := by
          simpa [p2, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdiag'.1.symm
        have hznotone :
            pairingCellMultiplicity q (q.1 p2).1 p2.1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P1P2, x, p2,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have hnotone : pairingCellMultiplicity q p2.1 (q.1 p2).1 ≠ 1 := by
          intro h
          exact hznotone (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p2 hAB hnotone
        exact ⟨p2, ⟨hAB, htwo⟩⟩
      have hsupport :
          pairingCellMultiplicity q (q.1 ep.1).1
            (q.1 (z.1.2.1, z.1.2.2.1.1)).1 ≠ 0 := by
        simpa [ep, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice,
          mckayWormaldDSwitchingReverseY3P1P5Raw] using z.2.1
      ⟨ep, ⟨z.1.1.2.1.2, ⟨z.1.2, hsupport⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q => r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hpoint
    have hp2 : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hpoint
    have hp3 : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q => r.2.1) h
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hp2 hp3
    have hfirst : x.1.1 = y.1.1 := Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q => r.2.2.1) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY3Y4P15P24_card_le_support
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q) := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
          mckayWormaldDSwitchingReverseY4P2P4 q z} →
      mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p3 : Fin n × Fin d := (z.1.1.1, z.1.1.2.1.2)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.2.1
        have hAC : p3.1 ≠ (q.1 p3).1 := by
          simpa [p3, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.1
        have hnotone :
            pairingCellMultiplicity q p3.1 (q.1 p3).1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P2P4, x, p3,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p3 hAC hnotone
        exact ⟨p3, ⟨hAC, htwo⟩⟩
      have hsupport :
          pairingCellMultiplicity q (q.1 (ep.1.1, z.1.1.2.1.1)).1
            (q.1 (z.1.2.1, z.1.2.2.1.1)).1 ≠ 0 := by
        simpa [ep, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice,
          mckayWormaldDSwitchingReverseY3P1P5Raw] using z.2.1
      ⟨ep, ⟨z.1.1.2.1.1, ⟨z.1.2, hsupport⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q =>
          r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hpoint
    have hp3 : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun p : Fin n × Fin d => p.2) hpoint
    have hp2 : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q =>
          r.2.1) h
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hp2 hp3
    have hfirst : x.1.1 = y.1.1 := Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q =>
          r.2.2.1) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY3Y4P15P56_card_le_support
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q) := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
          mckayWormaldDSwitchingReverseY4P5P6 q z} →
      mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p6 : Fin n × Fin d := (z.1.2.1, z.1.2.2.1.1)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.2.1
        have hAC : p6.1 ≠ (q.1 p6).1 := by
          simpa [p6, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.2.1
        have hznotone :
            pairingCellMultiplicity q (q.1 p6).1 p6.1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P5P6, x, p6,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have hnotone : pairingCellMultiplicity q p6.1 (q.1 p6).1 ≠ 1 := by
          intro h
          exact hznotone (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p6 hAC hnotone
        exact ⟨p6, ⟨hAC, htwo⟩⟩
      have hsupport :
          pairingCellMultiplicity q (q.1 ep.1).1
            (q.1 (z.1.1.1, z.1.1.2.1.1)).1 ≠ 0 := by
        simpa [ep, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice,
          mckayWormaldDSwitchingReverseY3P1P5Raw,
          mckayWormald_pairingCellMultiplicity_comm q] using z.2.1
      ⟨ep, ⟨z.1.2.2.1.2, ⟨z.1.1, hsupport⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q => r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hpoint
    have hp6 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hpoint
    have hp7 : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q => r.2.1) h
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hp6 hp7
    have hsecond : x.1.2 = y.1.2 := Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q => r.2.2.1) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY3Y4P15P68_card_le_support
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q) := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
          mckayWormaldDSwitchingReverseY4P6P8 q z} →
      mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p7 : Fin n × Fin d := (z.1.2.1, z.1.2.2.1.2)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.2.1
        have hAC : p7.1 ≠ (q.1 p7).1 := by
          simpa [p7, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.2.2
        have hnotone :
            pairingCellMultiplicity q p7.1 (q.1 p7).1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P6P8, x, p7,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p7 hAC hnotone
        exact ⟨p7, ⟨hAC, htwo⟩⟩
      have hsupport :
          pairingCellMultiplicity q (q.1 (ep.1.1, z.1.2.2.1.1)).1
            (q.1 (z.1.1.1, z.1.1.2.1.1)).1 ≠ 0 := by
        simpa [ep, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice,
          mckayWormaldDSwitchingReverseY3P1P5Raw,
          mckayWormald_pairingCellMultiplicity_comm q] using z.2.1
      ⟨ep, ⟨z.1.2.2.1.1, ⟨z.1.1, hsupport⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q =>
          r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hpoint
    have hp7 : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun p : Fin n × Fin d => p.2) hpoint
    have hp6 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q =>
          r.2.1) h
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hp6 hp7
    have hsecond : x.1.2 = y.1.2 := Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q =>
          r.2.2.1) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY3Y4P48P12_card_le_support
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q z ∧
            mckayWormaldDSwitchingReverseY4P1P2 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q) := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P4P8Raw q z ∧
          mckayWormaldDSwitchingReverseY4P1P2 q z} →
      mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p2 : Fin n × Fin d := (z.1.1.1, z.1.1.2.1.1)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdiag : ¬ mckayWormaldDSwitchingReverseDiagonalBadChoice q z.1 := by
          intro h
          exact z.2.2.1 (Or.inl h)
        have hdiag' :=
          mckayWormaldDSwitching_reverseInitialChoice_not_diagonalBadChoice
            q z.1 hdiag
        have hAB : p2.1 ≠ (q.1 p2).1 := by
          simpa [p2, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdiag'.1.symm
        have hznotone :
            pairingCellMultiplicity q (q.1 p2).1 p2.1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P1P2, x, p2,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have hnotone : pairingCellMultiplicity q p2.1 (q.1 p2).1 ≠ 1 := by
          intro h
          exact hznotone (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p2 hAB hnotone
        exact ⟨p2, ⟨hAB, htwo⟩⟩
      have hsupport :
          pairingCellMultiplicity q (q.1 (ep.1.1, z.1.1.2.1.2)).1
            (q.1 (z.1.2.1, z.1.2.2.1.2)).1 ≠ 0 := by
        simpa [ep, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice,
          mckayWormaldDSwitchingReverseY3P4P8Raw] using z.2.1
      ⟨ep, ⟨z.1.1.2.1.2, ⟨z.1.2, hsupport⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.1) =
          (y.1.1.1, y.1.1.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q =>
          r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hpoint
    have hp2 : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hpoint
    have hp3 : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q =>
          r.2.1) h
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hp2 hp3
    have hfirst : x.1.1 = y.1.1 := Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q =>
          r.2.2.1) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY3Y4P48P24_card_le_support
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q) := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P4P8Raw q z ∧
          mckayWormaldDSwitchingReverseY4P2P4 q z} →
      mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p3 : Fin n × Fin d := (z.1.1.1, z.1.1.2.1.2)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.2.1
        have hAC : p3.1 ≠ (q.1 p3).1 := by
          simpa [p3, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.1
        have hnotone :
            pairingCellMultiplicity q p3.1 (q.1 p3).1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P2P4, x, p3,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p3 hAC hnotone
        exact ⟨p3, ⟨hAC, htwo⟩⟩
      have hsupport :
          pairingCellMultiplicity q (q.1 ep.1).1
            (q.1 (z.1.2.1, z.1.2.2.1.2)).1 ≠ 0 := by
        simpa [ep, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice,
          mckayWormaldDSwitchingReverseY3P4P8Raw] using z.2.1
      ⟨ep, ⟨z.1.1.2.1.1, ⟨z.1.2, hsupport⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.1.1, x.1.1.2.1.2) =
          (y.1.1.1, y.1.1.2.1.2) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q =>
          r.1.1) h
    have hcell : x.1.1.1 = y.1.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hpoint
    have hp3 : x.1.1.2.1.2 = y.1.1.2.1.2 :=
      congrArg (fun p : Fin n × Fin d => p.2) hpoint
    have hp2 : x.1.1.2.1.1 = y.1.1.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q =>
          r.2.1) h
    have hpair : x.1.1.2 = y.1.1.2 := by
      apply Subtype.ext
      exact Prod.ext hp2 hp3
    have hfirst : x.1.1 = y.1.1 := Prod.ext hcell hpair
    have hsecond : x.1.2 = y.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q =>
          r.2.2.1) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY3Y4P48P56_card_le_support
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q) := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P4P8Raw q z ∧
          mckayWormaldDSwitchingReverseY4P5P6 q z} →
      mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p6 : Fin n × Fin d := (z.1.2.1, z.1.2.2.1.1)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.2.1
        have hAC : p6.1 ≠ (q.1 p6).1 := by
          simpa [p6, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.2.1
        have hznotone :
            pairingCellMultiplicity q (q.1 p6).1 p6.1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P5P6, x, p6,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have hnotone : pairingCellMultiplicity q p6.1 (q.1 p6).1 ≠ 1 := by
          intro h
          exact hznotone (by
            rw [mckayWormald_pairingCellMultiplicity_comm q]
            exact h)
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p6 hAC hnotone
        exact ⟨p6, ⟨hAC, htwo⟩⟩
      have hsupport :
          pairingCellMultiplicity q (q.1 (ep.1.1, z.1.2.2.1.2)).1
            (q.1 (z.1.1.1, z.1.1.2.1.2)).1 ≠ 0 := by
        simpa [ep, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice,
          mckayWormaldDSwitchingReverseY3P4P8Raw,
          mckayWormald_pairingCellMultiplicity_comm q] using z.2.1
      ⟨ep, ⟨z.1.2.2.1.2, ⟨z.1.1, hsupport⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q =>
          r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hpoint
    have hp6 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hpoint
    have hp7 : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q =>
          r.2.1) h
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hp6 hp7
    have hsecond : x.1.2 = y.1.2 := Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q =>
          r.2.2.1) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

theorem mckayWormaldDSwitching_reverseY3Y4P48P68_card_le_support
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q)
    (htr : mckayWormaldTripleLinkCount q = 0) :
    Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3P4P8Raw q z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q z} ≤
      Fintype.card (mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q) := by
  let f :
      {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3P4P8Raw q z ∧
          mckayWormaldDSwitchingReverseY4P6P8 q z} →
      mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q :=
    fun z =>
      let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q z.1
      let p7 : Fin n × Fin d := (z.1.2.1, z.1.2.2.1.2)
      let ep : mckayWormaldDoubleLinkEndpoint q := by
        have hdist := mckayWormaldDSwitching_reverseY1_not_relevant
          q z.1 z.2.2.1
        have hAC : p7.1 ≠ (q.1 p7).1 := by
          simpa [p7, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice] using
            hdist.2.2.2
        have hnotone :
            pairingCellMultiplicity q p7.1 (q.1 p7).1 ≠ 1 := by
          simpa [mckayWormaldDSwitchingReverseY4P6P8, x, p7,
            mckayWormaldDSwitchingReverseLabelOfInitialChoice] using z.2.2.2
        have htwo :=
          mckayWormald_pairingCellMultiplicity_eq_two_of_truncated_of_tripleLinkCount_eq_zero
            ht htr p7 hAC hnotone
        exact ⟨p7, ⟨hAC, htwo⟩⟩
      have hsupport :
          pairingCellMultiplicity q (q.1 ep.1).1
            (q.1 (z.1.1.1, z.1.1.2.1.2)).1 ≠ 0 := by
        simpa [ep, x, mckayWormaldDSwitchingReverseLabelOfInitialChoice,
          mckayWormaldDSwitchingReverseY3P4P8Raw,
          mckayWormald_pairingCellMultiplicity_comm q] using z.2.1
      ⟨ep, ⟨z.1.2.2.1.1, ⟨z.1.1, hsupport⟩⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hpoint :
        (x.1.2.1, x.1.2.2.1.2) =
          (y.1.2.1, y.1.2.2.1.2) :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q =>
          r.1.1) h
    have hcell : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hpoint
    have hp7 : x.1.2.2.1.2 = y.1.2.2.1.2 :=
      congrArg (fun p : Fin n × Fin d => p.2) hpoint
    have hp6 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q =>
          r.2.1) h
    have hpair : x.1.2.2 = y.1.2.2 := by
      apply Subtype.ext
      exact Prod.ext hp6 hp7
    have hsecond : x.1.2 = y.1.2 := Prod.ext hcell hpair
    have hfirst : x.1.1 = y.1.1 :=
      congrArg
        (fun r : mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q =>
          r.2.2.1) h
    apply Subtype.ext
    exact Prod.ext hfirst hsecond
  exact Fintype.card_le_of_injective f hf

set_option maxHeartbeats 2400000 in
/-- The class aggregate of `Y₂` intersected with the `{p1,p5}` case of `Y₃` is at most
`10¹³ C nd(d-1)(d² + δ)`, where `C` is the size of the class with one fewer double link. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hscaleClean :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0) :
    (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I15 i : ℝ) ≤
      10 ^ 13 * (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
  let j := mckayWormaldClassIndexDoublePred i
  have hdpos : 0 < d := by omega
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hM : 0 < (∑ _v : Fin n, d) / 2 := by
    rw [hsum]
    apply Nat.div_pos
    · have hnd : 0 < n * d := Nat.mul_pos hn hdpos
      omega
    · norm_num
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hMnd : 0 < n * d / 2 := by
    rw [← hsum]
    exact hM
  have hMrealNd : (0 : ℝ) < ((n * d / 2 : ℕ) : ℝ) := by
    exact_mod_cast hMnd
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hcastSum :
      2 * (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) := by
    rw [hsum]
    exact_mod_cast (Nat.mul_div_cancel' hparity)
  have hiell : (j.1.1 : ℕ) = 0 := by
    simpa only [j, mckayWormaldClassIndexDoublePred] using hloop
  have hit : (j.2.2.1 : ℕ) = 0 := by
    simpa only [j, mckayWormaldClassIndexDoublePred] using htriple
  have hgEq : mckayWormaldDegreeMaximum (fun _ : Fin n => d) = d := by
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, by omega⟩
  have hscale :
      512 * (j.2.1.1 : ℕ) +
          4096 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2) := by
    simpa only [j, hgEq, mckayWormaldClassIndexDoublePred] using hscaleClean
  have hglobal :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_exists_relativeError_of_global_scale_scalar
      (i := j) hiell hit hM hscale
  dsimp only at hglobal
  rcases hglobal with ⟨R, hbranch, hR⟩
  let F : ℝ :=
    ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
      ((Nat.factorial d) ^ n : ℕ) : ℝ)
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass j)
  let Q : ℝ :=
    mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt
      (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
      (g := d) (M := n * d / 2) j.2.1.1
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Nat.cast_nonneg _
  have hF : 0 ≤ F := by
    dsimp [F]
    positivity
  have hQ : 0 ≤ Q := by
    change 0 ≤ mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt
      (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
      (g := d) (M := n * d / 2) j.2.1.1
    exact mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt_nonneg
  have hFCQ : 0 ≤ F * C * Q := by
    exact mul_nonneg (mul_nonneg hF hC) hQ
  have hbranch' :
      ((∑ q : mckayWormaldConfigurationClass j,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) : ℝ) ≤
        F * C * Q * (1 + R) := by
    simpa only [F, C, Q, j, hgEq, hsum,
      mckayWormaldClassIndexDoublePred] using hbranch
  have hR' :
      |R| ≤ 1920 * ((d * (d + (d + 2)) : ℕ) : ℝ) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    simpa only [j, hgEq, hsum, mckayWormaldClassIndexDoublePred] using hR
  have hBeq :
      1920 * ((d * (d + (d + 2)) : ℕ) : ℝ) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) =
        7680 * ((d : ℝ) + 1) / (n : ℝ) := by
    have hhalf : (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) = (n : ℝ) * d / 2 :=
      (eq_div_iff (two_ne_zero : (2 : ℝ) ≠ 0)).2 (by rwa [mul_comm])
    rw [hhalf]
    push_cast
    field_simp [hnreal.ne', hdreal.ne'] <;> ring
  have hB :
      1920 * ((d * (d + (d + 2)) : ℕ) : ℝ) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 := by
    rw [hBeq]
    exact hBscale
  have hRle : R ≤ 1 := by
    exact (le_abs_self R).trans (hR'.trans hB)
  have hone : 1 + R ≤ 2 := by linarith
  have hFQpred :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_sourceMoment_factorial_paperScale
      (n := n) (d := d) (delta := j.2.1.1) hn hn2 hd hparity hquad
  have hjdelta_real : (j.2.1.1 : ℝ) ≤ (i.2.1.1 : ℝ) := by
    exact_mod_cast (show j.2.1.1 ≤ i.2.1.1 by
      simp only [j, mckayWormaldClassIndexDoublePred]
      exact Nat.sub_le _ _)
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdnonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd1nonneg : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg (d - 1)
  have hbaseFactor :
      0 ≤ 10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    have h10 : (0 : ℝ) ≤ 10 ^ 12 := by norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg h10 hnnonneg) hdnonneg) hd1nonneg
  have hFQ :
      F * Q ≤
        10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
    calc
      F * Q ≤ 10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (j.2.1.1 : ℝ)) := hFQpred
      _ ≤ 10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left
        · simpa [add_comm] using
            add_le_add_left hjdelta_real ((d : ℝ) ^ 2)
        · exact hbaseFactor
  have hmain :
      ((∑ q : mckayWormaldConfigurationClass j,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}) : ℝ) ≤
      10 ^ 13 * C *
        ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
    calc
      _ ≤ F * C * Q * (1 + R) := hbranch'
      _ ≤ F * C * Q * 2 := by
        exact mul_le_mul_of_nonneg_left hone hFCQ
      _ = 2 * C * (F * Q) := by ring
      _ ≤ 2 * C *
          (10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
            ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) := by
        have h2C : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC
        exact mul_le_mul_of_nonneg_left hFQ h2C
      _ ≤ 10 ^ 13 * C *
          ((n * d * (d - 1) : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
        have hlast :
            0 ≤ (d : ℝ) ^ 2 + (i.2.1.1 : ℝ) := by
          exact add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        have hprodnonneg :
            0 ≤ C * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
              ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg hC hnnonneg) hdnonneg)
              hd1nonneg)
            hlast
        have hnum : (2 : ℝ) * 10 ^ 12 ≤ 10 ^ 13 := by norm_num
        calc
          2 * C * (10 ^ 12 * (n : ℝ) * (d : ℝ) *
              ((d - 1 : ℕ) : ℝ) *
              ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) =
              (2 * 10 ^ 12) *
                (C * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
                  ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) := by ring
          _ ≤ 10 ^ 13 *
              (C * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
                ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) :=
            mul_le_mul_of_nonneg_right hnum hprodnonneg
          _ = 10 ^ 13 * C *
              ((n * d * (d - 1) : ℕ) : ℝ) *
              ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
            push_cast
            ring
  simpa only [j, mckayWormaldDSwitchingReverseY2Y3_classAggregate_I15,
    Nat.cast_sum] using hmain

/-- The class aggregate of `Y₂` intersected with the `{p4,p8}` case of `Y₃` is at most
`10¹³ C nd(d-1)(d² + δ)`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hscaleClean :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0) :
    (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I48 i : ℝ) ≤
      10 ^ 13 * (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
  let j := mckayWormaldClassIndexDoublePred i
  have hdpos : 0 < d := by omega
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hM : 0 < (∑ _v : Fin n, d) / 2 := by
    rw [hsum]
    apply Nat.div_pos
    · have hnd : 0 < n * d := Nat.mul_pos hn hdpos
      omega
    · norm_num
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hMnd : 0 < n * d / 2 := by
    rw [← hsum]
    exact hM
  have hMrealNd : (0 : ℝ) < ((n * d / 2 : ℕ) : ℝ) := by
    exact_mod_cast hMnd
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hcastSum :
      2 * (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) := by
    rw [hsum]
    exact_mod_cast (Nat.mul_div_cancel' hparity)
  have hiell : (j.1.1 : ℕ) = 0 := by
    simpa only [j, mckayWormaldClassIndexDoublePred] using hloop
  have hit : (j.2.2.1 : ℕ) = 0 := by
    simpa only [j, mckayWormaldClassIndexDoublePred] using htriple
  have hgEq : mckayWormaldDegreeMaximum (fun _ : Fin n => d) = d := by
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, by omega⟩
  have hjdelta_le : j.2.1.1 ≤ i.2.1.1 := by
    simp only [j, mckayWormaldClassIndexDoublePred]
    exact Nat.sub_le _ _
  have hscale :
      512 * (j.2.1.1 : ℕ) +
          4096 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2) := by
    rw [hgEq]
    calc
      512 * (j.2.1.1 : ℕ) +
            4096 * (d * (d + (d + 2))) + 24 ≤
          512 * (i.2.1.1 : ℕ) +
            4096 * (d * (d + (d + 2))) + 24 := by
        omega
      _ ≤ 2 * ((∑ _v : Fin n, d) / 2) := hscaleClean
  have hglobal :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_exists_relativeError_of_global_scale_scalar
      (i := j) hiell hit hM hscale
  dsimp only at hglobal
  rcases hglobal with ⟨R, hbranch, hR⟩
  let F : ℝ :=
    ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
      ((Nat.factorial d) ^ n : ℕ) : ℝ)
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass j)
  let Q : ℝ :=
    mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
      (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
      (g := d) (M := n * d / 2) j.2.1.1
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Nat.cast_nonneg _
  have hF : 0 ≤ F := by
    dsimp [F]
    positivity
  have hQ : 0 ≤ Q := by
    change 0 ≤ mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt
      (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
      (g := d) (M := n * d / 2) j.2.1.1
    simpa only [mckayWormaldDSwitchingReverseY2Y3P4P8SourceMomentQAt,
      mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt] using
      (mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt_nonneg
        (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
        (g := d) (M := n * d / 2) (delta := j.2.1.1))
  have hFCQ : 0 ≤ F * C * Q := by
    exact mul_nonneg (mul_nonneg hF hC) hQ
  have hbranch' :
      ((∑ q : mckayWormaldConfigurationClass j,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) : ℝ) ≤
        F * C * Q * (1 + R) := by
    simpa only [F, C, Q, j, hgEq, hsum,
      mckayWormaldClassIndexDoublePred] using hbranch
  have hR' :
      |R| ≤ 1920 * ((d * (d + (d + 2)) : ℕ) : ℝ) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    simpa only [j, hgEq, hsum, mckayWormaldClassIndexDoublePred] using hR
  have hBeq :
      1920 * ((d * (d + (d + 2)) : ℕ) : ℝ) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) =
        7680 * ((d : ℝ) + 1) / (n : ℝ) := by
    have hhalf : (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) = (n : ℝ) * d / 2 :=
      (eq_div_iff (two_ne_zero : (2 : ℝ) ≠ 0)).2 (by rwa [mul_comm])
    rw [hhalf]
    push_cast
    field_simp [hnreal.ne', hdreal.ne'] <;> ring
  have hB :
      1920 * ((d * (d + (d + 2)) : ℕ) : ℝ) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 := by
    rw [hBeq]
    exact hBscale
  have hRle : R ≤ 1 := by
    exact (le_abs_self R).trans (hR'.trans hB)
  have hone : 1 + R ≤ 2 := by linarith
  have hjdelta_real : (j.2.1.1 : ℝ) ≤ (i.2.1.1 : ℝ) := by
    exact_mod_cast hjdelta_le
  have hFQpred :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_sourceMoment_factorial_paperScale
      (n := n) (d := d) (delta := j.2.1.1) hn hn2 hd hparity hquad
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdnonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd1nonneg : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg (d - 1)
  have hbaseFactor :
      0 ≤ 10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by
    have h10 : (0 : ℝ) ≤ 10 ^ 12 := by norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg h10 hnnonneg) hdnonneg) hd1nonneg
  have hFQ :
      F * Q ≤
        10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
    calc
      F * Q ≤ 10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (j.2.1.1 : ℝ)) := hFQpred
      _ ≤ 10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left
        · simpa [add_comm] using
            add_le_add_left hjdelta_real ((d : ℝ) ^ 2)
        · exact hbaseFactor
  have hmain :
      ((∑ q : mckayWormaldConfigurationClass j,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) : ℝ) ≤
      10 ^ 13 * C *
        ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
    calc
      _ ≤ F * C * Q * (1 + R) := hbranch'
      _ ≤ F * C * Q * 2 := by
        exact mul_le_mul_of_nonneg_left hone hFCQ
      _ = 2 * C * (F * Q) := by ring
      _ ≤ 2 * C *
          (10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
            ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) := by
        have h2C : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC
        exact mul_le_mul_of_nonneg_left hFQ h2C
      _ ≤ 10 ^ 13 * C *
          ((n * d * (d - 1) : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
        have hlast :
            0 ≤ (d : ℝ) ^ 2 + (i.2.1.1 : ℝ) := by
          exact add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        have hprodnonneg :
            0 ≤ C * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
              ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg hC hnnonneg) hdnonneg)
              hd1nonneg)
            hlast
        have hnum : (2 : ℝ) * 10 ^ 12 ≤ 10 ^ 13 := by norm_num
        calc
          2 * C * (10 ^ 12 * (n : ℝ) * (d : ℝ) *
              ((d - 1 : ℕ) : ℝ) *
              ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) =
              (2 * 10 ^ 12) *
                (C * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
                  ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) := by ring
          _ ≤ 10 ^ 13 *
              (C * (n : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) *
                ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) :=
            mul_le_mul_of_nonneg_right hnum hprodnonneg
          _ = 10 ^ 13 * C *
              ((n * d * (d - 1) : ℕ) : ℝ) *
              ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
            push_cast
            ring
  simpa only [j, mckayWormaldDSwitchingReverseY2Y3_classAggregate_I48,
    Nat.cast_sum] using hmain

/-- The `Y₂ ∩ Y₃` aggregate is at most the sum of its two parts, according to which new pair
(`{p1,p5}` or `{p4,p8}`) is already linked. -/
theorem mckayWormaldDSwitching_reverseY2Y3_classAggregate_intersection_branch_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let R := mckayWormaldDSwitchingReverseInitialChoice n d
    let I23 : ℕ :=
      ∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY3 q.1.1 z}
    let I23P1P5 : ℕ :=
      ∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}
    let I23P4P8 : ℕ :=
      ∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}
    I23 ≤ I23P1P5 + I23P4P8 := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let I23 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3 q.1.1 z}
  let I23P1P5 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z}
  let I23P4P8 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}
  change I23 ≤ I23P1P5 + I23P4P8
  have hterm : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY3 q.1.1 z} ≤
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z} +
          Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z} := by
    intro q
    let α := mckayWormaldDSwitchingReverseInitialChoice n d
    let f :
        {z : α //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3 q.1.1 z} →
          {z : α //
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z) ∨
            (mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z)} :=
      fun z =>
        ⟨z.1, by
          have hraw := z.2.2.2
          change mckayWormaldDSwitchingReverseY3Raw q.1.1 z.1 at hraw
          change mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z.1 ∨
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z.1 at hraw
          rcases hraw with h | h
          · exact Or.inl ⟨z.2.1, h⟩
          · exact Or.inr ⟨z.2.1, h⟩⟩
    exact (Fintype.card_le_of_injective f (by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z => z.1) hxy)).trans
        (Fintype.card_subtype_or _ _)
  calc
    I23 ≤ ∑ q : P,
        (Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z} +
          Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z}) := by
      dsimp [I23]
      exact Finset.sum_le_sum (fun q hq => hterm q)
    _ = I23P1P5 + I23P4P8 := by
      simp only [I23P1P5, I23P4P8, Finset.sum_add_distrib]

/-- The same splitting of the `Y₂ ∩ Y₃` aggregate, cast to `ℝ`. -/
theorem mckayWormaldDSwitching_reverseY2Y3_classAggregate_intersection_branch_real_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I23 i : ℝ) ≤
      (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I15 i : ℝ) +
        (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I48 i : ℝ) := by
  have hpartition :=
    mckayWormaldDSwitching_reverseY2Y3_classAggregate_intersection_branch_le
      (i := i)
  dsimp only at hpartition
  change mckayWormaldDSwitchingReverseY2Y3_classAggregate_I23 i ≤
    mckayWormaldDSwitchingReverseY2Y3_classAggregate_I15 i +
      mckayWormaldDSwitchingReverseY2Y3_classAggregate_I48 i at hpartition
  have cast_add {a b c : ℕ} (h : a ≤ b + c) :
      (a : ℝ) ≤ (b : ℝ) + (c : ℝ) := by
    have h' : (a : ℝ) ≤ ((b + c : ℕ) : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_add] at h'
    exact h'
  exact cast_add hpartition

/-- The `Y₂ ∩ Y₃` class aggregate is at most `2 · 10¹³ C nd(d-1)(d² + δ)`. -/
theorem mckayWormaldDSwitchingReverseY2Y3_classAggregate_intersection_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hscaleClean :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0) :
    (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I23 i : ℝ) ≤
      2 * 10 ^ 13 * (Fintype.card (mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
  have hbranch :=
    mckayWormaldDSwitching_reverseY2Y3_classAggregate_intersection_branch_real_le
      (i := i)
  have hscaleP1 :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2) := by
    calc
      512 * (i.2.1.1 - 1) +
            4096 * (d * (d + (d + 2))) + 24 ≤
          512 * (i.2.1.1 : ℕ) +
            4096 * (d * (d + (d + 2))) + 24 := by
        omega
      _ ≤ 2 * ((∑ _v : Fin n, d) / 2) := hscaleClean
  have hP1 :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_paperScale
      i hn hn2 hd hparity hscaleP1 hquad hBscale hloop htriple
  have hP4 :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_paperScale
      i hn hn2 hd hparity hscaleClean hquad hBscale hloop htriple
  let T : ℝ :=
    10 ^ 13 * (Fintype.card (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)) : ℝ) *
      ((n * d * (d - 1) : ℕ) : ℝ) *
      ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))
  have hP1T :
      (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I15 i : ℝ) ≤ T := by
    simpa only [T] using hP1
  have hP4T :
      (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I48 i : ℝ) ≤ T := by
    simpa only [T] using hP4
  calc
    (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I23 i : ℝ) ≤
        (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I15 i : ℝ) +
          (mckayWormaldDSwitchingReverseY2Y3_classAggregate_I48 i : ℝ) := hbranch
    _ ≤ T + T := add_le_add hP1T hP4T
    _ = 2 * 10 ^ 13 * (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          ((n * d * (d - 1) : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
      dsimp [T]
      ring

set_option maxHeartbeats 2400000 in
/-- The `Y₂ ∩ Y₃` correction normalized by `C M₂²`: it is at most `2 · 10¹³ (d² + δ) / M₂`. -/
theorem mckayWormaldDSwitchingReverseY2Y3_classAggregate_intersection_normalized_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hscaleClean :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let R := mckayWormaldDSwitchingReverseInitialChoice n d
    let C : ℝ := Fintype.card P
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let I23 : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY3 q.1.1 z}) : ℕ)
    I23 / (C * M2 ^ 2) ≤
      2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let C : ℝ := Fintype.card P
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let I23 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3 q.1.1 z}
  change (I23 : ℝ) / (C * M2 ^ 2) ≤
    2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  have hC : 0 < C := by
    dsimp [C, P]
    exact_mod_cast hpred
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hden : 0 < C * M2 ^ 2 := mul_pos hC (sq_pos_of_pos hM2)
  have hraw0 :=
    mckayWormaldDSwitchingReverseY2Y3_classAggregate_intersection_paperScale
      i hn hn2 hd hparity hscaleClean hquad hBscale hloop htriple
  have hraw : (I23 : ℝ) ≤
      2 * 10 ^ 13 * C * M2 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
    simpa [mckayWormaldDSwitchingReverseY2Y3_classAggregate_I23,
      I23, C, M2, P, R] using hraw0
  calc
    (I23 : ℝ) / (C * M2 ^ 2) ≤
        (2 * 10 ^ 13 * C * M2 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) /
          (C * M2 ^ 2) :=
      div_le_div_of_nonneg_right hraw hden.le
    _ = 2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
      field_simp [ne_of_gt hC, ne_of_gt hM2]

/-- The `Y₃ ∩ Y₄` aggregate is at most the sum of its eight parts, indexed by the two cases of
`Y₃` and the four cases of `Y₄`. -/
theorem mckayWormaldDSwitching_reverseY3Y4_classAggregate_intersection_branch_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34 i ≤
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P12 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P24 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P56 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P68 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P12 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P24 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P56 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P68 i := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let I34 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4 q.1.1 z}
  let h15_12 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}
  let h15_24 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}
  let h15_56 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}
  let h15_68 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}
  let h48_12 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}
  let h48_24 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}
  let h48_56 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}
  let h48_68 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}
  change I34 ≤ h15_12 + h15_24 + h15_56 + h15_68 +
    h48_12 + h48_24 + h48_56 + h48_68
  have hterm : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} := by
    intro q
    let b1 : R → Prop := fun z =>
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z
    let b2 : R → Prop := fun z =>
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z
    let b3 : R → Prop := fun z =>
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z
    let b4 : R → Prop := fun z =>
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z
    let b5 : R → Prop := fun z =>
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z
    let b6 : R → Prop := fun z =>
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z
    let b7 : R → Prop := fun z =>
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z
    let b8 : R → Prop := fun z =>
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z
    let f : {z : R //
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4 q.1.1 z} →
        {z : R // b1 z ∨ b2 z ∨ b3 z ∨ b4 z ∨
          b5 z ∨ b6 z ∨ b7 z ∨ b8 z} := fun z =>
      ⟨z.1, by
        have hy3 := z.2.1
        change ¬ mckayWormaldDSwitchingReverseY1 q.1.1 z.1 ∧
          mckayWormaldDSwitchingReverseY3Raw q.1.1 z.1 at hy3
        have hy4 := z.2.2
        change ¬ mckayWormaldDSwitchingReverseY1 q.1.1 z.1 ∧
          mckayWormaldDSwitchingReverseY4Raw q.1.1 z.1 at hy4
        rcases hy3 with ⟨_, hraw3⟩
        rcases hy4 with ⟨hguard, hraw4⟩
        change mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z.1 ∨
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z.1 at hraw3
        let x := mckayWormaldDSwitchingReverseLabelOfInitialChoice q.1.1 z.1
        change
          pairingCellMultiplicity q.1.1 x.p1.1 x.p2.1 ≠ 1 ∨
            pairingCellMultiplicity q.1.1 x.p2.1 x.p4.1 ≠ 1 ∨
            pairingCellMultiplicity q.1.1 x.p5.1 x.p6.1 ≠ 1 ∨
            pairingCellMultiplicity q.1.1 x.p6.1 x.p8.1 ≠ 1 at hraw4
        have hbranches :
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z.1 ∨
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z.1 ∨
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z.1 ∨
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z.1 := by
          rcases hraw4 with h | h | h | h
          · exact Or.inl ⟨hguard, h⟩
          · exact Or.inr (Or.inl ⟨hguard, h⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hguard, h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hguard, h⟩))
        have htarget : b1 z.1 ∨ b2 z.1 ∨ b3 z.1 ∨ b4 z.1 ∨
            b5 z.1 ∨ b6 z.1 ∨ b7 z.1 ∨ b8 z.1 := by
          dsimp [b1, b2, b3, b4, b5, b6, b7, b8]
          rcases hraw3 with h3 | h3
          · rcases hbranches with h4 | h4 | h4 | h4
            · exact Or.inl ⟨h3, h4⟩
            · exact Or.inr (Or.inl ⟨h3, h4⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩)))
          · rcases hbranches with h4 | h4 | h4 | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨h3, h4⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl ⟨h3, h4⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr ⟨h3, h4⟩))))))
        exact htarget⟩
    have hcard :
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4 q.1.1 z} ≤
          Fintype.card {z : R // b1 z ∨ b2 z ∨ b3 z ∨ b4 z ∨
            b5 z ∨ b6 z ∨ b7 z ∨ b8 z} :=
      Fintype.card_le_of_injective f (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z => z.1) hxy)
    have h78 := Fintype.card_subtype_or b7 b8
    have h678 :
        Fintype.card {z : R // b6 z ∨ b7 z ∨ b8 z} ≤
          Fintype.card {z : R // b6 z} +
            (Fintype.card {z : R // b7 z} + Fintype.card {z : R // b8 z}) := by
      calc
        _ ≤ Fintype.card {z : R // b6 z} +
            Fintype.card {z : R // b7 z ∨ b8 z} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := Nat.add_le_add_left h78 _
    have h5678 :
        Fintype.card {z : R // b5 z ∨ b6 z ∨ b7 z ∨ b8 z} ≤
          Fintype.card {z : R // b5 z} +
            (Fintype.card {z : R // b6 z} +
              (Fintype.card {z : R // b7 z} + Fintype.card {z : R // b8 z})) := by
      calc
        _ ≤ Fintype.card {z : R // b5 z} +
            Fintype.card {z : R // b6 z ∨ b7 z ∨ b8 z} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := Nat.add_le_add_left h678 _
    have h45678 :
        Fintype.card {z : R // b4 z ∨ b5 z ∨ b6 z ∨ b7 z ∨ b8 z} ≤
          Fintype.card {z : R // b4 z} +
            (Fintype.card {z : R // b5 z} +
              (Fintype.card {z : R // b6 z} +
                (Fintype.card {z : R // b7 z} + Fintype.card {z : R // b8 z}))) := by
      calc
        _ ≤ Fintype.card {z : R // b4 z} +
            Fintype.card {z : R // b5 z ∨ b6 z ∨ b7 z ∨ b8 z} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := Nat.add_le_add_left h5678 _
    have h345678 :
        Fintype.card {z : R // b3 z ∨ b4 z ∨ b5 z ∨ b6 z ∨ b7 z ∨ b8 z} ≤
          Fintype.card {z : R // b3 z} +
            (Fintype.card {z : R // b4 z} +
              (Fintype.card {z : R // b5 z} +
                (Fintype.card {z : R // b6 z} +
                  (Fintype.card {z : R // b7 z} + Fintype.card {z : R // b8 z})))) := by
      calc
        _ ≤ Fintype.card {z : R // b3 z} +
            Fintype.card {z : R // b4 z ∨ b5 z ∨ b6 z ∨ b7 z ∨ b8 z} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := Nat.add_le_add_left h45678 _
    have h2345678 :
        Fintype.card {z : R // b2 z ∨ b3 z ∨ b4 z ∨ b5 z ∨ b6 z ∨ b7 z ∨ b8 z} ≤
          Fintype.card {z : R // b2 z} +
            (Fintype.card {z : R // b3 z} +
              (Fintype.card {z : R // b4 z} +
                (Fintype.card {z : R // b5 z} +
                  (Fintype.card {z : R // b6 z} +
                    (Fintype.card {z : R // b7 z} + Fintype.card {z : R // b8 z}))))) := by
      calc
        _ ≤ Fintype.card {z : R // b2 z} +
            Fintype.card {z : R // b3 z ∨ b4 z ∨ b5 z ∨ b6 z ∨ b7 z ∨ b8 z} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := Nat.add_le_add_left h345678 _
    have h12345678 :
        Fintype.card {z : R // b1 z ∨ b2 z ∨ b3 z ∨ b4 z ∨ b5 z ∨ b6 z ∨ b7 z ∨ b8 z} ≤
          Fintype.card {z : R // b1 z} +
            (Fintype.card {z : R // b2 z} +
              (Fintype.card {z : R // b3 z} +
                (Fintype.card {z : R // b4 z} +
                  (Fintype.card {z : R // b5 z} +
                    (Fintype.card {z : R // b6 z} +
                      (Fintype.card {z : R // b7 z} + Fintype.card {z : R // b8 z})))))) := by
      calc
        _ ≤ Fintype.card {z : R // b1 z} +
            Fintype.card {z : R // b2 z ∨ b3 z ∨ b4 z ∨ b5 z ∨ b6 z ∨ b7 z ∨ b8 z} :=
          Fintype.card_subtype_or _ _
        _ ≤ _ := Nat.add_le_add_left h2345678 _
    have hfinal := hcard.trans h12345678
    simpa [b1, b2, b3, b4, b5, b6, b7, b8, Nat.add_assoc] using hfinal
  calc
    I34 ≤ ∑ q : P, (
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} +
        Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
              mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) := by
      dsimp [I34]
      exact Finset.sum_le_sum (fun q hq => hterm q)
    _ = h15_12 + h15_24 + h15_56 + h15_68 +
        h48_12 + h48_24 + h48_56 + h48_68 := by
      simp only [h15_12, h15_24, h15_56, h15_68, h48_12, h48_24,
        h48_56, h48_68, Finset.sum_add_distrib]

/-- The eight parts of the `Y₃ ∩ Y₄` aggregate total at most `C · 32 (δ - 1) d⁴`, by the eight
injections into the counting targets above. -/
theorem mckayWormaldDSwitchingReverseY3Y4_classAggregate_intersection_card_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (htriple : i.2.2.1 = 0) :
    mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P12 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P24 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P56 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P68 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P12 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P24 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P56 i +
        mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P68 i ≤
      Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) *
        (32 * (i.2.1.1 - 1) * d ^ 4) := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let K : ℕ := 4 * (i.2.1.1 - 1) * d ^ 4
  have htr : ∀ q : P, mckayWormaldTripleLinkCount q.1.1 = 0 := by
    intro q
    have htrPred :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    simpa [mckayWormaldClassIndexDoublePred, htriple] using htrPred
  have hendpoint : ∀ q : P,
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
        4 * (i.2.1.1 - 1) := by
    intro q
    have hdoubleCount :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexDoublePred i) q
    calc
      Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) =
          4 * mckayWormaldDoubleLinkCount q.1.1 :=
        mckayWormaldDoubleLinkEndpoint_card q.1.1
      _ = 4 * (i.2.1.1 - 1) := by
        simpa [mckayWormaldClassIndexDoublePred] using
          congrArg (fun x : ℕ => 4 * x) hdoubleCount
  have h15_12 : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} ≤ K := by
    intro q
    calc
      _ ≤ Fintype.card
          (mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q.1.1) :=
        mckayWormaldDSwitching_reverseY3Y4P15P12_card_le_support
          (q := q.1.1) q.1.2 (htr q)
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) * d ^ 4 :=
        mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst_card_le q.1.1
      _ = K := by
        rw [hendpoint q]
  have h15_24 : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} ≤ K := by
    intro q
    calc
      _ ≤ Fintype.card
          (mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q.1.1) :=
        mckayWormaldDSwitching_reverseY3Y4P15P24_card_le_support
          (q := q.1.1) q.1.2 (htr q)
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) * d ^ 4 :=
        mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst_card_le q.1.1
      _ = K := by
        rw [hendpoint q]
  have h15_56 : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} ≤ K := by
    intro q
    calc
      _ ≤ Fintype.card
          (mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst q.1.1) :=
        mckayWormaldDSwitching_reverseY3Y4P15P56_card_le_support
          (q := q.1.1) q.1.2 (htr q)
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) * d ^ 4 :=
        mckayWormaldDSwitchingReverseY3Y4SupportTargetEFirst_card_le q.1.1
      _ = K := by
        rw [hendpoint q]
  have h15_68 : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤ K := by
    intro q
    calc
      _ ≤ Fintype.card
          (mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst q.1.1) :=
        mckayWormaldDSwitching_reverseY3Y4P15P68_card_le_support
          (q := q.1.1) q.1.2 (htr q)
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) * d ^ 4 :=
        mckayWormaldDSwitchingReverseY3Y4SupportTargetBEFirst_card_le q.1.1
      _ = K := by
        rw [hendpoint q]
  have h48_12 : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z} ≤ K := by
    intro q
    calc
      _ ≤ Fintype.card
          (mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q.1.1) :=
        mckayWormaldDSwitching_reverseY3Y4P48P12_card_le_support
          (q := q.1.1) q.1.2 (htr q)
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) * d ^ 4 :=
        mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond_card_le q.1.1
      _ = K := by
        rw [hendpoint q]
  have h48_24 : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z} ≤ K := by
    intro q
    calc
      _ ≤ Fintype.card
          (mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q.1.1) :=
        mckayWormaldDSwitching_reverseY3Y4P48P24_card_le_support
          (q := q.1.1) q.1.2 (htr q)
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) * d ^ 4 :=
        mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond_card_le q.1.1
      _ = K := by
        rw [hendpoint q]
  have h48_56 : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z} ≤ K := by
    intro q
    calc
      _ ≤ Fintype.card
          (mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond q.1.1) :=
        mckayWormaldDSwitching_reverseY3Y4P48P56_card_le_support
          (q := q.1.1) q.1.2 (htr q)
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) * d ^ 4 :=
        mckayWormaldDSwitchingReverseY3Y4SupportTargetBESecond_card_le q.1.1
      _ = K := by
        rw [hendpoint q]
  have h48_68 : ∀ q : P,
      Fintype.card {z : R //
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
            mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z} ≤ K := by
    intro q
    calc
      _ ≤ Fintype.card
          (mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond q.1.1) :=
        mckayWormaldDSwitching_reverseY3Y4P48P68_card_le_support
          (q := q.1.1) q.1.2 (htr q)
      _ ≤ Fintype.card (mckayWormaldDoubleLinkEndpoint q.1.1) * d ^ 4 :=
        mckayWormaldDSwitchingReverseY3Y4SupportTargetESecond_card_le q.1.1
      _ = K := by
        rw [hendpoint q]
  have hsum15_12 :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P12 i ≤
        Fintype.card P * K := by
    change (∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}) ≤
      Fintype.card P * K
    calc
      _ ≤ ∑ _q : P, K := by
        apply Finset.sum_le_sum
        intro q hq
        exact h15_12 q
      _ = Fintype.card P * K := by simp
  have hsum15_24 :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P24 i ≤
        Fintype.card P * K := by
    change (∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) ≤
      Fintype.card P * K
    calc
      _ ≤ ∑ _q : P, K := by
        apply Finset.sum_le_sum
        intro q hq
        exact h15_24 q
      _ = Fintype.card P * K := by simp
  have hsum15_56 :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P56 i ≤
        Fintype.card P * K := by
    change (∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
      Fintype.card P * K
    calc
      _ ≤ ∑ _q : P, K := by
        apply Finset.sum_le_sum
        intro q hq
        exact h15_56 q
      _ = Fintype.card P * K := by simp
  have hsum15_68 :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P68 i ≤
        Fintype.card P * K := by
    change (∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
      Fintype.card P * K
    calc
      _ ≤ ∑ _q : P, K := by
        apply Finset.sum_le_sum
        intro q hq
        exact h15_68 q
      _ = Fintype.card P * K := by simp
  have hsum48_12 :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P12 i ≤
        Fintype.card P * K := by
    change (∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P1P2 q.1.1 z}) ≤
      Fintype.card P * K
    calc
      _ ≤ ∑ _q : P, K := by
        apply Finset.sum_le_sum
        intro q hq
        exact h48_12 q
      _ = Fintype.card P * K := by simp
  have hsum48_24 :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P24 i ≤
        Fintype.card P * K := by
    change (∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P2P4 q.1.1 z}) ≤
      Fintype.card P * K
    calc
      _ ≤ ∑ _q : P, K := by
        apply Finset.sum_le_sum
        intro q hq
        exact h48_24 q
      _ = Fintype.card P * K := by simp
  have hsum48_56 :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P56 i ≤
        Fintype.card P * K := by
    change (∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P5P6 q.1.1 z}) ≤
      Fintype.card P * K
    calc
      _ ≤ ∑ _q : P, K := by
        apply Finset.sum_le_sum
        intro q hq
        exact h48_56 q
      _ = Fintype.card P * K := by simp
  have hsum48_68 :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P68 i ≤
        Fintype.card P * K := by
    change (∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4P6P8 q.1.1 z}) ≤
      Fintype.card P * K
    calc
      _ ≤ ∑ _q : P, K := by
        apply Finset.sum_le_sum
        intro q hq
        exact h48_68 q
      _ = Fintype.card P * K := by simp
  calc
    mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P12 i +
          mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P24 i +
          mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P56 i +
          mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P68 i +
          mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P12 i +
          mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P24 i +
          mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P56 i +
          mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P68 i ≤
        Fintype.card P * K + Fintype.card P * K +
          Fintype.card P * K + Fintype.card P * K +
          Fintype.card P * K + Fintype.card P * K +
          Fintype.card P * K + Fintype.card P * K := by
      omega
    _ = Fintype.card P * (32 * (i.2.1.1 - 1) * d ^ 4) := by
      dsimp [K]
      ring

set_option maxHeartbeats 2400000 in
/-- The arithmetic step `32 (δ - 1) d⁴ ≤ 10¹³ nd(d-1)(d² + δ)`, for `d ≥ 4` and `1024 d² ≤ n`. -/
theorem mckayWormaldDSwitchingReverseY3Y4_scale_arithmetic
    {n d delta : ℕ} (hd : 4 ≤ d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ)) :
    32 * ((delta - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤
      10 ^ 13 * ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (delta : ℝ)) := by
  have hdreal4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdeltaSub : ((delta - 1 : ℕ) : ℝ) ≤ (delta : ℝ) := by
    exact_mod_cast (Nat.sub_le delta 1)
  have hM2eq : ((n * d * (d - 1) : ℕ) : ℝ) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    rfl
  have hM2lower : (d : ℝ) ^ 4 ≤
      ((n * d * (d - 1) : ℕ) : ℝ) := by
    have hlin : (d : ℝ) ≤ 1024 * ((d : ℝ) - 1) := by
      linarith [hdreal4]
    have hmul := mul_le_mul_of_nonneg_left hlin
      (by positivity : 0 ≤ (d : ℝ) ^ 3)
    have hbase : (d : ℝ) ^ 4 ≤
        1024 * (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := by
      calc
        (d : ℝ) ^ 4 = (d : ℝ) ^ 3 * (d : ℝ) := by ring
        _ ≤ (d : ℝ) ^ 3 * (1024 * ((d : ℝ) - 1)) := hmul
        _ = 1024 * (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := by ring
    have hdnonneg : 0 ≤ (d : ℝ) := by linarith [hdreal4]
    have hd1nonneg : 0 ≤ (d : ℝ) - 1 := by linarith [hdreal4]
    have hfactor : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) :=
      mul_nonneg hdnonneg hd1nonneg
    have hmul' := mul_le_mul_of_nonneg_right hquad hfactor
    calc
      (d : ℝ) ^ 4 ≤
          1024 * (d : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) - 1) := hbase
      _ ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
      _ = ((n * d * (d - 1) : ℕ) : ℝ) := hM2eq.symm
  have hleft :
      32 * ((delta - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤
        32 * (delta : ℝ) * ((n * d * (d - 1) : ℕ) : ℝ) := by
    have hstep1 : ((delta - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤
        (delta : ℝ) * (d : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right hdeltaSub (by positivity)
    have hstep2 : (delta : ℝ) * (d : ℝ) ^ 4 ≤
        (delta : ℝ) * ((n * d * (d - 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hM2lower (by positivity)
    calc
      32 * ((delta - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤
          32 * ((delta : ℝ) * (d : ℝ) ^ 4) := by
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left hstep1
            (by norm_num : (0 : ℝ) ≤ 32)
      _ ≤ 32 * ((delta : ℝ) * ((n * d * (d - 1) : ℕ) : ℝ)) := by
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left hstep2
            (by norm_num : (0 : ℝ) ≤ 32)
      _ = 32 * (delta : ℝ) * ((n * d * (d - 1) : ℕ) : ℝ) := by ring
  have hconst : 32 * (delta : ℝ) ≤
      10 ^ 13 * ((d : ℝ) ^ 2 + (delta : ℝ)) := by
    have hdeltaX : (delta : ℝ) ≤ (d : ℝ) ^ 2 + (delta : ℝ) := by
      linarith [sq_nonneg (d : ℝ)]
    calc
      32 * (delta : ℝ) ≤ 10 ^ 13 * (delta : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 10 ^ 13 * ((d : ℝ) ^ 2 + (delta : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hdeltaX (by norm_num)
  have hM2nonneg : 0 ≤ ((n * d * (d - 1) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  calc
    32 * ((delta - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤
        32 * (delta : ℝ) * ((n * d * (d - 1) : ℕ) : ℝ) := hleft
    _ ≤ 10 ^ 13 * ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (delta : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hconst hM2nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- The `Y₃ ∩ Y₄` aggregate is at most `C · 32 (δ - 1) d⁴`, as a real inequality. -/
theorem mckayWormaldDSwitchingReverseY3Y4_classAggregate_intersection_real_le
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (htriple : i.2.2.1 = 0) :
    (mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34 i : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (32 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4) := by
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  have hpartition :=
    mckayWormaldDSwitching_reverseY3Y4_classAggregate_intersection_branch_le
      (i := i)
  have hcard :=
    mckayWormaldDSwitchingReverseY3Y4_classAggregate_intersection_card_le
      (i := i) htriple
  have hnat :
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34 i ≤
        Fintype.card P * (32 * (i.2.1.1 - 1) * d ^ 4) := by
    calc
      mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34 i ≤
          mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P12 i +
            mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P24 i +
            mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P56 i +
            mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P15P68 i +
            mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P12 i +
            mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P24 i +
            mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P56 i +
            mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34P48P68 i :=
        hpartition
      _ ≤ Fintype.card P * (32 * (i.2.1.1 - 1) * d ^ 4) := hcard
  have hreal :
      (mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34 i : ℝ) ≤
        ((Fintype.card P * (32 * (i.2.1.1 - 1) * d ^ 4) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    (mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34 i : ℝ) ≤
        ((Fintype.card P * (32 * (i.2.1.1 - 1) * d ^ 4) : ℕ) : ℝ) := hreal
    _ = (Fintype.card P : ℝ) *
        (32 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4) := by
      push_cast
      ring

set_option maxHeartbeats 2400000 in
/-- The `Y₃ ∩ Y₄` class aggregate is at most `10¹³ C nd(d-1)(d² + δ)`; the only size hypothesis
used is `1024 d² ≤ n`. -/
theorem mckayWormaldDSwitchingReverseY3Y4_classAggregate_intersection_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hd : 4 ≤ d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (htriple : i.2.2.1 = 0) :
    (mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34 i : ℝ) ≤
      10 ^ 13 * (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
  have hmain :=
    mckayWormaldDSwitchingReverseY3Y4_classAggregate_intersection_real_le
      (i := i) htriple
  have hscale :=
    mckayWormaldDSwitchingReverseY3Y4_scale_arithmetic
      (n := n) (d := d) (delta := i.2.1.1) hd hquad
  have hC :
      0 ≤ (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) :=
    Nat.cast_nonneg _
  calc
    (mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34 i : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
          (32 * ((i.2.1.1 - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4) := hmain
    _ ≤ (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (10 ^ 13 * ((n * d * (d - 1) : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hscale hC
    _ = 10 ^ 13 * (Fintype.card (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        ((n * d * (d - 1) : ℕ) : ℝ) *
        ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by ring

set_option maxHeartbeats 2400000 in
/-- The `Y₃ ∩ Y₄` correction normalized by `C M₂²`, the normalization of the union aggregate: it
is at most `10¹³ (d² + δ) / M₂`. -/
theorem mckayWormaldDSwitchingReverseY3Y4_classAggregate_intersection_normalized_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let R := mckayWormaldDSwitchingReverseInitialChoice n d
    let C : ℝ := Fintype.card P
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let I34 : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
    I34 / (C * M2 ^ 2) ≤
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let C : ℝ := Fintype.card P
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let I34 : ℕ :=
    ∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4 q.1.1 z}
  change (I34 : ℝ) / (C * M2 ^ 2) ≤
    10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  have hC : 0 < C := by
    dsimp [C, P]
    exact_mod_cast hpred
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hden : 0 < C * M2 ^ 2 := mul_pos hC (sq_pos_of_pos hM2)
  have hraw0 :=
    mckayWormaldDSwitchingReverseY3Y4_classAggregate_intersection_paperScale
      (i := i) hd hquad htriple
  have hraw : (I34 : ℝ) ≤
      10 ^ 13 * C * M2 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) := by
    simpa [mckayWormaldDSwitchingReverseY3Y4_classAggregate_I34,
      I34, C, M2, P, R] using hraw0
  calc
    (I34 : ℝ) / (C * M2 ^ 2) ≤
        (10 ^ 13 * C * M2 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ))) /
          (C * M2 ^ 2) :=
      div_le_div_of_nonneg_right hraw hden.le
    _ = 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
      field_simp [ne_of_gt hC, ne_of_gt hM2]

set_option maxHeartbeats 2400000 in
/-- The inclusion-exclusion lower bound for `Y₂ ∪ Y₃ ∪ Y₄` with the three normalized pairwise
corrections inserted.  The signed `Y₄` lower polynomial and the main `Y₂`, `Y₃` terms are
unchanged. -/
theorem mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hdelta : 0 < i.2.1.1)
    (hscaleRaw : d ^ 2 ≤ n)
    (hscaleClean :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hscaleY23 :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i))) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let R := mckayWormaldDSwitchingReverseInitialChoice n d
    let C : ℝ := Fintype.card P
    let M : ℝ := (n * d : ℕ)
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
    let U : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
    let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let E3 : ℝ :=
      2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
      (n * d * (d - 1))
    let B4 : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) *
          (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let A4 : ℕ :=
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
    let M4 : ℕ :=
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1)
    let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let Y4Lower : ℝ :=
      4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
        8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
        4 * (R4 : ℝ) ^ 2
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
        (2 * M2 ^ 2 / M ^ 3 - E3) + Y4Lower / M2 ^ 2 -
        2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
      U / (C * M2 ^ 2) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let C : ℝ := Fintype.card P
  let M : ℝ := (n * d : ℕ)
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
  let I23 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY3 q.1.1 z}) : ℕ)
  let I24 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let I34 : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY3 q.1.1 z ∧
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let U : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let E3 : ℝ :=
    2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
    (n * d * (d - 1))
  let B4 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let A4 : ℕ :=
    Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M4 : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let Y4Lower : ℝ :=
    4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
      8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
      4 * (R4 : ℝ) ^ 2
  change M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) + Y4Lower / M2 ^ 2 -
      2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
    U / (C * M2 ^ 2)
  have hbase :=
    mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale_sub_pairwise
      i hn hn2 hd hparity hdelta hscaleRaw hscaleClean hquad
      hdeltaN hBscale hloop htriple hpred
  change M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) + Y4Lower / M2 ^ 2 -
      I23 / (C * M2 ^ 2) - I24 / (C * M2 ^ 2) -
      I34 / (C * M2 ^ 2) ≤ U / (C * M2 ^ 2) at hbase
  have h23 : I23 / (C * M2 ^ 2) ≤
      2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
    simpa [I23, C, M2, P, R] using
      (mckayWormaldDSwitchingReverseY2Y3_classAggregate_intersection_normalized_paperScale
        i hn hn2 hd hparity hscaleY23 hquad hBscale hloop htriple hpred)
  have h24 : I24 / (C * M2 ^ 2) ≤
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
    simpa [I24, C, M2, P, R] using
      (mckayWormaldDSwitching_reverseY2Y4_classAggregate_intersection_paperScale
        i hn hd hdelta hquad htriple hpred)
  have h34 : I34 / (C * M2 ^ 2) ≤
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 := by
    simpa [I34, C, M2, P, R] using
      (mckayWormaldDSwitchingReverseY3Y4_classAggregate_intersection_normalized_paperScale
        i hn hd hquad htriple hpred)
  linarith

set_option maxHeartbeats 2400000 in
/-- The signed `Y₄` lower polynomial `Y4Lower / M₂²` is at least its main term
`16 δ M₃ / M₂²` minus explicit corrections involving `B₄` and `R₄`, given a bound on the factorial
moment `M₄`. -/
theorem mckayWormaldDSwitching_reverseY4Lower_paperScale_of_factorial_endpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < i.2.1.1)
    (hM₄ :
      (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let C : ℝ := Fintype.card P
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
    let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
      (n * d * (d - 1))
    let B4 : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) *
          (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let A4 : ℕ :=
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
    let M4 : ℕ :=
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1)
    let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let Y4Lower : ℝ :=
      4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
        8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
        4 * (R4 : ℝ) ^ 2
    16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
        16 * ((d : ℝ) - 2) / M2 -
        4 * (B4 : ℝ) / M2 ^ 2 -
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 -
        4 * (R4 : ℝ) ^ 2 / M2 ^ 2 ≤
      Y4Lower / M2 ^ 2 := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℝ := Fintype.card P
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
  let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
    (n * d * (d - 1))
  let B4 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let A4 : ℕ :=
    Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M4 : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let Y4Lower : ℝ :=
    4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
      8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
      4 * (R4 : ℝ) ^ 2
  change 16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      16 * ((d : ℝ) - 2) / M2 -
      4 * (B4 : ℝ) / M2 ^ 2 -
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 -
      4 * (R4 : ℝ) ^ 2 / M2 ^ 2 ≤
    Y4Lower / M2 ^ 2
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hM2sq : 0 < M2 ^ 2 := sq_pos_of_pos hM2
  have hT :
      16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
          16 * ((d : ℝ) - 2) / M2 =
        4 * (T4 : ℝ) / M2 ^ 2 := by
    dsimp [T4, M2, M3]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ i.2.1.1)]
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    field_simp [ne_of_gt hM2]
    ring
  have hcorrection :=
    mckayWormaldDSwitching_reverseY4_factorial_correction_le_of_endpoint
      i hn hd hM₄
  have hcorrection' :
      8 * (A4 : ℝ) / C * (M4 : ℝ) ≤
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
    change 8 * (A4 : ℝ) / C * (M4 : ℝ) ≤
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
        ((d : ℝ) - 2) * ((d : ℝ) - 3) at hcorrection
    exact hcorrection
  have hcorrectionDiv :
      (8 * (A4 : ℝ) / C * (M4 : ℝ)) / M2 ^ 2 ≤
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 :=
    div_le_div_of_nonneg_right hcorrection' hM2sq.le
  calc
    16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
          16 * ((d : ℝ) - 2) / M2 -
          4 * (B4 : ℝ) / M2 ^ 2 -
          1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
              ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 -
          4 * (R4 : ℝ) ^ 2 / M2 ^ 2 ≤
        4 * (T4 : ℝ) / M2 ^ 2 -
          4 * (B4 : ℝ) / M2 ^ 2 -
          (8 * (A4 : ℝ) / C * (M4 : ℝ)) / M2 ^ 2 -
          4 * (R4 : ℝ) ^ 2 / M2 ^ 2 := by
      rw [← hT]
      linarith
    _ = Y4Lower / M2 ^ 2 := by
      dsimp [Y4Lower]
      ring

set_option maxHeartbeats 2400000 in
/-- The explicit `Y₄` correction terms total at most `10¹³ (d² + δ) / M₂`.  This arithmetic is
stated separately from the signed lower bound, which keeps the exact `B₄` and `R₄` terms. -/
theorem mckayWormaldDSwitching_reverseY4_correction_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < i.2.1.1)
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hloop : i.1.1 = 0) :
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let B4 : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) *
          (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let X : ℝ := (d : ℝ) ^ 2 + (i.2.1.1 : ℝ)
    16 * ((d : ℝ) - 2) / M2 +
        4 * (B4 : ℝ) / M2 ^ 2 +
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 +
        4 * (R4 : ℝ) ^ 2 / M2 ^ 2 ≤
      10 ^ 13 * X / M2 := by
  dsimp only
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let B4 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let X : ℝ := (d : ℝ) ^ 2 + (i.2.1.1 : ℝ)
  change 16 * ((d : ℝ) - 2) / M2 +
      4 * (B4 : ℝ) / M2 ^ 2 +
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 +
      4 * (R4 : ℝ) ^ 2 / M2 ^ 2 ≤
    10 ^ 13 * X / M2
  have hdreal : (4 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd
  have hk : 0 ≤ ((i.2.1.1 - 1 : ℕ) : ℝ) := by positivity
  have hk_le : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤
      (i.2.1.1 : ℝ) := by
    exact_mod_cast (Nat.sub_le i.2.1.1 1)
  have hX : (d : ℝ) ^ 2 ≤ X := by
    dsimp [X]
    nlinarith [show 0 ≤ (i.2.1.1 : ℝ) by positivity]
  have hdeltaR : 0 ≤ (i.2.1.1 : ℝ) := by positivity
  have hdelta_le_X : (i.2.1.1 : ℝ) ≤ X := by
    dsimp [X]
    nlinarith [sq_nonneg (d : ℝ)]
  have hk_le_X : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ X :=
    hk_le.trans hdelta_le_X
  have hkn : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := hdeltaN
  have hksq_nX : ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 ≤
      (n : ℝ) * X := by
    have hmul := mul_le_mul_of_nonneg_right hkn hk
    have hmulX := mul_le_mul_of_nonneg_left hk_le_X
      (by positivity : 0 ≤ (n : ℝ))
    calc
      ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 =
          ((i.2.1.1 - 1 : ℕ) : ℝ) *
            ((i.2.1.1 - 1 : ℕ) : ℝ) := by ring
      _ ≤ (n : ℝ) * ((i.2.1.1 - 1 : ℕ) : ℝ) := hmul
      _ ≤ (n : ℝ) * X := hmulX
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega))
  have hM2sq : 0 < M2 ^ 2 := sq_pos_of_pos hM2
  have hdm1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hdm2 : 0 ≤ (d : ℝ) - 2 := by linarith
  have hdm3 : 0 ≤ (d : ℝ) - 3 := by linarith
  have hM2eq : M2 = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    dsimp [M2]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    ring
  have hB4eq : (B4 : ℝ) = M2 *
      ((d : ℝ) * ((d : ℝ) - 1) + 8 * (d : ℝ) ^ 2 +
        8 * ((i.2.1.1 - 1 : ℕ) : ℝ)) := by
    dsimp [B4, M2]
    rw [hloop]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    ring
  have hdd : (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by
    nlinarith [hdreal]
  have hBinner :
      (d : ℝ) * ((d : ℝ) - 1) + 8 * (d : ℝ) ^ 2 +
          8 * ((i.2.1.1 - 1 : ℕ) : ℝ) ≤
        9 * X := by
    nlinarith [hdd, hk_le, hdeltaR]
  have hB4 : (B4 : ℝ) ≤ 9 * X * M2 := by
    rw [hB4eq]
    have hmul := mul_le_mul_of_nonneg_left hBinner hM2.le
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hB4X : 4 * (B4 : ℝ) ≤ 36 * X * M2 := by
    have hBX : (B4 : ℝ) ≤ 9 * X * M2 := hB4
    have hmul := mul_le_mul_of_nonneg_left hBX
      (by norm_num : (0 : ℝ) ≤ 4)
    calc
      4 * (B4 : ℝ) ≤ 4 * (9 * X * M2) := hmul
      _ = 36 * X * M2 := by ring
  have hquadTerm : ∀ a : ℝ, 0 ≤ a →
      a ≤ ((d : ℝ) - 1) ^ 2 →
      ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 * a ≤ X * M2 := by
    intro a ha ha_le
    calc
      ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 * a ≤
          ((n : ℝ) * X) * a :=
        mul_le_mul_of_nonneg_right hksq_nX ha
      _ ≤ ((n : ℝ) * X) * ((d : ℝ) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left ha_le (by positivity)
      _ ≤ X * M2 := by
        rw [hM2eq]
        calc
          ((n : ℝ) * X) * ((d : ℝ) - 1) ^ 2 =
              ((n : ℝ) * X) * ((d : ℝ) - 1) * ((d : ℝ) - 1) := by ring
          _ ≤ ((n : ℝ) * X) * ((d : ℝ) - 1) * (d : ℝ) := by
            exact mul_le_mul_of_nonneg_left
              (show (d : ℝ) - 1 ≤ (d : ℝ) by linarith)
              (by positivity)
          _ = X * ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by ring
  have hdm23 : 0 ≤ ((d : ℝ) - 2) * ((d : ℝ) - 3) :=
    mul_nonneg hdm2 hdm3
  have hdm23_le : ((d : ℝ) - 2) * ((d : ℝ) - 3) ≤
      ((d : ℝ) - 1) ^ 2 := by
    nlinarith [hdreal]
  have hfactorial :
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) ≤
        1536 * X * M2 := by
    have hprod := hquadTerm
      (((d : ℝ) - 2) * ((d : ℝ) - 3)) hdm23 hdm23_le
    calc
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d : ℝ) - 2) * ((d : ℝ) - 3) ≤
          1536 * (X * M2) := by
        calc
          1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
                ((d : ℝ) - 2) * ((d : ℝ) - 3) =
              1536 * (((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
                (((d : ℝ) - 2) * ((d : ℝ) - 3))) := by ring
          _ ≤ 1536 * (X * M2) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 1536 * X * M2 := by ring
  have hR4eq : (R4 : ℝ) =
      4 * ((i.2.1.1 - 1 : ℕ) : ℝ) * ((d : ℝ) - 2) := by
    dsimp [R4]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ i.2.1.1)]
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    ring
  have hdm2sq : ((d : ℝ) - 2) ^ 2 ≤ ((d : ℝ) - 1) ^ 2 := by
    nlinarith [hdreal]
  have hR4 : 4 * (R4 : ℝ) ^ 2 ≤ 64 * X * M2 := by
    rw [hR4eq]
    have hRprod := hquadTerm (((d : ℝ) - 2) ^ 2)
      (sq_nonneg ((d : ℝ) - 2)) hdm2sq
    calc
      4 * (4 * ((i.2.1.1 - 1 : ℕ) : ℝ) * ((d : ℝ) - 2)) ^ 2 ≤
          64 * (X * M2) := by
        calc
          4 * (4 * ((i.2.1.1 - 1 : ℕ) : ℝ) * ((d : ℝ) - 2)) ^ 2 =
              64 * (((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
                ((d : ℝ) - 2) ^ 2) := by ring
          _ ≤ 64 * (X * M2) :=
            mul_le_mul_of_nonneg_left hRprod (by norm_num)
      _ = 64 * X * M2 := by ring
  have hfirst : 16 * ((d : ℝ) - 2) * M2 ≤
      16 * X * M2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (show (d : ℝ) - 2 ≤ X by nlinarith [hX, hdreal])
        (by norm_num)) hM2.le
  have hnum :
      16 * ((d : ℝ) - 2) * M2 + 4 * (B4 : ℝ) +
          1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d : ℝ) - 2) * ((d : ℝ) - 3) +
          4 * (R4 : ℝ) ^ 2 ≤
        10 ^ 13 * X * M2 := by
    have hsum := add_le_add (add_le_add hfirst hB4X)
      (add_le_add hfactorial hR4)
    have hnonneg : 0 ≤ X * M2 := mul_nonneg (by positivity) hM2.le
    nlinarith [hsum, hnonneg]
  have hdiv :
      (16 * ((d : ℝ) - 2) * M2 + 4 * (B4 : ℝ) +
          1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d : ℝ) - 2) * ((d : ℝ) - 3) +
          4 * (R4 : ℝ) ^ 2) / M2 ^ 2 ≤
        (10 ^ 13 * X * M2) / M2 ^ 2 :=
    div_le_div_of_nonneg_right hnum hM2sq.le
  calc
    16 * ((d : ℝ) - 2) / M2 +
          4 * (B4 : ℝ) / M2 ^ 2 +
          1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
              ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 +
          4 * (R4 : ℝ) ^ 2 / M2 ^ 2 =
        (16 * ((d : ℝ) - 2) * M2 + 4 * (B4 : ℝ) +
          1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d : ℝ) - 2) * ((d : ℝ) - 3) +
          4 * (R4 : ℝ) ^ 2) / M2 ^ 2 := by
      field_simp [ne_of_gt hM2]
    _ ≤ (10 ^ 13 * X * M2) / M2 ^ 2 := hdiv
    _ = 10 ^ 13 * X / M2 := by
      field_simp [ne_of_gt hM2]

set_option maxHeartbeats 2400000 in
/-- The lower bound `Y4Lower / M₂² ≥ 16 δ M₃ / M₂² - 10¹³ (d² + δ) / M₂` for the signed `Y₄`
polynomial. -/
theorem mckayWormaldDSwitching_reverseY4Lower_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 4 ≤ d) (hdelta : 0 < i.2.1.1)
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hloop : i.1.1 = 0)
    (hM₄ :
      (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let C : ℝ := Fintype.card P
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
    let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
      (n * d * (d - 1))
    let B4 : ℕ :=
      n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        2 * (2 * i.1.1) * (d * (d - 1)) *
          (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        8 * (i.2.1.1 - 1) * (n * d * (d - 1))
    let A4 : ℕ :=
      Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
    let M4 : ℕ :=
      ∑ D : SimpleGraph (Fin n),
        Fintype.card (mckayWormaldDoubleLinkFiber
          (mckayWormaldClassIndexDoublePred i) D) *
          ∑ v : Fin n, D.degree v * (D.degree v - 1)
    let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
    let Y4Lower : ℝ :=
      4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
        8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
        4 * (R4 : ℝ) ^ 2
    16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
        10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
      Y4Lower / M2 ^ 2 := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let C : ℝ := Fintype.card P
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
  let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
    (n * d * (d - 1))
  let B4 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let A4 : ℕ :=
    Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M4 : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let Y4Lower : ℝ :=
    4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
      8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
      4 * (R4 : ℝ) ^ 2
  change 16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
    Y4Lower / M2 ^ 2
  have hY4 :=
    mckayWormaldDSwitching_reverseY4Lower_paperScale_of_factorial_endpoint
      i hn hd hdelta hM₄
  change 16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      16 * ((d : ℝ) - 2) / M2 -
      4 * (B4 : ℝ) / M2 ^ 2 -
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 -
      4 * (R4 : ℝ) ^ 2 / M2 ^ 2 ≤
    Y4Lower / M2 ^ 2 at hY4
  have hcorrection :=
    mckayWormaldDSwitching_reverseY4_correction_paperScale
      i hn hd hdelta hdeltaN hloop
  change 16 * ((d : ℝ) - 2) / M2 +
      4 * (B4 : ℝ) / M2 ^ 2 +
      1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d : ℝ) - 2) * ((d : ℝ) - 3) / M2 ^ 2 +
      4 * (R4 : ℝ) ^ 2 / M2 ^ 2 ≤
    10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 at hcorrection
  linarith

set_option maxHeartbeats 2400000 in
/-- The finite lower bound for the class average of `|Y₂ ∪ Y₃ ∪ Y₄|` in Lemma 4.4, normalized by
`C M₂²`: the main terms `M₃² / (M M₂²) + 2 M₂² / M³ + 16 δ M₃ / M₂²` minus errors of order
`(d² + δ) / M₂`.  The hypothesis `hM₄` bounds the factorial moment `M₄ / C`. -/
theorem mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale_with_y4
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hdelta : 0 < i.2.1.1)
    (hscaleRaw : d ^ 2 ≤ n)
    (hscaleClean :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hscaleY23 :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hM₄ :
      (∑ D : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDoubleLinkFiber
            (mckayWormaldClassIndexDoublePred i) D) *
            ∑ v : Fin n, D.degree v * (D.degree v - 1) : ℕ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) - 2) * ((d : ℝ) - 3)) /
          ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) ^ 2) :
    let P := mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i)
    let R := mckayWormaldDSwitchingReverseInitialChoice n d
    let C : ℝ := Fintype.card P
    let M : ℝ := (n * d : ℕ)
    let M2 : ℝ := (n * d * (d - 1) : ℕ)
    let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
    let U : ℝ :=
      ((∑ q : P, Fintype.card {z : R //
        mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
          mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
    let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    let E3 : ℝ :=
      2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
    M3 ^ 2 / (M * M2 ^ 2) - E2 +
        (2 * M2 ^ 2 / M ^ 3 - E3) +
        16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
        10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
        10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
      U / (C * M2 ^ 2) := by
  dsimp only
  let P := mckayWormaldConfigurationClass
    (mckayWormaldClassIndexDoublePred i)
  let R := mckayWormaldDSwitchingReverseInitialChoice n d
  let C : ℝ := Fintype.card P
  let M : ℝ := (n * d : ℕ)
  let M2 : ℝ := (n * d * (d - 1) : ℕ)
  let M3 : ℝ := (n * d * (d - 1) * (d - 2) : ℕ)
  let U : ℝ :=
    ((∑ q : P, Fintype.card {z : R //
      mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
        mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
  let E2 : ℝ := 16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let E3 : ℝ :=
    2000000000026 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
  let T4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2) *
    (n * d * (d - 1))
  let B4 : ℕ :=
    n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (i.2.1.1 - 1) * (n * d * (d - 1))
  let A4 : ℕ :=
    Fintype.card (mckayWormaldDSwitchingOrderedSameCellPair n d)
  let M4 : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  let R4 : ℕ := 4 * (i.2.1.1 - 1) * (d - 2)
  let Y4Lower : ℝ :=
    4 * (T4 : ℝ) - 4 * (B4 : ℝ) -
      8 * ((A4 : ℝ) / C) * (M4 : ℝ) -
      4 * (R4 : ℝ) ^ 2
  change M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) +
      16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
    U / (C * M2 ^ 2)
  have hbase :=
    mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale
      i hn hn2 hd hparity hdelta hscaleRaw hscaleClean hscaleY23
      hquad hdeltaN hBscale hloop htriple hpred
  change M3 ^ 2 / (M * M2 ^ 2) - E2 +
      (2 * M2 ^ 2 / M ^ 3 - E3) + Y4Lower / M2 ^ 2 -
      2 * 10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      16 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
    U / (C * M2 ^ 2) at hbase
  have hY4 :=
    mckayWormaldDSwitching_reverseY4Lower_paperScale
      i hn hd hdelta hdeltaN hloop hM₄
  change 16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
      10 ^ 13 * ((d : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
    Y4Lower / M2 ^ 2 at hY4
  linarith

set_option maxHeartbeats 2400000 in
/-- The lower bound of `mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale_with_y4`
holds for all large `n` and every class index with no loops, no triple links and
`0 < δ ≤ mckayWormaldN2 n (d n)`, when `d(n) ≥ 4`, `n d(n)` is even and `d(n) = o(√n)`.  The
moment hypothesis `hM₄` is discharged from the factorial correction bound. -/
theorem mckayWormaldSelectors_eventually_reverseY234_classAggregate_ge_paperScale_with_y4
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        0 < (i.2.1.1 : ℕ) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        let P := mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)
        let R := mckayWormaldDSwitchingReverseInitialChoice n (d n)
        let C : ℝ := Fintype.card P
        let M : ℝ := (n * d n : ℕ)
        let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
        let M3 : ℝ := (n * d n * (d n - 1) * (d n - 2) : ℕ)
        let U : ℝ :=
          ((∑ q : P, Fintype.card {z : R //
            mckayWormaldDSwitchingReverseY2 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY3 q.1.1 z ∨
              mckayWormaldDSwitchingReverseY4 q.1.1 z}) : ℕ)
        let E2 : ℝ := 16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
        let E3 : ℝ :=
          2000000000026 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2
        M3 ^ 2 / (M * M2 ^ 2) - E2 +
            (2 * M2 ^ 2 / M ^ 3 - E3) +
            16 * (i.2.1.1 : ℝ) * M3 / M2 ^ 2 -
            10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            2 * 10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            16 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 -
            10 ^ 13 * ((d n : ℝ) ^ 2 + (i.2.1.1 : ℝ)) / M2 ≤
          U / (C * M2 ^ 2) := by
  have hside :=
    mckayWormaldSelectors_eventually_reverseY3_regularEndpoint_sideConditions
      d hd hpar hdegree
  have hfactor :=
    mckayWormaldSelectors_eventually_reverseY4_factorial_correction_le
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [hside, hfactor, hrect, hd, hpar] with
    n hside hfactor hrect hdn hparn
  rcases hside with ⟨hn2, hquad, hBscale, hscaleAll⟩
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hpos hiell hit
  have hscaleY23 := (hscaleAll i hi).1
  have hdeltaR := (hscaleAll i hi).2
  have hscaleClean :
      512 * (i.2.1.1 - 1) +
          4096 * (d n * (d n + (d n + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d n) / 2) := by
    omega
  have hscaleRawR : (d n : ℝ) ^ 2 ≤ (n : ℝ) := by
    nlinarith [hquad]
  have hscaleRaw : d n ^ 2 ≤ n := by
    exact_mod_cast hscaleRawR
  have hdeltaNat : i.2.1.1 ≤ n := by
    exact_mod_cast hdeltaR
  have hdeltaNnat : i.2.1.1 - 1 ≤ n := by
    exact (Nat.sub_le i.2.1.1 1).trans hdeltaNat
  have hdeltaN : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hdeltaNnat
  have hclassFixed :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0
            (i.2.1.1 - 1) 0)) := by
    exact hclasses 0 (by omega) (i.2.1.1 - 1) (by omega) 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0
          (i.2.1.1 - 1) 0 =
        mckayWormaldClassIndexDoublePred i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex,
        mckayWormaldClassIndexDoublePred, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred,
          Nat.min_eq_left
            (show i.2.1.1 - 1 ≤ mckayWormaldN2 n (d n) by omega)]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex,
          mckayWormaldClassIndexDoublePred, hit]
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    rw [← hindex]
    exact hclassFixed
  have hfactorI := hfactor i hi hiell hit
  dsimp only at hfactorI
  let C : ℝ := Fintype.card
    (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i))
  let M2 : ℝ := (n * d n * (d n - 1) : ℕ)
  let M4 : ℕ :=
    ∑ D : SimpleGraph (Fin n),
      Fintype.card (mckayWormaldDoubleLinkFiber
        (mckayWormaldClassIndexDoublePred i) D) *
        ∑ v : Fin n, D.degree v * (D.degree v - 1)
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hpred
  have hM2 : 0 < M2 := by
    dsimp [M2]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega : 0 < n)
      (by omega : 0 < d n)) (by omega : 0 < d n - 1))
  have hfactorC :
      8 * (M2 / C) * (M4 : ℝ) ≤
        1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((d n : ℝ) - 2) * ((d n : ℝ) - 3) := by
    rw [mckayWormaldDSwitchingOrderedSameCellPair_card] at hfactorI
    simpa only [C, M2, M4]
      using hfactorI
  have hM₄ :
      (M4 : ℝ) / C ≤
        192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
            ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by
    have hscaled :
        (M4 : ℝ) / C ≤
          (1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) / (8 * M2) := by
      apply (le_div_iff₀ (by positivity : 0 < (8 : ℝ) * M2)).2
      have hleft :
          ((M4 : ℝ) / C) * (8 * M2) =
            8 * (M2 / C) * (M4 : ℝ) := by
        field_simp [ne_of_gt hC]
      rw [hleft]
      exact hfactorC
    calc
      (M4 : ℝ) / C ≤
          (1536 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
            ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) / (8 * M2) := hscaled
      _ = 192 * ((i.2.1.1 - 1 : ℕ) : ℝ) ^ 2 *
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
            ((d n : ℝ) - 2) * ((d n : ℝ) - 3)) /
          ((n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)) ^ 2 := by
        have hM2eq : M2 =
            (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
          dsimp [M2]
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ d n)]
          ring
        rw [hM2eq]
        have hprod : (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) ≠ 0 := by
          rw [← hM2eq]
          exact ne_of_gt hM2
        field_simp [hprod]
        ring
  exact mckayWormaldDSwitching_reverseY234_classAggregate_ge_paperScale_with_y4
    i (by omega) hn2 hdn hparn hpos hscaleRaw hscaleClean hscaleY23
    hquad hdeltaN hBscale hiell hit hpred hM₄

end
end
end Games.FeigeKilian
