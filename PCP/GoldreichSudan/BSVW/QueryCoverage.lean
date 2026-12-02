import PCP.GoldreichSudan.BSVW.AugmentedTester
import PCP.GoldreichSudan.Lemma56.SameWitness.BinaryTuple

/-!
# Query distribution of the augmented BSVW tester

The two-query augmented low-degree tester `bsvwAugmentedTester` of Ben-Sasson, Sudan, Vadhan and
Wigderson (BSVW03) does not query each coordinate with the same probability: its second query is
either a second pseudorandom line or the line through the origin, and at the zero point it repeats
the first pseudorandom line. This file proves the two-sided aggregate bounds on the query
distribution that the quantitative form of Goldreich–Sudan Proposition 5.3 needs
(`bsvwAugmentedTester_aggregate_query_coverage`, `bsvwAugmentedTester_aggregate_query_regularity`),
counting the repeated query at zero with its multiplicity.

The last part decodes a received word of the augmented code: it is close, separately on the
line coordinates and on the origin-line coordinates, to the word of one polynomial of total degree
at most `d` (`exists_bsvwAugmentedFSWord_categorywise_close`).
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open scoped BigOperators
open DHK.HadLintest

variable {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Y] [Nonempty Y]
variable {n : ℕ}

/-- The first query line is uniformly distributed on the set of pseudorandom lines. The proof uses
the bijection `(line, parameter) ↔ (point, direction)` of `PCP.BGHSV04.canonicalLineChartEquiv`. -/
theorem bsvwCanonicalLine_firstQuery_avg_eq
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ) :
    Probability.avg (fun R : CanonicalLineLineRand F Y n =>
      f (CanonicalLineLineRand.line₁ direction pivot hdir R)) = Probability.avg f := by
  let _ : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :=
    ⟨PCP.BGHSV04.canonicalLineThrough direction pivot hdir 0 (Classical.choice inferInstance)⟩
  calc
    _ = Probability.avg (fun xy : (Fin (n + 1) → F) × Y =>
        f (PCP.BGHSV04.canonicalLineThrough direction pivot hdir xy.1 xy.2)) := by
      have h := Probability.avg_prod_eq_avg_avg
        (fun xy : (Fin (n + 1) → F) × Y => fun _z : Y =>
          f (PCP.BGHSV04.canonicalLineThrough direction pivot hdir xy.1 xy.2))
      simpa [CanonicalLineLineRand.line₁, CanonicalLineLineRand.point,
        CanonicalLineLineRand.direction₁, Probability.avg_const] using h
    _ = Probability.avg
        (fun p : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × F => f p.1) := by
      have h := Probability.avg_equiv
        (PCP.BGHSV04.canonicalLineChartEquiv direction pivot hdir).symm
        (fun p : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot × F => f p.1)
      simpa [PCP.BGHSV04.canonicalLineChartEquiv] using h
    _ = Probability.avg f := by
      have h := Probability.avg_prod_eq_avg_avg
        (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          fun _t : F => f line)
      simpa [Probability.avg_const] using h

/-- The second query line of the line-pair test is also uniformly distributed on the set of
pseudorandom lines. -/
theorem bsvwCanonicalLine_secondQuery_avg_eq
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ) :
    Probability.avg (fun R : CanonicalLineLineRand F Y n =>
      f (CanonicalLineLineRand.line₂ direction pivot hdir R)) = Probability.avg f := by
  let swapDirections : CanonicalLineLineRand F Y n ≃ CanonicalLineLineRand F Y n :=
    { toFun := fun R => ((R.1.1, R.2), R.1.2)
      invFun := fun R => ((R.1.1, R.2), R.1.2)
      left_inv := by rintro ⟨⟨x, y₁⟩, y₂⟩; rfl
      right_inv := by rintro ⟨⟨x, y₁⟩, y₂⟩; rfl }
  have hswap :
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        f (CanonicalLineLineRand.line₁ direction pivot hdir R)) =
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        f (CanonicalLineLineRand.line₂ direction pivot hdir R)) := by
    have h := Probability.avg_equiv swapDirections
      (fun R : CanonicalLineLineRand F Y n =>
        f (CanonicalLineLineRand.line₂ direction pivot hdir R))
    simpa [swapDirections, CanonicalLineLineRand.line₁, CanonicalLineLineRand.line₂,
      CanonicalLineLineRand.point, CanonicalLineLineRand.direction₁,
      CanonicalLineLineRand.direction₂] using h
  rw [← hswap]
  exact bsvwCanonicalLine_firstQuery_avg_eq direction pivot hdir f

set_option maxHeartbeats 1000000 in
/-- For a nonnegative `f` on normalized directions, half the average of `f` is at most the average
over a uniform point `x` of `f` at the normalized direction of `x` (and `0` at `x = 0`). Nonzero
points correspond to pairs `(direction, nonzero scalar)`, and the zero point carries weight
`1/|F|^(n+1)`. -/
theorem bsvwProjectiveOrigin_point_avg_ge_half
    (f : CoordinateDirection F (n + 1) → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (1 / 2 : ℝ) * Probability.avg f ≤
      Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        match coordinateSectionEncode R.point with
        | none => 0
        | some du => f du.1) := by
  classical
  let _ : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let g : Option (CoordinateDirection F (n + 1) × Fˣ) → ℝ
    | none => 0
    | some du => f du.1
  have hprod :
      Probability.avg (fun du : CoordinateDirection F (n + 1) × Fˣ => f du.1) =
        Probability.avg f := by
    have h := Probability.avg_prod_eq_avg_avg
      (fun d : CoordinateDirection F (n + 1) => fun _u : Fˣ => f d)
    simpa [Probability.avg_const] using h
  have hoption : (1 / 2 : ℝ) * Probability.avg f ≤ Probability.avg g := by
    rw [← hprod]
    unfold Probability.avg
    rw [Fintype.sum_option, Fintype.card_option]
    simp only [zero_add, Nat.cast_add, Nat.cast_one]
    let S : ℝ := ∑ du : CoordinateDirection F (n + 1) × Fˣ, f du.1
    let N : ℝ := Fintype.card (CoordinateDirection F (n + 1) × Fˣ)
    have hS : 0 ≤ S := Finset.sum_nonneg fun du _ => hf du.1
    have hN : 0 < N := by
      dsimp [N]
      exact_mod_cast Fintype.card_pos
    have hNone : 1 ≤ N := by
      dsimp [N]
      exact_mod_cast (Fintype.card_pos :
        0 < Fintype.card (CoordinateDirection F (n + 1) × Fˣ))
    change (1 / 2 : ℝ) * (S / N) ≤ S / (N + 1)
    rw [show (1 / 2 : ℝ) * (S / N) = S / (2 * N) by ring]
    exact div_le_div_of_nonneg_left hS (by linarith) (by linarith)
  have hchart :
      Probability.avg (fun x : Fin (n + 1) → F =>
        match coordinateSectionEncode x with
        | none => 0
        | some du => f du.1) = Probability.avg g := by
    have h := Probability.avg_equiv
      (coordinateSectionEquiv (F := F) (m := n + 1)) g
    simpa [g, coordinateSectionEquiv] using h
  rw [← hchart] at hoption
  let hpoint : (Fin (n + 1) → F) → ℝ := fun x =>
    match coordinateSectionEncode x with
    | none => 0
    | some du => f du.1
  have h1 : Probability.avg (fun R : CanonicalLineLineRand F Y n => hpoint R.point) =
      Probability.avg (fun xy : (Fin (n + 1) → F) × Y => hpoint xy.1) := by
    have h := Probability.avg_prod_eq_avg_avg
      (fun xy : (Fin (n + 1) → F) × Y => fun _z : Y => hpoint xy.1)
    simpa [CanonicalLineLineRand.point, Probability.avg_const] using h
  have h2 : Probability.avg (fun xy : (Fin (n + 1) → F) × Y => hpoint xy.1) =
      Probability.avg hpoint := by
    have h := Probability.avg_prod_eq_avg_avg
      (fun x : (Fin (n + 1) → F) => fun _y : Y => hpoint x)
    simpa [Probability.avg_const] using h
  calc
    _ ≤ Probability.avg hpoint := by simpa [hpoint] using hoption
    _ = _ := by rw [← h2, ← h1]

set_option maxHeartbeats 1000000 in
/-- The reverse bound: for a nonnegative `f` on normalized directions, the average over a uniform
point of `f` at its normalized direction (with `0` at the zero point) is at most the average of
`f`. -/
theorem bsvwProjectiveOrigin_point_avg_le
    (f : CoordinateDirection F (n + 1) → ℝ) (hf : ∀ d, 0 ≤ f d) :
    Probability.avg (fun R : CanonicalLineLineRand F Y n =>
        match coordinateSectionEncode R.point with
        | none => 0
        | some du => f du.1) ≤ Probability.avg f := by
  classical
  let _ : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let g : Option (CoordinateDirection F (n + 1) × Fˣ) → ℝ
    | none => 0
    | some du => f du.1
  have hprod :
      Probability.avg (fun du : CoordinateDirection F (n + 1) × Fˣ => f du.1) =
        Probability.avg f := by
    have h := Probability.avg_prod_eq_avg_avg
      (fun d : CoordinateDirection F (n + 1) => fun _u : Fˣ => f d)
    simpa [Probability.avg_const] using h
  have hoption : Probability.avg g ≤ Probability.avg f := by
    rw [← hprod]
    unfold Probability.avg
    rw [Fintype.sum_option, Fintype.card_option]
    simp only [zero_add, Nat.cast_add, Nat.cast_one]
    let S : ℝ := ∑ du : CoordinateDirection F (n + 1) × Fˣ, f du.1
    let N : ℝ := Fintype.card (CoordinateDirection F (n + 1) × Fˣ)
    have hS : 0 ≤ S := Finset.sum_nonneg fun du _ => hf du.1
    have hN : 0 < N := by
      dsimp [N]
      exact_mod_cast Fintype.card_pos
    change S / (N + 1) ≤ S / N
    exact div_le_div_of_nonneg_left hS hN (by linarith)
  have hchart :
      Probability.avg (fun x : Fin (n + 1) → F =>
        match coordinateSectionEncode x with
        | none => 0
        | some du => f du.1) = Probability.avg g := by
    have h := Probability.avg_equiv
      (coordinateSectionEquiv (F := F) (m := n + 1)) g
    simpa [g, coordinateSectionEquiv] using h
  let hpoint : (Fin (n + 1) → F) → ℝ := fun x =>
    match coordinateSectionEncode x with
    | none => 0
    | some du => f du.1
  have h1 : Probability.avg (fun R : CanonicalLineLineRand F Y n => hpoint R.point) =
      Probability.avg (fun xy : (Fin (n + 1) → F) × Y => hpoint xy.1) := by
    have h := Probability.avg_prod_eq_avg_avg
      (fun xy : (Fin (n + 1) → F) × Y => fun _z : Y => hpoint xy.1)
    simpa [CanonicalLineLineRand.point, Probability.avg_const] using h
  have h2 : Probability.avg (fun xy : (Fin (n + 1) → F) × Y => hpoint xy.1) =
      Probability.avg hpoint := by
    have h := Probability.avg_prod_eq_avg_avg
      (fun x : (Fin (n + 1) → F) => fun _y : Y => hpoint x)
    simpa [Probability.avg_const] using h
  calc
    _ = Probability.avg hpoint := by rw [← h2, ← h1]
    _ = Probability.avg g := by simpa [hpoint] using hchart
    _ ≤ Probability.avg f := hoption

set_option maxHeartbeats 1000000 in
/-- For nonnegative `f` on the augmented coordinate set, the average of `f` is at most `4` times
the expected sum of `f` over the two queries of the tester. The first query covers the
pseudorandom lines uniformly; on the origin-line test the second query covers at least a quarter of
the origin-line average. -/
theorem bsvwAugmentedTester_aggregate_query_coverage
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Probability.avg f ≤ 4 * Probability.avg (fun omega : BSVWAugmentedRand F Y n =>
      f ((bsvwAugmentedTester d direction pivot hdir).query omega 0) +
      f ((bsvwAugmentedTester d direction pivot hdir).query omega 1)) := by
  classical
  let _ : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let _ : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :=
    ⟨PCP.BGHSV04.canonicalLineThrough direction pivot hdir 0 (Classical.choice inferInstance)⟩
  let idx := bsvwAugmentedIdx F Y n pivot
  let fLine : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => f (idx (Sum.inl line))
  let fOrigin : CoordinateDirection F (n + 1) → ℝ :=
    fun dir => f (idx (Sum.inr dir))
  let q0 : BSVWAugmentedRand F Y n → ℝ := fun omega =>
    f ((bsvwAugmentedTester d direction pivot hdir).query omega 0)
  let q1 : BSVWAugmentedRand F Y n → ℝ := fun omega =>
    f ((bsvwAugmentedTester d direction pivot hdir).query omega 1)
  have hq0point (omega : BSVWAugmentedRand F Y n) :
      q0 omega = fLine (CanonicalLineLineRand.line₁ direction pivot hdir omega.2) := by
    rcases omega with ⟨branch, R⟩
    cases branch <;> rfl
  have hq0 : Probability.avg q0 = Probability.avg fLine := by
    calc
      _ = Probability.avg (fun R : CanonicalLineLineRand F Y n =>
          fLine (CanonicalLineLineRand.line₁ direction pivot hdir R)) := by
        rw [show q0 = fun omega =>
          fLine (CanonicalLineLineRand.line₁ direction pivot hdir omega.2) by
            funext omega
            exact hq0point omega]
        have h := Probability.avg_prod_eq_avg_avg
          (fun _branch : Bool => fun R : CanonicalLineLineRand F Y n =>
            fLine (CanonicalLineLineRand.line₁ direction pivot hdir R))
        simpa [Probability.avg_const] using h
      _ = _ := bsvwCanonicalLine_firstQuery_avg_eq direction pivot hdir fLine
  let originAt : CanonicalLineLineRand F Y n → ℝ := fun R =>
    match coordinateSectionEncode R.point with
    | none => 0
    | some du => fOrigin du.1
  have horiginAt :
      (1 / 2 : ℝ) * Probability.avg fOrigin ≤ Probability.avg originAt := by
    simpa [originAt] using bsvwProjectiveOrigin_point_avg_ge_half (Y := Y) fOrigin
      (fun dir => hf (idx (Sum.inr dir)))
  have hfalse (R : CanonicalLineLineRand F Y n) :
      originAt R ≤ q1 (false, R) := by
    cases henc : coordinateSectionEncode R.point with
    | none =>
        simp [originAt, henc]
        exact hf _
    | some du =>
        simp [originAt, q1, fOrigin, idx, bsvwAugmentedTester,
          bsvwOriginQueryCarrier, henc]
  have hfalseAvg : Probability.avg originAt ≤
      Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (false, R)) :=
    Probability.avg_le_avg hfalse
  have hq1split :
      Probability.avg q1 =
        (1 / 2 : ℝ) * Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (false, R)) +
        (1 / 2 : ℝ) * Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (true, R)) := by
    calc
      _ = Probability.avg (fun branch : Bool =>
          Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (branch, R))) := by
        simpa using Probability.avg_prod_eq_avg_avg
          (fun branch : Bool => fun R : CanonicalLineLineRand F Y n => q1 (branch, R))
      _ = _ := by
        unfold Probability.avg
        rw [Fintype.sum_bool]
        norm_num [Fintype.card_bool]
        ring
  have hq1true : 0 ≤
      Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (true, R)) :=
    Probability.avg_nonneg (fun _R => hf _)
  have hq1origin : (1 / 4 : ℝ) * Probability.avg fOrigin ≤ Probability.avg q1 := by
    rw [hq1split]
    nlinarith [horiginAt, hfalseAvg]
  have hcarrier :
      Probability.avg (fun i : BSVWAugmentedCarrier F Y n pivot => f (idx i)) ≤
        Probability.avg fLine + Probability.avg fOrigin := by
    apply avg_sum_le_of_avg_le
    · dsimp [fLine, idx]
      have hO : 0 ≤ Probability.avg fOrigin := Probability.avg_nonneg (fun _dir => hf _)
      linarith
    · dsimp [fOrigin, idx]
      have hL : 0 ≤ Probability.avg fLine := Probability.avg_nonneg (fun _line => hf _)
      linarith
  have hreindex :
      Probability.avg (fun i : BSVWAugmentedCarrier F Y n pivot => f (idx i)) = Probability.avg f := by
    exact Probability.avg_equiv idx f
  have hquery :
      Probability.avg fLine + (1 / 4 : ℝ) * Probability.avg fOrigin ≤
        Probability.avg (fun omega : BSVWAugmentedRand F Y n => q0 omega + q1 omega) := by
    rw [Probability.avg_add, hq0]
    linarith
  rw [← hreindex]
  calc
    _ ≤ Probability.avg fLine + Probability.avg fOrigin := hcarrier
    _ ≤ 4 * (Probability.avg fLine + (1 / 4 : ℝ) * Probability.avg fOrigin) := by
      have hL : 0 ≤ Probability.avg fLine := Probability.avg_nonneg (fun _line => hf _)
      linarith
    _ ≤ 4 * Probability.avg (fun omega : BSVWAugmentedRand F Y n =>
        q0 omega + q1 omega) := by linarith
    _ = _ := rfl

set_option maxHeartbeats 1000000 in
/-- For nonnegative `f`, the expected sum of `f` over the two queries is at most twice the average
of `f` on the pseudorandom lines plus its average on the origin lines. The repeated line query at
the zero point is bounded using the uniform first query. -/
theorem bsvwAugmentedTester_aggregate_query_regularity
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (f : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Probability.avg (fun omega : BSVWAugmentedRand F Y n =>
        f ((bsvwAugmentedTester d direction pivot hdir).query omega 0) +
        f ((bsvwAugmentedTester d direction pivot hdir).query omega 1)) ≤
      2 * Probability.avg (fun line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot =>
          f (bsvwAugmentedIdx F Y n pivot (Sum.inl line))) +
        Probability.avg (fun dir : CoordinateDirection F (n + 1) =>
          f (bsvwAugmentedIdx F Y n pivot (Sum.inr dir))) := by
  classical
  let _ : Nonempty (CoordinateDirection F (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  let _ : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) :=
    ⟨PCP.BGHSV04.canonicalLineThrough direction pivot hdir 0 (Classical.choice inferInstance)⟩
  let idx := bsvwAugmentedIdx F Y n pivot
  let fLine : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot → ℝ :=
    fun line => f (idx (Sum.inl line))
  let fOrigin : CoordinateDirection F (n + 1) → ℝ :=
    fun dir => f (idx (Sum.inr dir))
  let q0 : BSVWAugmentedRand F Y n → ℝ := fun omega =>
    f ((bsvwAugmentedTester d direction pivot hdir).query omega 0)
  let q1 : BSVWAugmentedRand F Y n → ℝ := fun omega =>
    f ((bsvwAugmentedTester d direction pivot hdir).query omega 1)
  have hq0point (omega : BSVWAugmentedRand F Y n) :
      q0 omega = fLine (CanonicalLineLineRand.line₁ direction pivot hdir omega.2) := by
    rcases omega with ⟨branch, R⟩
    cases branch <;> rfl
  have hq0 : Probability.avg q0 = Probability.avg fLine := by
    calc
      _ = Probability.avg (fun R : CanonicalLineLineRand F Y n =>
          fLine (CanonicalLineLineRand.line₁ direction pivot hdir R)) := by
        rw [show q0 = fun omega =>
          fLine (CanonicalLineLineRand.line₁ direction pivot hdir omega.2) by
            funext omega
            exact hq0point omega]
        have h := Probability.avg_prod_eq_avg_avg
          (fun _branch : Bool => fun R : CanonicalLineLineRand F Y n =>
            fLine (CanonicalLineLineRand.line₁ direction pivot hdir R))
        simpa [Probability.avg_const] using h
      _ = _ := bsvwCanonicalLine_firstQuery_avg_eq direction pivot hdir fLine
  let originAt : CanonicalLineLineRand F Y n → ℝ := fun R =>
    match coordinateSectionEncode R.point with
    | none => 0
    | some du => fOrigin du.1
  have horiginAt : Probability.avg originAt ≤ Probability.avg fOrigin := by
    simpa [originAt] using bsvwProjectiveOrigin_point_avg_le (Y := Y) fOrigin
      (fun dir => hf (idx (Sum.inr dir)))
  have hfalsePoint (R : CanonicalLineLineRand F Y n) :
      q1 (false, R) ≤ q0 (false, R) + originAt R := by
    cases henc : coordinateSectionEncode R.point with
    | none =>
        simp [q0, q1, originAt, bsvwAugmentedTester,
          bsvwOriginQueryCarrier, henc]
    | some du =>
        simp [q0, q1, originAt, fOrigin, idx, bsvwAugmentedTester,
          bsvwOriginQueryCarrier, henc]
        exact hf _
  have hq0false :
      Probability.avg (fun R : CanonicalLineLineRand F Y n => q0 (false, R)) =
        Probability.avg fLine := by
    simpa [q0, fLine, idx, bsvwAugmentedTester] using
      bsvwCanonicalLine_firstQuery_avg_eq direction pivot hdir fLine
  have hfalseAvg :
      Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (false, R)) ≤
        Probability.avg fLine + Probability.avg fOrigin := by
    calc
      _ ≤ Probability.avg (fun R : CanonicalLineLineRand F Y n =>
          q0 (false, R) + originAt R) := Probability.avg_le_avg hfalsePoint
      _ = Probability.avg fLine + Probability.avg originAt := by rw [Probability.avg_add, hq0false]
      _ ≤ Probability.avg fLine + Probability.avg fOrigin := by linarith
  have htrueAvg :
      Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (true, R)) =
        Probability.avg fLine := by
    simpa [q1, fLine, idx, bsvwAugmentedTester] using
      bsvwCanonicalLine_secondQuery_avg_eq direction pivot hdir fLine
  have hq1split :
      Probability.avg q1 =
        (1 / 2 : ℝ) * Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (false, R)) +
        (1 / 2 : ℝ) * Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (true, R)) := by
    calc
      _ = Probability.avg (fun branch : Bool =>
          Probability.avg (fun R : CanonicalLineLineRand F Y n => q1 (branch, R))) := by
        simpa using Probability.avg_prod_eq_avg_avg
          (fun branch : Bool => fun R : CanonicalLineLineRand F Y n => q1 (branch, R))
      _ = _ := by
        unfold Probability.avg
        rw [Fintype.sum_bool]
        norm_num [Fintype.card_bool]
        ring
  have hq1 : Probability.avg q1 ≤ Probability.avg fLine + Probability.avg fOrigin := by
    rw [hq1split, htrueAvg]
    have hO : 0 ≤ Probability.avg fOrigin := Probability.avg_nonneg (fun _dir => hf _)
    linarith
  change Probability.avg (fun omega : BSVWAugmentedRand F Y n => q0 omega + q1 omega) ≤ _
  rw [Probability.avg_add, hq0]
  simpa [fLine, fOrigin, idx] using (show
    Probability.avg fLine + Probability.avg q1 ≤ 2 * Probability.avg fLine + Probability.avg fOrigin by linarith)

/-- For a received augmented word, an anchor direction `y₀` and a polynomial `P` of total degree at
most `d` with `5d ≤ |F|`, one quarter of the distance of the line part to the word of `P` is at most
the anchor point-line loss plus the disagreement of the decoded point table with `P`; one quarter
of the distance of the origin-line part is bounded by the same terms plus the observed origin
loss. -/
theorem bsvwAugmented_branchDistances_le
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (received : BSVWAugmentedCarrier F Y n pivot → Sym F (d + 1))
    (y₀ : Y) (P : MvPolynomial (Fin (n + 1)) F) (hP : P.totalDegree ≤ d)
    (hd : 5 * d ≤ Fintype.card F) :
    (1 / 4 : ℝ) * PCP.RobustLTC.relativeDistance
        (fun line => received (Sum.inl line)) (canonicalFSWord d direction pivot P) ≤
      canonicalAnchorPointLineLoss d direction pivot hdir
          (fun line => received (Sum.inl line)) y₀ +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          canonicalLinePointTable d direction pivot hdir
              (fun line => received (Sum.inl line)) y₀ x ≠ MvPolynomial.eval x P) ∧
    (1 / 4 : ℝ) * PCP.RobustLTC.relativeDistance
        (fun dir => received (Sum.inr dir)) (projectiveOriginFSWord d P) ≤
      canonicalAnchorPointLineLoss d direction pivot hdir
          (fun line => received (Sum.inl line)) y₀ +
        canonicalOriginObservedLoss d direction pivot hdir
          (fun line => received (Sum.inl line)) (fun dir => received (Sum.inr dir)) +
        Probability.eventProb (fun x : Fin (n + 1) → F =>
          canonicalLinePointTable d direction pivot hdir
              (fun line => received (Sum.inl line)) y₀ x ≠ MvPolynomial.eval x P) := by
  let lineWord := fun line => received (Sum.inl line)
  let originWord := fun dir => received (Sum.inr dir)
  let pointError := Probability.eventProb (fun x : Fin (n + 1) → F =>
    canonicalLinePointTable d direction pivot hdir lineWord y₀ x ≠ MvPolynomial.eval x P)
  let lineDistance := PCP.RobustLTC.relativeDistance lineWord
    (canonicalFSWord d direction pivot P)
  let originDistance := PCP.RobustLTC.relativeDistance originWord
    (projectiveOriginFSWord d P)
  have hline := canonicalLineSymbolDistance_le_anchor_add_point
    (d := d) direction pivot hdir lineWord y₀ P hP
  have horigin := projectiveOriginSymbolDistance_le_anchor_add_origin_add_point
    (d := d) direction pivot hdir lineWord originWord y₀ P hP
  have hlineNonneg : 0 ≤ lineDistance := PCP.RobustLTC.relativeDistance_nonneg _ _
  have horiginNonneg : 0 ≤ originDistance := PCP.RobustLTC.relativeDistance_nonneg _ _
  constructor
  · calc
      (1 / 4 : ℝ) * lineDistance ≤
          (1 - (d : ℝ) / Fintype.card F) * lineDistance :=
        mul_le_mul_of_nonneg_right (one_fourth_le_lineRootFactor hd) hlineNonneg
      _ ≤ _ := by simpa [lineWord, lineDistance, pointError] using hline
  · calc
      (1 / 4 : ℝ) * originDistance ≤
          ((1 / 2 : ℝ) *
            (1 - ((d + 1 : ℕ) : ℝ) / Fintype.card F)) * originDistance :=
        mul_le_mul_of_nonneg_right (one_fourth_le_originRootFactor hd) horiginNonneg
      _ ≤ _ := by
        simpa [lineWord, originWord, originDistance, pointError, mul_assoc] using horigin

set_option maxHeartbeats 1000000 in
/-- Decoding the augmented code: under the field-size and bias hypotheses, every received word `w`
has a polynomial `P` of total degree at most `d` whose word is within `2^44` times the rejection
probability of `w`, both on the pseudorandom-line coordinates and on the origin-line
coordinates. -/
theorem exists_bsvwAugmentedFSWord_categorywise_close
    {lambda : ℝ}
    (d : ℕ) (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (hdir : ∀ y : Y, direction y (pivot y) ≠ 0)
    (w : Fin (Fintype.card (BSVWAugmentedCarrier F Y n pivot)) → Sym F (d + 1))
    (hd : 5 * d ≤ Fintype.card F)
    (hmd : 6 * ((n + 1) * d) ≤ Fintype.card F)
    (hFbig : 2 ^ 100 * ((((n + 1 : ℕ) : ℝ)) * PCP.BSVW03.fieldBitSize F) ≤
      (Fintype.card F : ℝ))
    (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hlam : lambda ≤
      1 / (2 ^ 100 * ((((n + 1 : ℕ) : ℝ)) * PCP.BSVW03.fieldBitSize F)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1)) :
    ∃ P : MvPolynomial (Fin (n + 1)) F, P.totalDegree ≤ d ∧
      PCP.RobustLTC.relativeDistance
        (fun line => w (bsvwAugmentedIdx F Y n pivot (Sum.inl line)))
        (canonicalFSWord d direction pivot P) ≤
          2 ^ 44 * (bsvwAugmentedTester d direction pivot hdir).rejProb w ∧
      PCP.RobustLTC.relativeDistance
        (fun dir => w (bsvwAugmentedIdx F Y n pivot (Sum.inr dir)))
        (projectiveOriginFSWord d P) ≤
          2 ^ 44 * (bsvwAugmentedTester d direction pivot hdir).rejProb w := by
  classical
  let r := (bsvwAugmentedTester d direction pivot hdir).rejProb w
  have hrnonneg : 0 ≤ r := Probability.eventProb_nonneg _
  by_cases hrzero : r = 0
  · let D := PCP.RobustLTC.distanceToCode
      (bsvwAugmentedFSCodewords d direction pivot) w
    have hDnonneg : 0 ≤ D := PCP.RobustLTC.distanceToCode_nonneg _ _
    have hfar := bsvwAugmentedTester_rejectsFar
      (lambda := lambda) d direction pivot hdir hd hmd hFbig hlambda hbias hlam hcardY w
    have hDzero : D = 0 := by
      dsimp [r] at hrzero
      simp only [sub_zero] at hfar
      rw [hrzero] at hfar
      have hc : (0 : ℝ) < 1 / 2 ^ 45 := by positivity
      change (1 / 2 ^ 45 : ℝ) * D ≤ 0 at hfar
      exact le_antisymm (nonpos_of_mul_nonpos_right hfar hc) hDnonneg
    obtain ⟨_cw, ⟨P, hP, rfl⟩, hclose⟩ :=
      Aux.exists_relativeDistance_eq_distanceToCode w
        (show (bsvwAugmentedFSCodewords d direction pivot).Nonempty from
          ⟨bsvwAugmentedFSWordFin d direction pivot 0, ⟨0, by simp, rfl⟩⟩)
    have hcloseZero : PCP.RobustLTC.relativeDistance w
        (bsvwAugmentedFSWordFin d direction pivot P) = 0 := by
      rw [hclose]
      exact hDzero
    have hw := Aux.eq_of_relativeDistance_eq_zero hcloseZero
    have hrejWord : (bsvwAugmentedTester d direction pivot hdir).rejProb
        (bsvwAugmentedFSWordFin d direction pivot P) = 0 := by
      rw [← hw]
      exact hrzero
    refine ⟨P, hP, ?_, ?_⟩
    · rw [hw, hrejWord]
      simp [bsvwAugmentedFSWordFin, bsvwAugmentedFSWord,
        PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]
    · rw [hw, hrejWord]
      simp [bsvwAugmentedFSWordFin, bsvwAugmentedFSWord,
        PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance]
  · have hrpos : 0 < r := lt_of_le_of_ne hrnonneg (Ne.symm hrzero)
    let delta : ℝ := 2 * r
    have hdelta : 0 < delta := by
      dsimp [delta]
      positivity
    obtain ⟨y₀, P, hP, hpoint, hanchor⟩ :=
      exists_augmentedFSPointTable_close_of_rejProb_le
        (d := d) (lambda := lambda) direction pivot hdir w hd hmd hFbig hlambda hbias
          hlam hcardY hdelta (by
            change r ≤ delta / 2
            dsimp [delta]
            linarith)
    let received : BSVWAugmentedCarrier F Y n pivot → Sym F (d + 1) :=
      fun i => w (bsvwAugmentedIdx F Y n pivot i)
    obtain ⟨hline, horigin⟩ := bsvwAugmented_branchDistances_le
      (d := d) direction pivot hdir received y₀ P hP hd
    let pairLoss := canonicalLinePairLoss d direction pivot hdir
      (bsvwAugmentedLinePart pivot w)
    let originLoss := canonicalOriginObservedLoss d direction pivot hdir
      (bsvwAugmentedLinePart pivot w) (bsvwAugmentedOriginPart pivot w)
    have hsum : pairLoss + originLoss = 2 * r := by
      dsimp only [pairLoss, originLoss, r]
      rw [bsvwAugmentedTester_rejProb_eq_half_add]
      ring
    have hpairNonneg : 0 ≤ pairLoss := by
      dsimp [pairLoss]
      unfold canonicalLinePairLoss
      apply Probability.avg_nonneg
      intro y
      apply Probability.avg_nonneg
      intro x
      apply Probability.avg_nonneg
      intro z
      split <;> norm_num
    have horiginNonneg : 0 ≤ originLoss := by
      dsimp [originLoss]
      unfold canonicalOriginObservedLoss
      apply Probability.avg_nonneg
      intro x
      apply Probability.avg_nonneg
      intro y
      by_cases hx : x = 0
      · simp [hx]
      · by_cases hread :
          canonicalLineRead d direction pivot hdir
              (bsvwAugmentedLinePart pivot w) x y =
            projectiveOriginRead (bsvwAugmentedOriginPart pivot w) x
        · simp [hx, hread]
        · simp [hx, hread]
    have hbudget (dist anchor pair origin point rej : ℝ)
        (hdist : (1 / 4 : ℝ) * dist ≤ anchor + origin + point)
        (hanchor : anchor ≤ pair) (hsum : pair + origin ≤ 2 * rej)
        (hpoint : point ≤ 2 ^ 40 * (2 * rej)) (hrej : 0 ≤ rej) :
        dist ≤ 2 ^ 44 * rej := by
      norm_num at hpoint ⊢
      linarith
    refine ⟨P, hP, ?_, ?_⟩
    · change PCP.RobustLTC.relativeDistance
        (bsvwAugmentedLinePart pivot w) (canonicalFSWord d direction pivot P) ≤
          2 ^ 44 * r
      have hparts :
          (fun line => received (Sum.inl line)) = bsvwAugmentedLinePart pivot w := rfl
      rw [hparts] at hline
      change canonicalAnchorPointLineLoss d direction pivot hdir
        (bsvwAugmentedLinePart pivot w) y₀ ≤ pairLoss at hanchor
      exact hbudget _ _ pairLoss 0 _ r (by simpa only [add_zero] using hline)
        hanchor (by simpa only [add_zero] using
          (le_trans (le_add_of_nonneg_right horiginNonneg) hsum.le)) hpoint hrnonneg
    · change PCP.RobustLTC.relativeDistance
        (bsvwAugmentedOriginPart pivot w) (projectiveOriginFSWord d P) ≤
          2 ^ 44 * r
      have hlineParts :
          (fun line => received (Sum.inl line)) = bsvwAugmentedLinePart pivot w := rfl
      have horiginParts :
          (fun dir => received (Sum.inr dir)) = bsvwAugmentedOriginPart pivot w := rfl
      rw [hlineParts, horiginParts] at horigin
      change canonicalAnchorPointLineLoss d direction pivot hdir
        (bsvwAugmentedLinePart pivot w) y₀ ≤ pairLoss at hanchor
      exact hbudget _ _ pairLoss originLoss _ r horigin hanchor hsum.le hpoint hrnonneg

end

end
end PCP.GoldreichSudan
