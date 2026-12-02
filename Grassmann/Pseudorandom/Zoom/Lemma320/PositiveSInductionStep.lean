import Grassmann.Pseudorandom.Zoom.Lemma320.RestrictedFourierSquareMass

/-!
# The positive-`s` induction step of Lemma 3.20

The semi-diagonal form of the positive-`s` induction step of TR18-006 Lemma 3.20 (the form of
the argument that uses Lemma 3.15), with the bound `lemma320PaperBound` and with the coarse
displayed bound, including the variant whose recursive hypotheses use the shorter restricted
ambient denominator. The file also proves the `s = 0` base cases for `p = 0` and for a positive
fixed-character block.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u


/--
The positive-`s` induction step of TR18-006 Lemma 3.20 with the coarse displayed
`2^(6 r^3)` numerator: bounds on the restricted Fourier masses of the lower zoom level and of
every avoiding restriction give the coarse bound for the current zoom level.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_final_step
    {s t p q n denom : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V)
    {eps : ℝ} (heps : 0 ≤ eps) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let current : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoid :
        FullRowRankMap (Fin r₀) (Fin (r₀ + 1)) →
          HVertex (Fin (t + (p + q))) V → ℝ := fun M z =>
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
        (tupleLinearMapAction (M : (Fin r₀ → F2) →ₗ[F2] (Fin (r₀ + 1) → F2))
          (Fin.cons a0 (Fin.append a z)))
    lemma320RestrictedFourierMass B lower A ≤ lemma320PaperBound s r₀ denom eps →
    (∀ M ∈ avoidSet,
      lemma320RestrictedFourierMass B (avoid M) A ≤ lemma320PaperBound s r₀ denom eps) →
    lemma320RestrictedFourierMass B current A ≤
      (((2 : ℝ) ^ (6 * (r₀ + 1) * (r₀ + 1) * (r₀ + 1)) * eps) /
        (2 : ℝ) ^ denom) := by
  classical
  intro r₀ avoidSet current lower avoid hlower havoid
  have hpaper :
      lemma320RestrictedFourierMass B current A ≤
        lemma320PaperBound (s + 1) (r₀ + 1) denom eps := by
    simpa [current, lower, avoid, avoidSet] using
      (avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_paper_step
        B hF a0 a A heps hlower havoid)
  have hsr : s + 1 ≤ r₀ + 1 := by
    dsimp [r₀]
    omega
  exact hpaper.trans (lemma320PaperBound_le_final (s + 1) (r₀ + 1) denom hsr heps)

/--
Semi-diagonal form of the positive-`s` induction step in TR18-006 Lemma 3.20.
This is the form of the step that uses Lemma 3.15: the avoid-first terms are bounded after
replacing each avoiding row space by its semi-diagonal representative.
-/
theorem lemma320_zoomLevel_succ_cons_append_sq_le_paper_step_semidiagonal
    {s t p q n denom : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V)
    {eps : ℝ} (heps : 0 ≤ eps) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let current : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoidCore : HVertex (Fin r₀) V → ℝ :=
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
    lemma320RestrictedFourierMass B lower A ≤ lemma320PaperBound s r₀ denom eps →
    (∀ (M : FullRowRankMap (Fin r₀) (Fin (r₀ + 1))) (hM : M ∈ avoidSet),
      lemma320RestrictedFourierMass B
          (fun z : HVertex (Fin (t + (p + q))) V =>
            avoidCore (Fin.append
              (fun i : Fin s =>
                (semiDiagonalRow M.rowSpace
                    (by simpa using FullRowRankMap.finrank_rowSpace M)
                    ((mem_fullRowRankMapsAvoidingFirstBasisVector.mp hM))
                    (Fin.castAdd (t + (p + q)) i) 0) • a0 + a i)
              z))
          A ≤ lemma320PaperBound s r₀ denom eps) →
    lemma320RestrictedFourierMass B current A ≤
      lemma320PaperBound (s + 1) (r₀ + 1) denom eps := by
  classical
  intro r₀ avoidSet current lower avoidCore hlower havoidSemi
  let avoid :
      FullRowRankMap (Fin r₀) (Fin (r₀ + 1)) →
        HVertex (Fin (t + (p + q))) V → ℝ := fun M z =>
    avoidCore
      (tupleLinearMapAction (M : (Fin r₀ → F2) →ₗ[F2] (Fin (r₀ + 1) → F2))
        (Fin.cons a0 (Fin.append a z)))
  have havoid :
      ∀ M ∈ avoidSet,
        lemma320RestrictedFourierMass B (avoid M) A ≤ lemma320PaperBound s r₀ denom eps := by
    intro M hM
    have hnot : firstBasisVector r₀ ∉ M.rowSpace :=
      (mem_fullRowRankMapsAvoidingFirstBasisVector.mp hM)
    have hcore : BasisInvariant avoidCore := by
      dsimp [avoidCore]
      exact zoomLevel_basisInvariant
        (recastTupleFunction_basisInvariant
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) hF)
    have heq :=
      lemma320RestrictedFourierMass_avoiding_cons_append_eq
        (s := s) (t := t) (p := p) (q := q)
        B M hnot a0 a avoidCore hcore A
    calc
      lemma320RestrictedFourierMass B (avoid M) A =
          lemma320RestrictedFourierMass B
            (fun z : HVertex (Fin (t + (p + q))) V =>
              avoidCore (Fin.append
                (fun i : Fin s =>
                  (semiDiagonalRow M.rowSpace
                      (by simpa using FullRowRankMap.finrank_rowSpace M) hnot
                      (Fin.castAdd (t + (p + q)) i) 0) • a0 + a i)
                z))
            A := by
            simpa [avoid] using heq
      _ ≤ lemma320PaperBound s r₀ denom eps := havoidSemi M hM
  simpa [current, lower, avoid, avoidSet] using
    (avg_sum_prefixFourierCoefficientFunction_zoomLevel_succ_cons_append_sq_le_paper_step
      B hF a0 a A heps hlower havoid)

/--
Semi-diagonal strengthened positive-`s` step for TR18-006 Lemma 3.20.

This is the semi-diagonal (Lemma 3.15) form of
`lemma320_zoomLevel_succ_cons_append_sq_le_paper_of_shorterAmbient`. The recursive hypotheses
may use the shorter one-coordinate restricted ambient denominator; the constant at the next
level absorbs the exact loss.
-/
theorem lemma320_zoomLevel_succ_cons_append_sq_le_paper_step_semidiagonal_of_shorter_ambient
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V)
    {eps : ℝ} (heps : 0 ≤ eps) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let current : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoidCore : HVertex (Fin r₀) V → ℝ :=
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
    let shortDenom : ℕ := (t + 2 * p + q) * (r₀ + n)
    let paperDenom : ℕ := (t + 2 * p + q) * ((r₀ + 1) + n)
    lemma320RestrictedFourierMass B lower A ≤ lemma320PaperBound s r₀ shortDenom eps →
    (∀ (M : FullRowRankMap (Fin r₀) (Fin (r₀ + 1))) (hM : M ∈ avoidSet),
      lemma320RestrictedFourierMass B
          (fun z : HVertex (Fin (t + (p + q))) V =>
            avoidCore (Fin.append
              (fun i : Fin s =>
                (semiDiagonalRow M.rowSpace
                    (by simpa using FullRowRankMap.finrank_rowSpace M)
                    ((mem_fullRowRankMapsAvoidingFirstBasisVector.mp hM))
                    (Fin.castAdd (t + (p + q)) i) 0) • a0 + a i)
              z))
          A ≤ lemma320PaperBound s r₀ shortDenom eps) →
    lemma320RestrictedFourierMass B current A ≤
      lemma320PaperBound (s + 1) (r₀ + 1) paperDenom eps := by
  classical
  intro r₀ avoidSet current lower avoidCore shortDenom paperDenom hlower havoidSemi
  let avoid :
      FullRowRankMap (Fin r₀) (Fin (r₀ + 1)) →
        HVertex (Fin (t + (p + q))) V → ℝ := fun M z =>
    avoidCore
      (tupleLinearMapAction (M : (Fin r₀ → F2) →ₗ[F2] (Fin (r₀ + 1) → F2))
        (Fin.cons a0 (Fin.append a z)))
  have havoid :
      ∀ M ∈ avoidSet,
        lemma320RestrictedFourierMass B (avoid M) A ≤
          lemma320PaperBound s r₀ shortDenom eps := by
    intro M hM
    have hnot : firstBasisVector r₀ ∉ M.rowSpace :=
      (mem_fullRowRankMapsAvoidingFirstBasisVector.mp hM)
    have hcore : BasisInvariant avoidCore := by
      dsimp [avoidCore]
      exact zoomLevel_basisInvariant
        (recastTupleFunction_basisInvariant
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) hF)
    have heq :=
      lemma320RestrictedFourierMass_avoiding_cons_append_eq
        (s := s) (t := t) (p := p) (q := q)
        B M hnot a0 a avoidCore hcore A
    calc
      lemma320RestrictedFourierMass B (avoid M) A =
          lemma320RestrictedFourierMass B
            (fun z : HVertex (Fin (t + (p + q))) V =>
              avoidCore (Fin.append
                (fun i : Fin s =>
                  (semiDiagonalRow M.rowSpace
                      (by simpa using FullRowRankMap.finrank_rowSpace M) hnot
                      (Fin.castAdd (t + (p + q)) i) 0) • a0 + a i)
                z))
            A := by
            simpa [avoid] using heq
      _ ≤ lemma320PaperBound s r₀ shortDenom eps := havoidSemi M hM
  simpa [current, lower, avoid, avoidSet, shortDenom, paperDenom] using
    (lemma320_zoomLevel_succ_cons_append_sq_le_paper_of_shorterAmbient
      B hF a0 a A heps hlower havoid)

/--
Coarse displayed semi-diagonal form of the positive-`s` induction step in
TR18-006 Lemma 3.20.
-/
theorem lemma320_zoomLevel_succ_cons_append_sq_le_final_step_semidiagonal
    {s t p q n denom : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    {F : HVertex (Fin (((s + (t + (p + q))) + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (a0 : V) (a : HVertex (Fin s) V) (A : Fin p → V)
    {eps : ℝ} (heps : 0 ≤ eps) :
    let r₀ : ℕ := s + (t + (p + q))
    let avoidSet := fullRowRankMapsAvoidingFirstBasisVector r₀ r₀
    let current : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel (r₀ + 1) n F (Fin.cons a0 (Fin.append a z))
    let lower : HVertex (Fin (t + (p + q))) V → ℝ := fun z =>
      zoomLevel r₀ n (consZoomRestriction F a0) (Fin.append a z)
    let avoidCore : HVertex (Fin r₀) V → ℝ :=
      zoomLevel r₀ (((r₀ + 1) + n) - r₀)
        (recastTupleFunction
          (Nat.add_sub_of_le (by omega : r₀ ≤ (r₀ + 1) + n)) F)
    lemma320RestrictedFourierMass B lower A ≤ lemma320PaperBound s r₀ denom eps →
    (∀ (M : FullRowRankMap (Fin r₀) (Fin (r₀ + 1))) (hM : M ∈ avoidSet),
      lemma320RestrictedFourierMass B
          (fun z : HVertex (Fin (t + (p + q))) V =>
            avoidCore (Fin.append
              (fun i : Fin s =>
                (semiDiagonalRow M.rowSpace
                    (by simpa using FullRowRankMap.finrank_rowSpace M)
                    ((mem_fullRowRankMapsAvoidingFirstBasisVector.mp hM))
                    (Fin.castAdd (t + (p + q)) i) 0) • a0 + a i)
              z))
          A ≤ lemma320PaperBound s r₀ denom eps) →
    lemma320RestrictedFourierMass B current A ≤
      (((2 : ℝ) ^ (6 * (r₀ + 1) * (r₀ + 1) * (r₀ + 1)) * eps) /
        (2 : ℝ) ^ denom) := by
  classical
  intro r₀ avoidSet current lower avoidCore hlower havoidSemi
  have hpaper :
      lemma320RestrictedFourierMass B current A ≤
        lemma320PaperBound (s + 1) (r₀ + 1) denom eps := by
    simpa [current, lower, avoidSet, avoidCore] using
      (lemma320_zoomLevel_succ_cons_append_sq_le_paper_step_semidiagonal
        B hF a0 a A heps hlower havoidSemi)
  have hsr : s + 1 ≤ r₀ + 1 := by
    dsimp [r₀]
    omega
  exact hpaper.trans (lemma320PaperBound_le_final (s + 1) (r₀ + 1) denom hsr heps)

/--
The `s = 0`, `p = 0` base case of TR18-006 Lemma 3.20 for recursive zoom levels.

Prefix Parseval converts the averaged restricted Fourier mass into the complete Fourier
square sum of `zoomLevel (t + q) n F`, and Lemma 3.19 with `j = 0` bounds it.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_p0_sq_le_j0_paper
    {t q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hrn : t + q < t + q + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((t + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (t + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B (zoomLevel (t + q) n F) T x) ^ 2) ≤
      (((2 : ℝ) ^ (4 * (t + q) * (t + q)) * eps) /
        (2 : ℝ) ^ ((t + q) * ((t + q) + n))) := by
  classical
  let H : HVertex (Fin (t + q)) V → ℝ := zoomLevel (t + q) n F
  have hparseval :
      Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ T : Fin q → V,
            (prefixFourierCoefficientFunction B H T x) ^ 2) =
        ∑ Q : Fin t → V, ∑ T : Fin q → V,
          (fourierCoeff B H (Fin.append Q T)) ^ 2 := by
    rw [Probability.avg_sum_comm]
    calc
      (∑ T : Fin q → V,
          Probability.avg (fun x : HVertex (Fin t) V =>
            (prefixFourierCoefficientFunction B H T x) ^ 2))
          = ∑ T : Fin q → V, ∑ Q : Fin t → V,
              (fourierCoeff B H (Fin.append Q T)) ^ 2 := by
            apply Finset.sum_congr rfl
            intro T _
            rw [avg_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_sq B hB]
      _ = ∑ Q : Fin t → V, ∑ T : Fin q → V,
          (fourierCoeff B H (Fin.append Q T)) ^ 2 := by
            rw [Finset.sum_comm]
  change
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B H T x) ^ 2) ≤
      (((2 : ℝ) ^ (4 * (t + q) * (t + q)) * eps) /
        (2 : ℝ) ^ ((t + q) * ((t + q) + n)))
  rw [hparseval]
  calc
    (∑ Q : Fin t → V, ∑ T : Fin q → V,
        (fourierCoeff B H (Fin.append Q T)) ^ 2)
        = ∑ S : Fin (t + q) → V, (fourierCoeff B H S) ^ 2 := by
          exact sum_finAppend_eq_sum (fun S => (fourierCoeff B H S) ^ 2)
    _ ≤ (((2 : ℝ) ^ (4 * (t + q) * (t + q)) * eps) /
          (2 : ℝ) ^ ((t + q) * ((t + q) + n))) := by
          exact sum_all_fourierCoeff_zoomLevel_sq_le_paper_mul_eps
            hrn B hB hF hpr h01

/--
The `s = 0`, `p = 0` base case of TR18-006 Lemma 3.20 with the coarser displayed `2^(6r^3)`
numerator.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_p0_sq_le_final
    {t q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hrn : t + q < t + q + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((t + q) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (t + q) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B (zoomLevel (t + q) n F) T x) ^ 2) ≤
      (((2 : ℝ) ^ (6 * (t + q) * (t + q) * (t + q)) * eps) /
        (2 : ℝ) ^ ((t + q) * ((t + q) + n))) := by
  have hbase :=
    avg_sum_prefixFourierCoefficientFunction_zoomLevel_p0_sq_le_j0_paper
      hrn B hB hF hpr h01
  have heps_nonneg : 0 ≤ eps := by
    have havg_nonneg : 0 ≤ Probability.avg F := by
      apply Probability.avg_nonneg
      intro x
      rcases h01 x with hx | hx <;> simp [hx]
    exact havg_nonneg.trans hpr.avg_le_eps
  have hconst :
      (2 : ℝ) ^ (4 * (t + q) * (t + q)) ≤
        (2 : ℝ) ^ (6 * (t + q) * (t + q) * (t + q)) := by
    simpa [Nat.zero_mul, Nat.zero_add] using
      lemma320_constant_le_final 0 (t + q) (Nat.zero_le (t + q))
  have hnum :
      (2 : ℝ) ^ (4 * (t + q) * (t + q)) * eps ≤
        (2 : ℝ) ^ (6 * (t + q) * (t + q) * (t + q)) * eps := by
    exact mul_le_mul_of_nonneg_right hconst heps_nonneg
  exact hbase.trans
    (div_le_div_of_nonneg_right hnum (by positivity))

/--
The `s = 0` base case of TR18-006 Lemma 3.20 for a nonempty fixed character block.

Prefix Parseval expands the averaged restricted Fourier mass into a square sum over the free
prefix frequencies and tail frequencies. Moving the fixed block from the middle to the front
preserves Fourier coefficients by span invariance, and the fixed-prefix form of Lemma 3.19
bounds the resulting mass.
-/
theorem avg_sum_prefixFourierCoefficientFunction_zoomLevel_s0_succ_sq_le_paper
    {t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((t + ((p + 1) + q)) + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (t + ((p + 1) + q)) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (A : Fin (p + 1) → V) :
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B
            (zoomLevel (t + ((p + 1) + q)) n F) (Fin.append A T) x) ^ 2) ≤
      (((2 : ℝ) ^ (4 * (t + ((p + 1) + q)) * (t + ((p + 1) + q))) * eps) /
        (2 : ℝ) ^ ((t + 2 * (p + 1) + q) * ((t + ((p + 1) + q)) + n))) := by
  classical
  let r₀ : ℕ := t + ((p + 1) + q)
  let r₁ : ℕ := (p + 1) + (t + q)
  let hlen : r₁ + n = r₀ + n := by
    dsimp [r₀, r₁]
    omega
  let hrank : r₀ = r₁ := by
    dsimp [r₀, r₁]
    omega
  let H : HVertex (Fin r₀) V → ℝ := zoomLevel r₀ n F
  let F0 : HVertex (Fin (r₁ + n)) V → ℝ := recastTupleFunction hlen F
  let H0 : HVertex (Fin r₁) V → ℝ := zoomLevel r₁ n F0
  let coeffFront : (Fin (t + q) → V) → ℝ := fun S =>
    (fourierCoeff B H0 (Fin.append A S)) ^ 2
  have hF0 : BasisInvariant F0 := by
    dsimp [F0]
    exact recastTupleFunction_basisInvariant hlen hF
  have hpr0 : HPseudorandom F0 r₁ eps := by
    dsimp [F0]
    have hraw : HPseudorandom (recastTupleFunction hlen F) r₀ eps :=
      HPseudorandom.recastTupleFunction hlen hpr
    exact hraw.mono_rank (by dsimp [r₀, r₁]; omega)
  have h010 : ∀ x : HVertex (Fin (r₁ + n)) V, F0 x = 0 ∨ F0 x = 1 := by
    intro x
    dsimp [F0]
    exact h01 (finTupleCast hlen x)
  have hfun : H0 = recastTupleFunction hrank.symm H := by
    dsimp [H0, H, F0, hlen, hrank, r₀, r₁]
    exact zoomLevel_recastTupleFunction_rank_eq
      (r₁ := t + ((p + 1) + q))
      (r₂ := (p + 1) + (t + q)) (n := n) (by omega) F
  have hcoeff (Q : Fin t → V) (T : Fin q → V) :
      fourierCoeff B H (Fin.append Q (Fin.append A T)) =
        fourierCoeff B H0 (Fin.append A (Fin.append Q T)) := by
    symm
    calc
      fourierCoeff B H0 (Fin.append A (Fin.append Q T))
          = fourierCoeff B (recastTupleFunction hrank.symm H)
              (Fin.append A (Fin.append Q T)) := by
            rw [hfun]
      _ = fourierCoeff B H (finTupleCast hrank.symm (Fin.append A (Fin.append Q T))) := by
            rw [fourierCoeff_recastTupleFunction hrank.symm]
      _ = fourierCoeff B H (Fin.append Q (Fin.append A T)) := by
            have hspan :
                Submodule.span F2
                    (Set.range (finTupleCast hrank.symm (Fin.append A (Fin.append Q T)))) =
                  Submodule.span F2 (Set.range (Fin.append Q (Fin.append A T))) := by
              calc
                Submodule.span F2
                    (Set.range (finTupleCast hrank.symm (Fin.append A (Fin.append Q T))))
                    = Submodule.span F2
                        (Set.range (Fin.append A (Fin.append Q T))) := by
                      rw [span_range_finTupleCast hrank.symm]
                _ = Submodule.span F2 (Set.range (Fin.append Q (Fin.append A T))) := by
                      rw [span_range_append_middle_frequency A Q T]
            exact fourierCoeff_eq_of_span_eq B (zoomLevel_basisInvariant hF) hspan
  have hparseval :
      Probability.avg (fun x : HVertex (Fin t) V =>
          ∑ T : Fin q → V,
            (prefixFourierCoefficientFunction B H (Fin.append A T) x) ^ 2) =
        ∑ Q : Fin t → V, ∑ T : Fin q → V,
          (fourierCoeff B H (Fin.append Q (Fin.append A T))) ^ 2 := by
    exact avg_sum_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_append_sq
      B hB H A
  have hdouble_eq :
      (∑ Q : Fin t → V, ∑ T : Fin q → V,
          (fourierCoeff B H (Fin.append Q (Fin.append A T))) ^ 2) =
        ∑ S : Fin (t + q) → V, coeffFront S := by
    calc
      (∑ Q : Fin t → V, ∑ T : Fin q → V,
          (fourierCoeff B H (Fin.append Q (Fin.append A T))) ^ 2)
          = ∑ Q : Fin t → V, ∑ T : Fin q → V,
              coeffFront (Fin.append Q T) := by
            apply Finset.sum_congr rfl
            intro Q _
            apply Finset.sum_congr rfl
            intro T _
            dsimp [coeffFront]
            rw [hcoeff Q T]
      _ = ∑ S : Fin (t + q) → V, coeffFront S := by
            exact sum_finAppend_eq_sum coeffFront
  have hlemma319 :
      (∑ S : Fin (t + q) → V, coeffFront S) ≤
        lemma319PaperBound r₁ (p + 1) n eps := by
    dsimp [coeffFront, H0]
    exact lemma319_appendedPrefix_succ_le_paper
      (p := p) (q := t + q) (n := n) B hB hF0 hpr0 h010 A
  change
    Probability.avg (fun x : HVertex (Fin t) V =>
        ∑ T : Fin q → V,
          (prefixFourierCoefficientFunction B H (Fin.append A T) x) ^ 2) ≤
      (((2 : ℝ) ^ (4 * r₀ * r₀) * eps) /
        (2 : ℝ) ^ ((t + 2 * (p + 1) + q) * (r₀ + n)))
  rw [hparseval, hdouble_eq]
  calc
    (∑ S : Fin (t + q) → V, coeffFront S) ≤
        lemma319PaperBound r₁ (p + 1) n eps := hlemma319
    _ = (((2 : ℝ) ^ (4 * r₀ * r₀) * eps) /
        (2 : ℝ) ^ ((t + 2 * (p + 1) + q) * (r₀ + n))) := by
          dsimp [lemma319PaperBound, r₀, r₁]
          rw [show (p + 1) + (t + q) = t + (p + 1 + q) by ring]
          rw [show t + (p + 1 + q) + (p + 1) =
            t + 2 * (p + 1) + q by ring]

end Grassmann.Pseudorandom
