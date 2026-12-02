import UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.ComplexReduction

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.ComplexMomentObstruction

Obstruction to the current local complex-mass recursion surface.

`LongCodeFiniteSupportNoisyCubeLocalComplexReduction` reduced the cubic frontier to
`MooUniformQaryLongCodeFiniteSupportActiveComplexMassMomentAt q η`. That surface is false.

The obstruction is already visible in tail dimension `R = 0`, with support consisting only of the
all-zero point in `LongCodePoint q 1` and coefficient `1`. The tail coefficient family is then the
Kronecker delta at the active zero label, so the complex cube budget is exactly `sqrt 2`, while
the right-hand coefficient mass is `1`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

def longCodePointZero {q : ℕ} [NeZero q] : LongCodePoint q 0 :=
  fun i => Fin.elim0 i

def longCodePointOneZero {q : ℕ} [NeZero q] : LongCodePoint q 1 :=
  fun _ => (0 : LongCodeValue q)

lemma longCodePoint_eq_zero
    {q : ℕ} [NeZero q]
    (β : LongCodePoint q 0) :
    β = longCodePointZero := by
  funext i
  exact Fin.elim0 i

lemma univ_longCodePoint_zero_eq_singleton
    {q : ℕ} [NeZero q] :
    (Finset.univ : Finset (LongCodePoint q 0)) = {longCodePointZero} := by
  ext β
  constructor
  · intro hβ
    rw [Finset.mem_singleton]
    exact longCodePoint_eq_zero (q := q) β
  · intro hβ
    exact Finset.mem_univ β

lemma longCodePointOneZero_eq_insertAt_zero
    {q : ℕ} [NeZero q] :
    longCodePointInsertAt (q := q) (0 : Fin 1) 0 longCodePointZero = longCodePointOneZero := by
  ext i
  fin_cases i
  rfl

lemma singleton_longCodePoint_zero_filter_card
    {q : ℕ} [NeZero q] :
    {x ∈ ({longCodePointZero} : Finset (LongCodePoint q 0)) |
        longCodePointInsertAt (q := q) (0 : Fin 1) 0 x = longCodePointOneZero}.card = 1 := by
  have hfilter :
      {x ∈ ({longCodePointZero} : Finset (LongCodePoint q 0)) |
          longCodePointInsertAt (q := q) (0 : Fin 1) 0 x = longCodePointOneZero}
        =
      ({longCodePointZero} : Finset (LongCodePoint q 0)) := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      have hx0 : x = longCodePointZero := by
        simpa using hx
      rw [Finset.mem_filter]
      refine ⟨hx, ?_⟩
      simpa [hx0] using longCodePointOneZero_eq_insertAt_zero (q := q)
  rw [hfilter]
  simp

lemma longCodeFiniteSupportNoisyTailCoeffC_zeroSingleton
    {q : ℕ} [NeZero q]
    (η : ℝ) :
    longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := 0) η (0 : Fin 1)
      ({longCodePointOneZero} : Finset (LongCodePoint q 1))
      (fun _ => (1 : ℂ))
      longCodePointZero
      =
    fun b : LongCodeValue q => if b = 0 then 1 else 0 := by
  funext b
  rw [longCodeFiniteSupportNoisyTailCoeffC, univ_longCodePoint_zero_eq_singleton (q := q)]
  by_cases hb : b = 0
  · subst hb
    simp [singleton_longCodePoint_zero_filter_card (q := q), longCodeChar_zero_point]
  · have hneq :
        longCodePointInsertAt (q := q) (0 : Fin 1) b longCodePointZero ≠ longCodePointOneZero := by
      intro hEq
      exact hb (by simpa [longCodePointZero, longCodePointOneZero] using congrFun hEq 0)
    simp [hb, hneq, longCodeChar_zero_point]

lemma longCodePaperRealCoordCoeffOfChar_zero
    {q : ℕ} [NeZero q]
    (b : LongCodeValue q) (hb : b ≠ 0) (u : LongCodePaperRealCoord q) :
    longCodePaperRealCoordCoeffOfChar (q := q) b hb (0 : ℂ) u = 0 := by
  rcases u with a | a
  · unfold longCodePaperRealCoordCoeffOfChar
    dsimp
    split_ifs <;> simp
  · unfold longCodePaperRealCoordCoeffOfChar
    dsimp
    split_ifs <;> simp

lemma longCodePaperRealActiveCoeff_deltaZero
    {q : ℕ} [NeZero q] :
    longCodePaperRealActiveCoeff (q := q)
      (fun b : LongCodeValue q => if b = 0 then (1 : ℂ) else 0) = 0 := by
  funext u
  unfold longCodePaperRealActiveCoeff
  refine Finset.sum_eq_zero ?_
  intro b hb
  by_cases hb0 : b = 0
  · simp [hb0]
  · simp [hb0, longCodePaperRealCoordCoeffOfChar_zero (q := q) b hb0 u]

lemma longCodePaperRealActiveCoeff_deltaZero_twist
    {q : ℕ} [NeZero q] :
    longCodePaperRealActiveCoeff (q := q)
      (longCodeActiveCoeffImTwist (q := q)
        (fun b : LongCodeValue q => if b = 0 then (1 : ℂ) else 0)) = 0 := by
  funext u
  unfold longCodePaperRealActiveCoeff longCodeActiveCoeffImTwist
  refine Finset.sum_eq_zero ?_
  intro b hb
  by_cases hb0 : b = 0
  · simp [hb0]
  · simp [hb0, longCodePaperRealCoordCoeffOfChar_zero (q := q) b hb0 u]

lemma longCodePaperRealActiveScaledSqMass_deltaZero
    {q : ℕ} [NeZero q]
    (η : ℝ) :
    longCodePaperRealActiveScaledSqMass (q := q) η
      (fun b : LongCodeValue q => if b = 0 then (1 : ℂ) else 0) = 1 := by
  unfold longCodePaperRealActiveScaledSqMass
    longCodePaperRealActiveBase
    longCodePaperRealActiveScaledCoeff
  rw [longCodePaperRealActiveCoeff_deltaZero (q := q)]
  simp

lemma longCodePaperRealActiveScaledSqMass_deltaZero_twist
    {q : ℕ} [NeZero q]
    (η : ℝ) :
    longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodeActiveCoeffImTwist (q := q)
        (fun b : LongCodeValue q => if b = 0 then (1 : ℂ) else 0)) = 0 := by
  unfold longCodePaperRealActiveScaledSqMass
    longCodePaperRealActiveBase
    longCodePaperRealActiveScaledCoeff
  rw [longCodePaperRealActiveCoeff_deltaZero_twist (q := q)]
  simp [longCodeActiveCoeffImTwist]

theorem not_MooUniformQaryLongCodeFiniteSupportActiveComplexMassMomentAt
    (q : ℕ) [NeZero q]
    (η : ℝ) :
    ¬ MooUniformQaryLongCodeFiniteSupportActiveComplexMassMomentAt q η := by
  intro h
  have hspec :=
    h (R := 0)
      (0 : Fin 1)
      ({longCodePointOneZero} : Finset (LongCodePoint q 1))
      (fun _ => (1 : ℂ))
  have hconst :
      (fun xt : LongCodePoint q 0 =>
        longCodeActiveComplexScaledCubeBudget (q := q) η
          (longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := 0) η (0 : Fin 1)
            ({longCodePointOneZero} : Finset (LongCodePoint q 1))
            (fun _ => (1 : ℂ))
            xt))
        =
      fun _ : LongCodePoint q 0 => Real.sqrt 2 := by
    funext xt
    have hxt : xt = longCodePointZero := longCodePoint_eq_zero (q := q) xt
    rw [hxt, longCodeFiniteSupportNoisyTailCoeffC_zeroSingleton (q := q) η]
    unfold longCodeActiveComplexScaledCubeBudget
    rw [longCodePaperRealActiveScaledSqMass_deltaZero (q := q) η,
      longCodePaperRealActiveScaledSqMass_deltaZero_twist (q := q) η]
    norm_num
  have hlhs :
      Probability.avg
        (fun xt : LongCodePoint q 0 =>
          longCodeActiveComplexScaledCubeBudget (q := q) η
            (longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := 0) η (0 : Fin 1)
              ({longCodePointOneZero} : Finset (LongCodePoint q 1))
              (fun _ => (1 : ℂ))
              xt))
        =
      Real.sqrt 2 := by
    rw [hconst]
    simpa using (Probability.avg_const (α := LongCodePoint q 0) (c := Real.sqrt 2))
  have hrhs :
      (Finset.sum ({longCodePointOneZero} : Finset (LongCodePoint q 1))
        fun α => Complex.normSq ((fun _ => (1 : ℂ)) α)) ^ (3 / 2 : ℝ) = 1 := by
    norm_num
  rw [hlhs, hrhs] at hspec
  have hsqrt_lt : (1 : ℝ) < Real.sqrt 2 := by
    have h :=
      Real.sqrt_lt_sqrt
        (show (0 : ℝ) ≤ 1 by norm_num)
        (show (1 : ℝ) < 2 by norm_num)
    simpa using h
  exact (not_le_of_gt hsqrt_lt) hspec

end

end UniqueGames.ConstantRegime
