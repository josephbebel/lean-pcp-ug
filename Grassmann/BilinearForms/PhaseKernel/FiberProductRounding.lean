import Grassmann.BilinearForms.PhaseKernel.FiberProductUniformity
import Grassmann.BilinearForms.PhaseKernel.StableTwoSet

/-!
# Stable rounding on a compatible row-column fiber

This file proves the fiber-product rounding step of the robust generalized-cross theorem
(Phase K in the outline of `Grassmann.BilinearForms.MainTheorem`). A compatible row-column pair
`(z, c)` with `⟨v, z⟩ = ⟨u, c⟩` splits by its shared bit `b`; on each bit fiber the pairs form a
product of two dot-product fibers, and the stable two-set lemma rounds a sign function close to
`F(z) + S(c)` to a sign function of one coordinate. The two choices, one per bit, assemble
into a generalized cross (`exists_cross_eq_evalFiberRoundingChoice`). The main result
`exists_cross_hammingDistance_le_of_matrix_twoSet` states that a sign function `g` on matrices
that is `d`-close in `L²` to `F(rowReadout u T) + S(columnReadout T v)` is within Hamming
distance `d² + 2d + √(12d)` of a generalized cross.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The row coordinate of compatible row-column data with a fixed shared bit. -/
def compatibleRowDotFiber {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (b : F2)
    (pair : CompatibleRowColumnAtBit u v b) : DotFiber v b :=
  (compatibleRowColumnAtBitEquiv u v b pair).1

/-- The column coordinate of compatible row-column data with a fixed shared bit. -/
def compatibleColumnDotFiber {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (b : F2)
    (pair : CompatibleRowColumnAtBit u v b) : DotFiber u b :=
  (compatibleRowColumnAtBitEquiv u v b pair).2

/-- Stable two-set rounding on a fixed shared-bit fiber. If `0 ≤ d ≤ 1` and a sign function `Z`
on the compatible pairs with shared bit `b` satisfies `E[(Z - F(row) - S(column))²] ≤ d²`, then
`Z` is within Hamming distance `d + √(6d)` of a sign function of the row coordinate alone or of
the column coordinate alone. -/
theorem stable_twoSet_compatibleRowColumnAtBit {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) (b : F2)
    (F : DotFiber v.1 b → ℝ) (S : DotFiber u.1 b → ℝ)
    (Z : CompatibleRowColumnAtBit u.1 v.1 b → Sign) (d : ℝ)
    (hd : 0 ≤ d) (hdOne : d ≤ 1)
    (herror : Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
      ((Z pair : ℝ) - F (compatibleRowDotFiber u.1 v.1 b pair) -
        S (compatibleColumnDotFiber u.1 v.1 b pair)) ^ 2) ≤ d ^ 2) :
    (∃ h : DotFiber v.1 b → Sign,
      hammingDistance Z (fun pair => h (compatibleRowDotFiber u.1 v.1 b pair)) ≤
        d + Real.sqrt (6 * d)) ∨
      ∃ h : DotFiber u.1 b → Sign,
        hammingDistance Z (fun pair => h (compatibleColumnDotFiber u.1 v.1 b pair)) ≤
          d + Real.sqrt (6 * d) := by
  let : Nonempty (DotFiber v.1 b) := nonempty_dotFiber v b
  let : Nonempty (DotFiber u.1 b) := nonempty_dotFiber u b
  let e := compatibleRowColumnAtBitEquiv u.1 v.1 b
  let Zprod : DotFiber v.1 b × DotFiber u.1 b → Sign := fun pair => Z (e.symm pair)
  have herrorProd : Probability.avg (fun pair : DotFiber v.1 b × DotFiber u.1 b =>
      ((Zprod pair : ℝ) - F pair.1 - S pair.2) ^ 2) ≤ d ^ 2 := by
    have havg := Probability.avg_equiv e (fun pair : DotFiber v.1 b × DotFiber u.1 b =>
      ((Zprod pair : ℝ) - F pair.1 - S pair.2) ^ 2)
    change Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
      ((Zprod (e pair) : ℝ) - F (e pair).1 - S (e pair).2) ^ 2) = _ at havg
    simp [Zprod, e] at havg
    rw [← havg]
    exact herror
  rcases stable_twoSet F S Zprod d hd hdOne herrorProd with hrow | hcolumn
  · left
    obtain ⟨h, hh⟩ := hrow
    refine ⟨h, ?_⟩
    have havg := Probability.avg_equiv e (fun pair : DotFiber v.1 b × DotFiber u.1 b =>
      if Zprod pair = h pair.1 then 0 else (1 : ℝ))
    unfold hammingDistance at hh ⊢
    change Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
      if Zprod (e pair) = h (e pair).1 then 0 else (1 : ℝ)) = _ at havg
    simp [Zprod, e] at havg
    change Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
      if Z pair = h (e pair).1 then 0 else (1 : ℝ)) ≤ d + Real.sqrt (6 * d)
    rw [havg]
    exact hh
  · right
    obtain ⟨h, hh⟩ := hcolumn
    refine ⟨h, ?_⟩
    have havg := Probability.avg_equiv e (fun pair : DotFiber v.1 b × DotFiber u.1 b =>
      if Zprod pair = h pair.2 then 0 else (1 : ℝ))
    unfold hammingDistance at hh ⊢
    change Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
      if Zprod (e pair) = h (e pair).2 then 0 else (1 : ℝ)) = _ at havg
    simp [Zprod, e] at havg
    change Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
      if Z pair = h (e pair).2 then 0 else (1 : ℝ)) ≤ d + Real.sqrt (6 * d)
    rw [havg]
    exact hh

/-- Extends a sign function on the dot-product fiber `{z | ⟨v, z⟩ = b}` to all of `F₂ⁿ`, with value
`1` off the fiber. The value off the fiber is never evaluated on a mixed cross. -/
def extendDotFiberSign {n : ℕ} (v : Fin n → F2) (b : F2)
    (h : DotFiber v b → Sign) (z : Fin n → F2) : Sign :=
  if hz : dotProduct v z = b then h ⟨z, hz⟩ else ⟨1, Or.inr rfl⟩

/-- Evaluates a row-or-column choice on a compatible pair with shared bit `b`: a left choice `h`
reads the row coordinate, a right choice reads the column coordinate. -/
def evalFiberRoundingChoiceAtBit {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (b : F2)
    (choice : (DotFiber v b → Sign) ⊕ (DotFiber u b → Sign))
    (pair : CompatibleRowColumnAtBit u v b) : Sign :=
  match choice with
  | Sum.inl h => h (compatibleRowDotFiber u v b pair)
  | Sum.inr h => h (compatibleColumnDotFiber u v b pair)

/-- Evaluates a bit-indexed row-or-column choice on a compatible pair, using the choice for the
pair's shared bit. -/
def evalFiberRoundingChoiceCompatible {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2)
    (choice : ∀ b : F2, (DotFiber v b → Sign) ⊕ (DotFiber u b → Sign))
    (pair : CompatibleRowColumn u v) : Sign :=
  let b := dotProduct v pair.1.1
  evalFiberRoundingChoiceAtBit u v b (choice b) ⟨pair, rfl⟩

/-- Evaluates a bit-indexed row-or-column choice on a matrix `T`: the shared bit is
`⟨v, rowReadout u T⟩`, and the selected function reads either the row readout or the column
readout of `T`. -/
def evalFiberRoundingChoice {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2)
    (choice : ∀ b : F2, (DotFiber v b → Sign) ⊕ (DotFiber u b → Sign))
    (T : MatrixSpace p q) : Sign :=
  let b := dotProduct v (rowReadout u T)
  let z : DotFiber v b := ⟨rowReadout u T, rfl⟩
  let c : DotFiber u b := ⟨columnReadout T v,
    (dotProduct_rowReadout_eq_dotProduct_columnReadout u v T).symm⟩
  match choice b with
  | Sum.inl h => h z
  | Sum.inr h => h c

/-- Every bit-indexed row-or-column choice is the evaluation of a generalized cross. The four
cases are a pure row cross, a pure column cross, and the two orientations of a mixed cross. -/
theorem exists_cross_eq_evalFiberRoundingChoice {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q)
    (choice : ∀ b : F2, (DotFiber v.1 b → Sign) ⊕ (DotFiber u.1 b → Sign)) :
    ∃ G : Cross p q, ∀ T, G T = evalFiberRoundingChoice u.1 v.1 choice T := by
  classical
  have evalRow (T : MatrixSpace p q) (b : F2)
      (hbit : dotProduct v.1 (rowReadout u.1 T) = b)
      (h : DotFiber v.1 b → Sign) (hchoice : choice b = Sum.inl h) :
      evalFiberRoundingChoice u.1 v.1 choice T = h ⟨rowReadout u.1 T, hbit⟩ := by
    subst b
    unfold evalFiberRoundingChoice
    dsimp only
    rw [hchoice]
  have evalColumn (T : MatrixSpace p q) (b : F2)
      (hbit : dotProduct v.1 (rowReadout u.1 T) = b)
      (h : DotFiber u.1 b → Sign) (hchoice : choice b = Sum.inr h) :
      evalFiberRoundingChoice u.1 v.1 choice T =
        h ⟨columnReadout T v.1, by
          rw [← dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T]
          exact hbit⟩ := by
    subst b
    unfold evalFiberRoundingChoice
    dsimp only
    rw [hchoice]
  generalize hzero : choice 0 = choiceZero
  generalize hone : choice 1 = choiceOne
  rcases choiceZero with rowZero | columnZero
  · rcases choiceOne with rowOne | columnOne
    · let φ : (Fin q → F2) → Sign := fun z =>
        if hz : dotProduct v.1 z = 0 then rowZero ⟨z, hz⟩
        else rowOne ⟨z, (f2_eq_zero_or_one _).resolve_left hz⟩
      refine ⟨Cross.rowSketch u.1 φ, ?_⟩
      intro T
      rcases f2_eq_zero_or_one (dotProduct v.1 (rowReadout u.1 T)) with hbit | hbit
      · rw [evalRow T 0 hbit rowZero hzero]
        simp [φ, hbit]
      · rw [evalRow T 1 hbit rowOne hone]
        simp [φ, hbit]
    · let φ := extendDotFiberSign v.1 0 rowZero
      let ψ := extendDotFiberSign u.1 1 columnOne
      refine ⟨Cross.mixedCross u.1 v.1 u.2 v.2 0 φ ψ, ?_⟩
      intro T
      rcases f2_eq_zero_or_one (dotProduct v.1 (rowReadout u.1 T)) with hbit | hbit
      · rw [evalRow T 0 hbit rowZero hzero]
        simp [Cross.eval, extendDotFiberSign, φ, hbit]
      · have hcolumn : dotProduct u.1 (columnReadout T v.1) = 1 := by
          rw [← dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T]
          exact hbit
        rw [evalColumn T 1 hbit columnOne hone]
        simp [Cross.eval, extendDotFiberSign, ψ, hbit, hcolumn]
  · rcases choiceOne with rowOne | columnOne
    · let φ := extendDotFiberSign v.1 1 rowOne
      let ψ := extendDotFiberSign u.1 0 columnZero
      refine ⟨Cross.mixedCross u.1 v.1 u.2 v.2 1 φ ψ, ?_⟩
      intro T
      rcases f2_eq_zero_or_one (dotProduct v.1 (rowReadout u.1 T)) with hbit | hbit
      · have hcolumn : dotProduct u.1 (columnReadout T v.1) = 0 := by
          rw [← dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T]
          exact hbit
        rw [evalColumn T 0 hbit columnZero hzero]
        simp [Cross.eval, extendDotFiberSign, ψ, hbit, hcolumn]
      · rw [evalRow T 1 hbit rowOne hone]
        simp [Cross.eval, extendDotFiberSign, φ, hbit]
    · let ψ : (Fin p → F2) → Sign := fun c =>
        if hc : dotProduct u.1 c = 0 then columnZero ⟨c, hc⟩
        else columnOne ⟨c, (f2_eq_zero_or_one _).resolve_left hc⟩
      refine ⟨Cross.columnSketch v.1 ψ, ?_⟩
      intro T
      have hcompat := dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T
      rcases f2_eq_zero_or_one (dotProduct v.1 (rowReadout u.1 T)) with hbit | hbit
      · have hcolumn : dotProduct u.1 (columnReadout T v.1) = 0 := by
          rw [← hcompat]
          exact hbit
        rw [evalColumn T 0 hbit columnZero hzero]
        simp [ψ, hcolumn]
      · have hcolumn : dotProduct u.1 (columnReadout T v.1) = 1 := by
          rw [← hcompat]
          exact hbit
        rw [evalColumn T 1 hbit columnOne hone]
        simp [ψ, hcolumn]

/-- Global stable rounding (Phase K). If `0 ≤ d ≤ 1` and on each shared-bit fiber the sign
function `Z` on compatible pairs is `d`-close in `L²` to a row-fiber plus column-fiber sum, then
the pullback of `Z` to matrices is within Hamming distance `d + √(6d)` of a generalized
cross. -/
theorem exists_cross_hammingDistance_le_of_forall_bit_twoSet {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q)
    (Z : CompatibleRowColumn u.1 v.1 → Sign)
    (F : ∀ b : F2, DotFiber v.1 b → ℝ)
    (S : ∀ b : F2, DotFiber u.1 b → ℝ)
    (d : ℝ) (hd : 0 ≤ d) (hdOne : d ≤ 1)
    (herror : ∀ b : F2,
      Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
        ((Z pair.1 : ℝ) - F b (compatibleRowDotFiber u.1 v.1 b pair) -
          S b (compatibleColumnDotFiber u.1 v.1 b pair)) ^ 2) ≤ d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance
        (fun T => Z (rowColumnReadoutLinear u.1 v.1 T)) (fun T => G T) ≤
          d + Real.sqrt (6 * d) := by
  have hround : ∀ b : F2,
      ∃ choiceb : (DotFiber v.1 b → Sign) ⊕ (DotFiber u.1 b → Sign),
        hammingDistance (fun pair : CompatibleRowColumnAtBit u.1 v.1 b => Z pair.1)
          (evalFiberRoundingChoiceAtBit u.1 v.1 b choiceb) ≤
            d + Real.sqrt (6 * d) := by
    intro b
    rcases stable_twoSet_compatibleRowColumnAtBit
      u v b (F b) (S b) (fun pair => Z pair.1) d hd hdOne (herror b) with hrow | hcolumn
    · obtain ⟨h, hh⟩ := hrow
      exact ⟨Sum.inl h, hh⟩
    · obtain ⟨h, hh⟩ := hcolumn
      exact ⟨Sum.inr h, hh⟩
  choose choice hchoice using hround
  obtain ⟨G, hG⟩ := exists_cross_eq_evalFiberRoundingChoice u v choice
  refine ⟨G, ?_⟩
  let mismatch : CompatibleRowColumn u.1 v.1 → ℝ := fun pair =>
    if Z pair = evalFiberRoundingChoiceCompatible u.1 v.1 choice pair then 0 else 1
  have evalAtBit (b : F2) (pair : CompatibleRowColumnAtBit u.1 v.1 b) :
      evalFiberRoundingChoiceCompatible u.1 v.1 choice pair.1 =
        evalFiberRoundingChoiceAtBit u.1 v.1 b (choice b) pair := by
    cases pair with
    | mk pair hbit =>
      cases hbit
      unfold evalFiberRoundingChoiceCompatible
      dsimp only
  have evalAtReadout (T : MatrixSpace p q) :
      evalFiberRoundingChoiceCompatible u.1 v.1 choice
          (rowColumnReadoutLinear u.1 v.1 T) =
        evalFiberRoundingChoice u.1 v.1 choice T := by
    rfl
  have hmatrix :
      hammingDistance
          (fun T => Z (rowColumnReadoutLinear u.1 v.1 T)) (fun T => G T) =
        Probability.avg mismatch := by
    unfold hammingDistance
    simp_rw [hG]
    have hfun : (fun T : MatrixSpace p q =>
        if Z (rowColumnReadoutLinear u.1 v.1 T) =
            evalFiberRoundingChoice u.1 v.1 choice T then 0 else (1 : ℝ)) =
        fun T => mismatch (rowColumnReadoutLinear u.1 v.1 T) := by
      funext T
      unfold mismatch
      rw [evalAtReadout]
    rw [hfun]
    exact avg_comp_rowColumnReadout u v mismatch
  have hconditional (b : F2) :
      Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b => mismatch pair.1) =
        hammingDistance (fun pair : CompatibleRowColumnAtBit u.1 v.1 b => Z pair.1)
          (evalFiberRoundingChoiceAtBit u.1 v.1 b (choice b)) := by
    unfold hammingDistance
    apply Probability.avg_eq_of_const
    intro pair
    unfold mismatch
    rw [evalAtBit]
  rw [hmatrix, avg_compatibleRowColumn_eq_half_add_half]
  rw [hconditional 0, hconditional 1]
  linarith [hchoice 0, hchoice 1]

/-- Matrix-level fiber-product rounding (Phase K). If `0 ≤ d ≤ 1/2` and a sign function `g`
satisfies `E[(g T - F(rowReadout u T) - S(columnReadout T v))²] ≤ d²`, then `g` is within
Hamming distance `d² + 2d + √(12d)` of a generalized cross. The term `d²` bounds the distance
from `g` to the rounded sign of `F + S` on compatible pairs; the rest is the global stable
rounding at radius `2d`. -/
theorem exists_cross_hammingDistance_le_of_matrix_twoSet {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q)
    (g : MatrixSpace p q → Sign)
    (F : (Fin q → F2) → ℝ) (S : (Fin p → F2) → ℝ)
    (d : ℝ) (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (herror : Probability.avg (fun T : MatrixSpace p q =>
      ((g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1)) ^ 2) ≤ d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T => G T) ≤
        d ^ 2 + 2 * d + Real.sqrt (12 * d) := by
  let Z : CompatibleRowColumn u.1 v.1 → Sign := fun pair =>
    roundSign (F pair.1.1 + S pair.1.2)
  let roundedError : CompatibleRowColumn u.1 v.1 → ℝ := fun pair =>
    ((Z pair : ℝ) - F pair.1.1 - S pair.1.2) ^ 2
  have hroundedPointwise (T : MatrixSpace p q) :
      roundedError (rowColumnReadoutLinear u.1 v.1 T) ≤
        ((g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1)) ^ 2 := by
    unfold roundedError Z
    change
      (((roundSign (F (rowReadout u.1 T) + S (columnReadout T v.1)) : Sign) : ℝ) -
          F (rowReadout u.1 T) - S (columnReadout T v.1)) ^ 2 ≤
        ((g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1)) ^ 2
    have hnearest := sq_sub_roundSign_le_sq_sub_sign (g T)
      (F (rowReadout u.1 T) + S (columnReadout T v.1))
    nlinarith [hnearest]
  have hroundedGlobal : Probability.avg roundedError ≤ d ^ 2 := by
    rw [← avg_comp_rowColumnReadout u v roundedError]
    exact (Probability.avg_le_avg hroundedPointwise).trans herror
  have hsplit := avg_compatibleRowColumn_eq_half_add_half u v roundedError
  let : Nonempty (CompatibleRowColumnAtBit u.1 v.1 0) := by
    obtain ⟨z⟩ := nonempty_dotFiber v 0
    obtain ⟨c⟩ := nonempty_dotFiber u 0
    exact ⟨⟨compatibleRowColumnOfDotFibers u.1 v.1 0 (z, c), z.2⟩⟩
  let : Nonempty (CompatibleRowColumnAtBit u.1 v.1 1) := by
    obtain ⟨z⟩ := nonempty_dotFiber v 1
    obtain ⟨c⟩ := nonempty_dotFiber u 1
    exact ⟨⟨compatibleRowColumnOfDotFibers u.1 v.1 1 (z, c), z.2⟩⟩
  have hzeroNonneg :
      0 ≤ Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 0 =>
        roundedError pair.1) := by
    apply Probability.avg_nonneg
    intro pair
    unfold roundedError
    positivity
  have honeNonneg :
      0 ≤ Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 1 =>
        roundedError pair.1) := by
    apply Probability.avg_nonneg
    intro pair
    unfold roundedError
    positivity
  have hconditional (b : F2) :
      Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
        ((Z pair.1 : ℝ) - F (compatibleRowDotFiber u.1 v.1 b pair).1 -
          S (compatibleColumnDotFiber u.1 v.1 b pair).1) ^ 2) ≤ (2 * d) ^ 2 := by
    change Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b =>
      roundedError pair.1) ≤ (2 * d) ^ 2
    rcases f2_eq_zero_or_one b with rfl | rfl
    · nlinarith [sq_nonneg d]
    · nlinarith [sq_nonneg d]
  have hdTwo : 0 ≤ 2 * d := by positivity
  have hdTwoOne : 2 * d ≤ 1 := by linarith
  obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_of_forall_bit_twoSet
    u v Z (fun _ z => F z.1) (fun _ c => S c.1) (2 * d) hdTwo hdTwoOne hconditional
  refine ⟨G, ?_⟩
  have hroundDistance :
      hammingDistance g (fun T => Z (rowColumnReadoutLinear u.1 v.1 T)) ≤ d ^ 2 := by
    unfold hammingDistance
    apply le_trans (Probability.avg_le_avg ?_) herror
    intro T
    by_cases hsame : g T = Z (rowColumnReadoutLinear u.1 v.1 T)
    · rw [ite_eq_left hsame]
      positivity
    · rw [ite_eq_right hsame]
      have hne : g T ≠ roundSign
          (F (rowReadout u.1 T) + S (columnReadout T v.1)) := by
        exact hsame
      have hone := one_le_abs_sub_roundSign_of_ne (g T)
        (F (rowReadout u.1 T) + S (columnReadout T v.1)) hne
      have hone' :
          1 ≤ |(g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1)| := by
        rw [show (g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1) =
          (g T : ℝ) - (F (rowReadout u.1 T) + S (columnReadout T v.1)) by ring]
        exact hone
      have hsquare :
          1 ≤ ((g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1)) ^ 2 := by
        have honeSq :
            1 ≤ |(g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1)| ^ 2 := by
          nlinarith [sq_nonneg
            (|(g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1)| - 1)]
        rw [sq_abs] at honeSq
        exact honeSq
      exact hsquare
  have htriangle := hammingDistance_triangle g
    (fun T => Z (rowColumnReadoutLinear u.1 v.1 T)) (fun T => G T)
  have hsqrt : Real.sqrt (6 * (2 * d)) = Real.sqrt (12 * d) := by
    congr 1
    ring
  rw [hsqrt] at hG
  linarith

end
end Grassmann.BilinearForms
