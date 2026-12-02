import PCP.BSVW03.ThreeProver.Theorem61Circuit
import PCP.BSVW03.Structured.ConstraintCompleteness
import PCP.BSVW03.Structured.ConstraintSurface
import PCP.BSVW03.LocallyTestableCodes
import PCP.BGHSV04.General.Parameters.FieldAtExponent
import PCP.BGHSV04.Claim85.AGHPBinary

/-!
# Explicit parameters for BSVW Theorem 6.1

This file fixes the block dimension, binary extension field, honest degree and grouped-surface
degree used by the three-prover family of BSVW03 (Ben-Sasson, Sudan, Vadhan, Wigderson),
Theorem 6.1, together with the small-bias direction set (`theorem61Direction`) and line system
(`theorem61LineSystem`) of its low-degree test. The field margin is deliberately generous but only
polylogarithmic in the block parameters, so it leaves the paper's randomness exponent unchanged.
The main numerical result is `theorem61_soundnessBudget`: the three error terms of the structured
verifier fit below the gap `1 - δ`.
-/

namespace PCP.BSVW03
section

open PCP.BGHSV04
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- The paper's integer block dimension, stabilized away from zero. -/
def theorem61BlockDimension (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (sqrtLog n))

/-- The number of bits in one blocked route coordinate. -/
def theorem61BlockHeight (n : ℕ) : ℕ :=
  blockHeight (theorem61BlockDimension n) (theorem61ThreeSATGateCount n)

/-- A common base controlling both discrete block parameters. -/
def theorem61MarginBase (n : ℕ) : ℕ :=
  (theorem61BlockDimension n + 1) * (theorem61BlockHeight n + 1)

/-- Polylogarithmic field overhead.  Its twentieth power margin absorbs every degree and
small-bias side condition in the structured outer theorem. -/
def theorem61FieldOverhead (n : ℕ) : ℕ :=
  300 + 20 * Nat.clog 2 (theorem61MarginBase n)

/-- The binary extension degree of the outer verifier's field. -/
def theorem61FieldBits (n : ℕ) : ℕ :=
  theorem61BlockHeight n + theorem61FieldOverhead n

/-- The single field used by the circuit arithmetization, low-degree test and surface test. -/
abbrev Theorem61Field (n : ℕ) : Type :=
  GaloisField 2 (theorem61FieldBits n)

noncomputable instance theorem61FieldDecidableEq (n : ℕ) : DecidableEq (Theorem61Field n) :=
  Classical.decEq _

/-- The number of layers in the canonical routed circuit. -/
def theorem61LayerCount (n : ℕ) : ℕ :=
  5 * blockedRouteDimension (theorem61BlockDimension n)
    (theorem61ThreeSATGateCount n)

/-- A uniform degree containing the honest bundled polynomial. -/
def theorem61Degree (n : ℕ) : ℕ :=
  theorem61LayerCount n * (2 * theorem61BlockDimension n + 3) +
    117 * theorem61BlockDimension n * 2 ^ theorem61BlockHeight n

/-- The number of affine lines in one grouped structured-constraint surface. -/
def theorem61SurfaceLineCount (n : ℕ) : ℕ :=
  structuredConstraintSurfaceLineCount
    (theorem61LayerCount n) (theorem61BlockDimension n)

/-- The degree of an honest grouped-surface restriction. -/
def theorem61SurfaceDegree (n : ℕ) : ℕ :=
  theorem61Degree n * theorem61SurfaceLineCount n

theorem theorem61BlockDimension_pos (n : ℕ) : 0 < theorem61BlockDimension n := by
  unfold theorem61BlockDimension
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem theorem61BlockHeight_pos (n : ℕ) : 0 < theorem61BlockHeight n := by
  exact blockHeight_pos (theorem61BlockDimension_pos n) _

theorem theorem61FieldOverhead_ge (n : ℕ) : 300 ≤ theorem61FieldOverhead n := by
  simp [theorem61FieldOverhead]

theorem theorem61FieldOverhead_pos (n : ℕ) : 0 < theorem61FieldOverhead n := by
  exact lt_of_lt_of_le (by norm_num) (theorem61FieldOverhead_ge n)

theorem theorem61FieldBits_pos (n : ℕ) : 0 < theorem61FieldBits n := by
  unfold theorem61FieldBits
  exact Nat.add_pos_right _ (theorem61FieldOverhead_pos n)

theorem theorem61BlockHeight_le_fieldBits (n : ℕ) :
    theorem61BlockHeight n ≤ theorem61FieldBits n := by
  unfold theorem61FieldBits
  omega

theorem theorem61_four_le_fieldBits (n : ℕ) : 4 ≤ theorem61FieldBits n := by
  unfold theorem61FieldBits
  have := theorem61FieldOverhead_ge n
  omega

theorem theorem61Field_card (n : ℕ) :
    Fintype.card (Theorem61Field n) = 2 ^ theorem61FieldBits n := by
  exact galoisField_binary_card (ne_of_gt (theorem61FieldBits_pos n))

theorem theorem61Field_card_split (n : ℕ) :
    Fintype.card (Theorem61Field n) =
      2 ^ theorem61BlockHeight n * 2 ^ theorem61FieldOverhead n := by
  rw [theorem61Field_card]
  exact pow_add _ _ _

theorem theorem61Field_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (Theorem61Field n) = theorem61FieldBits n := by
  exact GaloisField.finrank 2 (ne_of_gt (theorem61FieldBits_pos n))

theorem theorem61MarginBase_pos (n : ℕ) : 0 < theorem61MarginBase n := by
  unfold theorem61MarginBase
  positivity

theorem theorem61BlockDimension_succ_le_marginBase (n : ℕ) :
    theorem61BlockDimension n + 1 ≤ theorem61MarginBase n := by
  unfold theorem61MarginBase
  have hh : 1 ≤ theorem61BlockHeight n + 1 := by omega
  simpa using Nat.mul_le_mul_left (theorem61BlockDimension n + 1) hh

theorem theorem61BlockHeight_succ_le_marginBase (n : ℕ) :
    theorem61BlockHeight n + 1 ≤ theorem61MarginBase n := by
  unfold theorem61MarginBase
  have hm : 1 ≤ theorem61BlockDimension n + 1 := by omega
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left (theorem61BlockHeight n + 1) hm

theorem theorem61_clog_marginBase_le (n : ℕ) :
    Nat.clog 2 (theorem61MarginBase n) ≤ theorem61MarginBase n := by
  apply Nat.clog_le_of_le_pow
  exact Nat.le_of_lt Nat.lt_two_pow_self

/-- The extra field factor contains a twentieth power of both block parameters. -/
theorem theorem61FieldOverhead_power_margin (n : ℕ) :
    2 ^ 300 * theorem61MarginBase n ^ 20 ≤ 2 ^ theorem61FieldOverhead n := by
  have hx : theorem61MarginBase n ≤
      2 ^ Nat.clog 2 (theorem61MarginBase n) := Nat.le_pow_clog (by norm_num) _
  have hxpow := Nat.pow_le_pow_left hx 20
  rw [theorem61FieldOverhead, pow_add]
  calc
    2 ^ 300 * theorem61MarginBase n ^ 20 ≤
        2 ^ 300 * (2 ^ Nat.clog 2 (theorem61MarginBase n)) ^ 20 :=
      Nat.mul_le_mul_left _ hxpow
    _ = 2 ^ 300 * 2 ^ (20 * Nat.clog 2 (theorem61MarginBase n)) := by
      rw [← pow_mul]
      congr 2
      omega

theorem theorem61FieldBits_le_marginBase (n : ℕ) :
    theorem61FieldBits n ≤ 321 * theorem61MarginBase n := by
  have hh : theorem61BlockHeight n ≤ theorem61MarginBase n :=
    le_trans (Nat.le_succ _) (theorem61BlockHeight_succ_le_marginBase n)
  have hq := theorem61_clog_marginBase_le n
  have hx : 1 ≤ theorem61MarginBase n := theorem61MarginBase_pos n
  unfold theorem61FieldBits theorem61FieldOverhead
  nlinarith

/-- One field-overhead factor dominates every polynomial coefficient used in the soundness
budget. -/
theorem theorem61BudgetPolynomial_le_fieldOverhead (n : ℕ) :
    42064 * theorem61MarginBase n ^ 4 ≤ 2 ^ theorem61FieldOverhead n := by
  have hx : 1 ≤ theorem61MarginBase n := theorem61MarginBase_pos n
  have hxpow : theorem61MarginBase n ^ 4 ≤ theorem61MarginBase n ^ 20 := by
    exact Nat.pow_le_pow_right hx (by norm_num)
  have hcoeff : 42064 ≤ 2 ^ 300 := by
    calc
      42064 ≤ 2 ^ 16 := by norm_num
      _ ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  exact (Nat.mul_le_mul hcoeff hxpow).trans
    (theorem61FieldOverhead_power_margin n)

/-- Every coefficient/power below the fixed twentieth-power margin is absorbed by the field
overhead. -/
theorem theorem61Polynomial_le_fieldOverhead (n : ℕ) {c k : ℕ}
    (hc : c ≤ 2 ^ 300) (hk : k ≤ 20) :
    c * theorem61MarginBase n ^ k ≤ 2 ^ theorem61FieldOverhead n := by
  have hx : 1 ≤ theorem61MarginBase n := theorem61MarginBase_pos n
  have hxpow : theorem61MarginBase n ^ k ≤ theorem61MarginBase n ^ 20 :=
    Nat.pow_le_pow_right hx hk
  exact (Nat.mul_le_mul hc hxpow).trans (theorem61FieldOverhead_power_margin n)

/-- The padded route has the exact factorization used by the structured arithmetization. -/
theorem theorem61RouteFactorization (n : ℕ) (phi : PCP.SizedThreeSAT n) :
    theorem61BlockDimension n * theorem61BlockHeight n =
      RouteDimension
        (blockPaddedTranslatedCircuit (theorem61BlockDimension n)
          (theorem61CircuitValueInput phi).2.1 (theorem61CircuitValueInput phi).1.2) := by
  exact blockPaddedTranslatedCircuit_blockFactorization
    (theorem61BlockDimension n) (theorem61BlockDimension_pos n)
    (theorem61CircuitValueInput phi)

theorem theorem61LayerCount_eq (n : ℕ) :
    theorem61LayerCount n =
      5 * (theorem61BlockDimension n * theorem61BlockHeight n) := by
  rfl

theorem theorem61LayerCount_pos (n : ℕ) : 0 < theorem61LayerCount n := by
  rw [theorem61LayerCount_eq]
  exact Nat.mul_pos (by norm_num) <|
    Nat.mul_pos (theorem61BlockDimension_pos n) (theorem61BlockHeight_pos n)

theorem theorem61LayerCount_le_marginBase (n : ℕ) :
    theorem61LayerCount n ≤ 5 * theorem61MarginBase n := by
  rw [theorem61LayerCount_eq]
  unfold theorem61MarginBase
  gcongr <;> omega

theorem theorem61SurfaceLineCount_le_marginBase (n : ℕ) :
    theorem61SurfaceLineCount n ≤ 16 * theorem61MarginBase n ^ 2 := by
  have hx : 1 ≤ theorem61MarginBase n := theorem61MarginBase_pos n
  have hl := theorem61LayerCount_le_marginBase n
  have hm : theorem61BlockDimension n ≤ theorem61MarginBase n :=
    le_trans (Nat.le_succ _) (theorem61BlockDimension_succ_le_marginBase n)
  have hlm : theorem61LayerCount n * theorem61BlockDimension n ≤
      5 * theorem61MarginBase n ^ 2 := by
    calc
      theorem61LayerCount n * theorem61BlockDimension n ≤
          (5 * theorem61MarginBase n) * theorem61MarginBase n :=
        Nat.mul_le_mul hl hm
      _ = 5 * theorem61MarginBase n ^ 2 := by ring
  have htwolm : 2 * theorem61LayerCount n * theorem61BlockDimension n ≤
      10 * theorem61MarginBase n ^ 2 := by
    calc
      2 * theorem61LayerCount n * theorem61BlockDimension n =
          2 * (theorem61LayerCount n * theorem61BlockDimension n) := by ring
      _ ≤ 2 * (5 * theorem61MarginBase n ^ 2) := Nat.mul_le_mul_left _ hlm
      _ = 10 * theorem61MarginBase n ^ 2 := by ring
  have hx2 : theorem61MarginBase n ≤ theorem61MarginBase n ^ 2 := by
    nlinarith
  unfold theorem61SurfaceLineCount structuredConstraintSurfaceLineCount
  omega

theorem card_structuredConstraintNode_theorem61 (n : ℕ) :
    Fintype.card
        (StructuredConstraintNode (theorem61LayerCount n) (theorem61BlockDimension n)) =
      theorem61LayerCount n * (2 * theorem61BlockDimension n + 3) := by
  simp [StructuredConstraintNode]
  ring

theorem theorem61Degree_le_marginBase (n : ℕ) :
    theorem61Degree n ≤
      142 * theorem61MarginBase n ^ 2 * 2 ^ theorem61BlockHeight n := by
  have hx : 1 ≤ theorem61MarginBase n := theorem61MarginBase_pos n
  have hl := theorem61LayerCount_le_marginBase n
  have hm : theorem61BlockDimension n ≤ theorem61MarginBase n :=
    le_trans (Nat.le_succ _) (theorem61BlockDimension_succ_le_marginBase n)
  have hfactor : 2 * theorem61BlockDimension n + 3 ≤ 5 * theorem61MarginBase n := by
    nlinarith
  have hfirst : theorem61LayerCount n * (2 * theorem61BlockDimension n + 3) ≤
      25 * theorem61MarginBase n ^ 2 := by
    calc
      theorem61LayerCount n * (2 * theorem61BlockDimension n + 3) ≤
          (5 * theorem61MarginBase n) * (5 * theorem61MarginBase n) :=
        Nat.mul_le_mul hl hfactor
      _ = 25 * theorem61MarginBase n ^ 2 := by ring
  have hsecond : 117 * theorem61BlockDimension n * 2 ^ theorem61BlockHeight n ≤
      117 * theorem61MarginBase n ^ 2 * 2 ^ theorem61BlockHeight n := by
    gcongr
    nlinarith
  have hpow : 1 ≤ 2 ^ theorem61BlockHeight n := Nat.one_le_two_pow
  unfold theorem61Degree
  nlinarith

theorem theorem61SurfaceDegree_le_marginBase (n : ℕ) :
    theorem61SurfaceDegree n ≤
      2272 * theorem61MarginBase n ^ 4 * 2 ^ theorem61BlockHeight n := by
  unfold theorem61SurfaceDegree
  calc
    theorem61Degree n * theorem61SurfaceLineCount n ≤
        (142 * theorem61MarginBase n ^ 2 * 2 ^ theorem61BlockHeight n) *
          (16 * theorem61MarginBase n ^ 2) :=
      Nat.mul_le_mul (theorem61Degree_le_marginBase n)
        (theorem61SurfaceLineCount_le_marginBase n)
    _ = 2272 * theorem61MarginBase n ^ 4 * 2 ^ theorem61BlockHeight n := by ring

/-- The three rational losses in the structured soundness theorem share this numerator. -/
def theorem61BudgetNumerator (n : ℕ) : ℕ :=
  (theorem61BlockDimension n + 1) * (theorem61SurfaceLineCount n - 1) +
    116 * theorem61Degree n +
    (theorem61SurfaceDegree n + theorem61Degree n * theorem61SurfaceLineCount n)

theorem theorem61BudgetNumerator_le_marginBase (n : ℕ) :
    theorem61BudgetNumerator n ≤
      21032 * theorem61MarginBase n ^ 4 * 2 ^ theorem61BlockHeight n := by
  have hx : 1 ≤ theorem61MarginBase n := theorem61MarginBase_pos n
  have hm : theorem61BlockDimension n + 1 ≤ theorem61MarginBase n :=
    theorem61BlockDimension_succ_le_marginBase n
  have hL := theorem61SurfaceLineCount_le_marginBase n
  have hfirst : (theorem61BlockDimension n + 1) *
      (theorem61SurfaceLineCount n - 1) ≤ 16 * theorem61MarginBase n ^ 3 := by
    calc
      _ ≤ theorem61MarginBase n * (16 * theorem61MarginBase n ^ 2) :=
        Nat.mul_le_mul hm ((Nat.sub_le _ _).trans hL)
      _ = 16 * theorem61MarginBase n ^ 3 := by ring
  have hdegree := theorem61Degree_le_marginBase n
  have hsecond : 116 * theorem61Degree n ≤
      16472 * theorem61MarginBase n ^ 2 * 2 ^ theorem61BlockHeight n := by
    calc
      _ ≤ 116 * (142 * theorem61MarginBase n ^ 2 *
          2 ^ theorem61BlockHeight n) := Nat.mul_le_mul_left _ hdegree
      _ = _ := by ring
  have hthird : theorem61SurfaceDegree n +
      theorem61Degree n * theorem61SurfaceLineCount n ≤
        4544 * theorem61MarginBase n ^ 4 * 2 ^ theorem61BlockHeight n := by
    rw [theorem61SurfaceDegree]
    have hprod := theorem61SurfaceDegree_le_marginBase n
    nlinarith
  have hx34 : theorem61MarginBase n ^ 3 ≤ theorem61MarginBase n ^ 4 := by
    exact Nat.pow_le_pow_right hx (by norm_num)
  have hx24 : theorem61MarginBase n ^ 2 ≤ theorem61MarginBase n ^ 4 := by
    exact Nat.pow_le_pow_right hx (by norm_num)
  have hpow : 1 ≤ 2 ^ theorem61BlockHeight n := Nat.one_le_two_pow
  unfold theorem61BudgetNumerator
  nlinarith

/-- Twice the complete collision/sampler numerator fits in the field. -/
theorem theorem61_two_mul_budgetNumerator_le_field (n : ℕ) :
    2 * theorem61BudgetNumerator n ≤ Fintype.card (Theorem61Field n) := by
  have hbudget := theorem61BudgetNumerator_le_marginBase n
  have hoverhead := theorem61BudgetPolynomial_le_fieldOverhead n
  rw [theorem61Field_card_split]
  calc
    2 * theorem61BudgetNumerator n ≤
        42064 * theorem61MarginBase n ^ 4 * 2 ^ theorem61BlockHeight n := by
      nlinarith
    _ ≤ 2 ^ theorem61FieldOverhead n * 2 ^ theorem61BlockHeight n := by
      exact Nat.mul_le_mul_right _ hoverhead
    _ = 2 ^ theorem61BlockHeight n * 2 ^ theorem61FieldOverhead n := by ring

theorem theorem61_five_mul_degree_le_field (n : ℕ) :
    5 * theorem61Degree n ≤ Fintype.card (Theorem61Field n) := by
  have hdegree := theorem61Degree_le_marginBase n
  have hpoly : 710 * theorem61MarginBase n ^ 2 ≤
      2 ^ theorem61FieldOverhead n := by
    apply theorem61Polynomial_le_fieldOverhead n (k := 2) (by
      calc
        710 ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)
  rw [theorem61Field_card_split]
  calc
    5 * theorem61Degree n ≤
        710 * theorem61MarginBase n ^ 2 * 2 ^ theorem61BlockHeight n := by
      nlinarith
    _ ≤ 2 ^ theorem61FieldOverhead n * 2 ^ theorem61BlockHeight n :=
      Nat.mul_le_mul_right _ hpoly
    _ = 2 ^ theorem61BlockHeight n * 2 ^ theorem61FieldOverhead n := by ring

theorem theorem61_six_mul_dimension_degree_le_field (n : ℕ) :
    6 * ((theorem61BlockDimension n + 1) * theorem61Degree n) ≤
      Fintype.card (Theorem61Field n) := by
  have hdegree := theorem61Degree_le_marginBase n
  have hm := theorem61BlockDimension_succ_le_marginBase n
  have hprod : (theorem61BlockDimension n + 1) * theorem61Degree n ≤
      142 * theorem61MarginBase n ^ 3 * 2 ^ theorem61BlockHeight n := by
    calc
      _ ≤ theorem61MarginBase n *
          (142 * theorem61MarginBase n ^ 2 * 2 ^ theorem61BlockHeight n) :=
        Nat.mul_le_mul hm hdegree
      _ = 142 * theorem61MarginBase n ^ 3 * 2 ^ theorem61BlockHeight n := by ring
  have hpoly : 852 * theorem61MarginBase n ^ 3 ≤
      2 ^ theorem61FieldOverhead n := by
    apply theorem61Polynomial_le_fieldOverhead n (k := 3) (by
      calc
        852 ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)
  rw [theorem61Field_card_split]
  calc
    6 * ((theorem61BlockDimension n + 1) * theorem61Degree n) ≤
        852 * theorem61MarginBase n ^ 3 * 2 ^ theorem61BlockHeight n := by
      nlinarith
    _ ≤ 2 ^ theorem61FieldOverhead n * 2 ^ theorem61BlockHeight n :=
      Nat.mul_le_mul_right _ hpoly
    _ = 2 ^ theorem61BlockHeight n * 2 ^ theorem61FieldOverhead n := by ring

theorem theorem61_largeField_nat (n : ℕ) :
    2 ^ 100 * (theorem61BlockDimension n + 1) * theorem61FieldBits n ≤
      Fintype.card (Theorem61Field n) := by
  have hm := theorem61BlockDimension_succ_le_marginBase n
  have hf := theorem61FieldBits_le_marginBase n
  have hmf : (theorem61BlockDimension n + 1) * theorem61FieldBits n ≤
      321 * theorem61MarginBase n ^ 2 := by
    calc
      _ ≤ theorem61MarginBase n * (321 * theorem61MarginBase n) := Nat.mul_le_mul hm hf
      _ = 321 * theorem61MarginBase n ^ 2 := by ring
  have hcoeff : 2 ^ 100 * 321 ≤ 2 ^ 300 := by
    calc
      2 ^ 100 * 321 ≤ 2 ^ 100 * 2 ^ 9 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ 109 := by rw [← pow_add]
      _ ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hpoly : (2 ^ 100 * 321) * theorem61MarginBase n ^ 2 ≤
      2 ^ theorem61FieldOverhead n :=
    theorem61Polynomial_le_fieldOverhead n hcoeff (by norm_num)
  have hnat : 2 ^ 100 * ((theorem61BlockDimension n + 1) * theorem61FieldBits n) ≤
      (2 ^ 100 * 321) * theorem61MarginBase n ^ 2 := by
    calc
      _ ≤ 2 ^ 100 * (321 * theorem61MarginBase n ^ 2) :=
        Nat.mul_le_mul_left _ hmf
      _ = _ := by ring
  rw [theorem61Field_card_split]
  calc
    2 ^ 100 * (theorem61BlockDimension n + 1) * theorem61FieldBits n =
        2 ^ 100 * ((theorem61BlockDimension n + 1) * theorem61FieldBits n) := by ring
    _ ≤ (2 ^ 100 * 321) * theorem61MarginBase n ^ 2 := hnat
    _ ≤ 2 ^ theorem61FieldOverhead n := hpoly
    _ ≤ 2 ^ theorem61BlockHeight n * 2 ^ theorem61FieldOverhead n := by
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem theorem61_fieldBitSize (n : ℕ) :
    fieldBitSize (Theorem61Field n) = (theorem61FieldBits n : ℝ) := by
  unfold fieldBitSize
  rw [theorem61Field_card]
  push_cast
  rw [Real.logb_pow]
  simp

theorem theorem61_largeField (n : ℕ) :
    2 ^ 100 * (((theorem61BlockDimension n + 1 : ℕ) : ℝ) *
        fieldBitSize (Theorem61Field n)) ≤
      (Fintype.card (Theorem61Field n) : ℝ) := by
  rw [theorem61_fieldBitSize]
  have hcast : ((2 ^ 100 * (theorem61BlockDimension n + 1) *
      theorem61FieldBits n : ℕ) : ℝ) ≤
      (Fintype.card (Theorem61Field n) : ℝ) := by
    exact_mod_cast theorem61_largeField_nat n
  push_cast at hcast
  norm_num at hcast ⊢
  simpa [mul_assoc] using hcast

theorem constantGateType_card_le_theorem61Field (n : ℕ) :
    Fintype.card ConstantGateType ≤ Fintype.card (Theorem61Field n) := by
  rw [constantGateType_card_eq, theorem61Field_card_split]
  have he : 300 ≤ theorem61FieldOverhead n := theorem61FieldOverhead_ge n
  have hpow : 2 ^ 7 ≤ 2 ^ theorem61FieldOverhead n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hright : 2 ^ theorem61FieldOverhead n ≤
      2 ^ theorem61BlockHeight n * 2 ^ theorem61FieldOverhead n :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  norm_num at hpow ⊢
  omega

theorem card_structuredConstraintNode_le_theorem61Field (n : ℕ) :
    Fintype.card
        (StructuredConstraintNode (theorem61LayerCount n) (theorem61BlockDimension n)) ≤
      Fintype.card (Theorem61Field n) := by
  rw [card_structuredConstraintNode_theorem61]
  have hl := theorem61LayerCount_le_marginBase n
  have hm : 2 * theorem61BlockDimension n + 3 ≤ 5 * theorem61MarginBase n := by
    have hx := theorem61MarginBase_pos n
    have hm' := theorem61BlockDimension_succ_le_marginBase n
    nlinarith
  have hprod : theorem61LayerCount n * (2 * theorem61BlockDimension n + 3) ≤
      25 * theorem61MarginBase n ^ 2 := by
    calc
      _ ≤ (5 * theorem61MarginBase n) * (5 * theorem61MarginBase n) :=
        Nat.mul_le_mul hl hm
      _ = 25 * theorem61MarginBase n ^ 2 := by ring
  have hpoly : 25 * theorem61MarginBase n ^ 2 ≤ 2 ^ theorem61FieldOverhead n := by
    apply theorem61Polynomial_le_fieldOverhead n (k := 2) (by
      calc
        25 ≤ 2 ^ 5 := by norm_num
        _ ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)
  rw [theorem61Field_card_split]
  exact hprod.trans <| hpoly.trans <|
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem card_structuredConstraintSurfaceLine_le_theorem61Field (n : ℕ) :
    Fintype.card
        (StructuredConstraintSurfaceLine (theorem61LayerCount n)
          (theorem61BlockDimension n)) ≤ Fintype.card (Theorem61Field n) := by
  rw [card_structuredConstraintSurfaceLine]
  have hL := theorem61SurfaceLineCount_le_marginBase n
  have hpoly : 16 * theorem61MarginBase n ^ 2 ≤ 2 ^ theorem61FieldOverhead n := by
    apply theorem61Polynomial_le_fieldOverhead n (k := 2) (by
      calc
        16 ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num)
  rw [theorem61Field_card_split]
  exact hL.trans <| hpoly.trans <|
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- The injective first-coordinate labels used by the bundled local polynomial. -/
noncomputable def theorem61NodeEmbedding (n : ℕ) :
    StructuredConstraintNode (theorem61LayerCount n) (theorem61BlockDimension n) ↪
      Theorem61Field n :=
  (Function.Embedding.nonempty_of_card_le
    (card_structuredConstraintNode_le_theorem61Field n)).some

/-- The injective tags of all grouped affine lines on a constraint surface. -/
noncomputable def theorem61SurfaceLineEmbedding (n : ℕ) :
    StructuredConstraintSurfaceLine (theorem61LayerCount n) (theorem61BlockDimension n) ↪
      Theorem61Field n :=
  (Function.Embedding.nonempty_of_card_le
    (card_structuredConstraintSurfaceLine_le_theorem61Field n)).some

/-- The canonical binary basis of the selected extension field. -/
noncomputable def theorem61Basis (n : ℕ) :
    Module.Basis (Fin (theorem61FieldBits n)) (ZMod 2) (Theorem61Field n) :=
  Module.finBasisOfFinrankEq (ZMod 2) (Theorem61Field n) (theorem61Field_finrank n)

/-- The fixed robust-gap parameter fed to the structured outer theorem. -/
def theorem61Delta : ℝ := 1 / 2 ^ 42

theorem theorem61Delta_pos : 0 < theorem61Delta := by
  norm_num [theorem61Delta]

theorem theorem61Delta_le_one : theorem61Delta ≤ 1 := by
  norm_num [theorem61Delta]

/-! ## The AGHP direction schedule

The directions of the low-degree test come from the small-bias construction of Alon, Goldreich,
Håstad and Peralta (AGHP): the seed `(a, b) ∈ GF(2^r) × GF(2^r)` gives the binary vector
`i ↦ Tr(b · aⁱ)` (`traceEvaluationDirection`). -/

/-- The bias required by the augmented low-degree theorem, at equality. -/
def theorem61Bias (n : ℕ) : ℝ :=
  1 / (2 ^ 100 * (((theorem61BlockDimension n + 1 : ℕ) : ℝ) *
    (theorem61FieldBits n : ℝ)))

theorem theorem61Bias_pos (n : ℕ) : 0 < theorem61Bias n := by
  unfold theorem61Bias
  have hm : (0 : ℝ) < theorem61BlockDimension n + 1 := by positivity
  have hf : (0 : ℝ) < theorem61FieldBits n := by
    exact_mod_cast theorem61FieldBits_pos n
  positivity

theorem theorem61Bias_le_required (n : ℕ) :
    theorem61Bias n ≤
      1 / (2 ^ 100 * (((theorem61BlockDimension n + 1 : ℕ) : ℝ) *
        fieldBitSize (Theorem61Field n))) := by
  rw [theorem61_fieldBitSize]
  simp [theorem61Bias]

theorem theorem61BinaryDimension_le_marginBase (n : ℕ) :
    (theorem61BlockDimension n + 1) * theorem61FieldBits n ≤
      321 * theorem61MarginBase n ^ 2 := by
  have hm := theorem61BlockDimension_succ_le_marginBase n
  have hf := theorem61FieldBits_le_marginBase n
  calc
    _ ≤ theorem61MarginBase n * (321 * theorem61MarginBase n) := Nat.mul_le_mul hm hf
    _ = 321 * theorem61MarginBase n ^ 2 := by ring

/-- The AGHP seed carrier fits strictly inside the ambient direction space. -/
theorem theorem61AGHPLarge_nat (n : ℕ) :
    4 * (2 ^ 100 *
          ((theorem61BlockDimension n + 1) * theorem61FieldBits n) ^ 2 + 1) ^ 2 <
      Fintype.card (Theorem61Field n) ^ (theorem61BlockDimension n + 1) := by
  let x := theorem61MarginBase n
  let B := (theorem61BlockDimension n + 1) * theorem61FieldBits n
  let Q := Fintype.card (Theorem61Field n)
  have hx : 1 ≤ x := by
    dsimp [x]
    exact theorem61MarginBase_pos n
  have hB : B ≤ 321 * x ^ 2 := by
    dsimp [B, x]
    exact theorem61BinaryDimension_le_marginBase n
  have hB2 : B ^ 2 ≤ 321 ^ 2 * x ^ 4 := by
    calc
      B ^ 2 ≤ (321 * x ^ 2) ^ 2 := Nat.pow_le_pow_left hB 2
      _ = 321 ^ 2 * x ^ 4 := by ring
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hcoeff : 2 ^ 100 * 321 ^ 2 + 1 ≤ 2 ^ 118 := by
    have h321 : 321 ^ 2 ≤ 2 ^ 17 := by norm_num
    calc
      2 ^ 100 * 321 ^ 2 + 1 ≤ 2 ^ 100 * 2 ^ 17 + 1 := by
        gcongr
      _ = 2 ^ 117 + 1 := by rw [← pow_add]
      _ ≤ 2 ^ 118 := by norm_num
  have hinner : 2 ^ 100 * B ^ 2 + 1 ≤ 2 ^ 118 * x ^ 4 := by
    calc
      2 ^ 100 * B ^ 2 + 1 ≤ 2 ^ 100 * (321 ^ 2 * x ^ 4) + 1 := by
        gcongr
      _ = (2 ^ 100 * 321 ^ 2) * x ^ 4 + 1 := by ring
      _ ≤ (2 ^ 100 * 321 ^ 2 + 1) * x ^ 4 := by
        nlinarith
      _ ≤ 2 ^ 118 * x ^ 4 := Nat.mul_le_mul_right _ hcoeff
  have hleft : 4 * (2 ^ 100 * B ^ 2 + 1) ^ 2 ≤ 2 ^ 238 * x ^ 8 := by
    calc
      _ ≤ 4 * (2 ^ 118 * x ^ 4) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinner 2)
      _ = 2 ^ 238 * x ^ 8 := by ring
  have hxpow : x ^ 8 ≤ x ^ 40 := Nat.pow_le_pow_right hx (by norm_num)
  have hstrict : 2 ^ 238 * x ^ 8 < 2 ^ 600 * x ^ 40 := by
    calc
      2 ^ 238 * x ^ 8 ≤ 2 ^ 238 * x ^ 40 := Nat.mul_le_mul_left _ hxpow
      _ < 2 ^ 600 * x ^ 40 :=
        Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) (by positivity)
  have hmargin : 2 ^ 300 * x ^ 20 ≤ Q := by
    dsimp [Q, x]
    rw [theorem61Field_card_split]
    exact (theorem61FieldOverhead_power_margin n).trans <|
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hmargin2 : 2 ^ 600 * x ^ 40 ≤ Q ^ 2 := by
    calc
      2 ^ 600 * x ^ 40 = (2 ^ 300 * x ^ 20) ^ 2 := by ring
      _ ≤ Q ^ 2 := Nat.pow_le_pow_left hmargin 2
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    exact Fintype.card_pos
  have hexp : 2 ≤ theorem61BlockDimension n + 1 := by
    have := theorem61BlockDimension_pos n
    omega
  calc
    4 * (2 ^ 100 * B ^ 2 + 1) ^ 2 ≤ 2 ^ 238 * x ^ 8 := hleft
    _ < 2 ^ 600 * x ^ 40 := hstrict
    _ ≤ Q ^ 2 := hmargin2
    _ ≤ Q ^ (theorem61BlockDimension n + 1) := Nat.pow_le_pow_right hQ hexp

section AGHPDirection

set_option maxRecDepth 2048

theorem theorem61AGHPLarge (n : ℕ) :
    4 * (((((theorem61BlockDimension n + 1) *
          Module.finrank (ZMod 2) (Theorem61Field n) : ℕ) : ℝ) /
        theorem61Bias n) + 1) ^ 2 <
      (Fintype.card (Fin (theorem61BlockDimension n + 1) → Theorem61Field n) : ℕ) := by
  rw [theorem61Field_finrank]
  have hBpos : (0 : ℝ) <
      ((theorem61BlockDimension n + 1) * theorem61FieldBits n : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega) (theorem61FieldBits_pos n)
  have hdenpos : (0 : ℝ) <
      2 ^ 100 * (((theorem61BlockDimension n + 1 : ℕ) : ℝ) *
        (theorem61FieldBits n : ℝ)) := by
    have hm : (0 : ℝ) < theorem61BlockDimension n + 1 := by positivity
    have hf : (0 : ℝ) < theorem61FieldBits n := by
      exact_mod_cast theorem61FieldBits_pos n
    positivity
  have hdiv :
      (((theorem61BlockDimension n + 1) * theorem61FieldBits n : ℕ) : ℝ) /
          theorem61Bias n =
        2 ^ 100 *
          (((theorem61BlockDimension n + 1) * theorem61FieldBits n : ℕ) : ℝ) ^ 2 := by
    unfold theorem61Bias
    push_cast
    field_simp
  rw [hdiv]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hnat := theorem61AGHPLarge_nat n
  exact_mod_cast hnat

/-- The AGHP trace construction specialized to the final field and ambient dimension. -/
theorem exists_theorem61Direction (n : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∃ shift : Fin (theorem61BlockDimension n + 1) → Theorem61Field n,
      (∀ ab : GaloisField 2 r × GaloisField 2 r,
        binaryCoordinateEquiv (F := Theorem61Field n) (theorem61BlockDimension n + 1)
            (traceEvaluationDirection
              (n := (theorem61BlockDimension n + 1) *
                Module.finrank (ZMod 2) (Theorem61Field n)) ab.1 ab.2) +
          shift ≠ 0) ∧
      finiteFieldSmallBias (F := Theorem61Field n)
        (fun ab : GaloisField 2 r × GaloisField 2 r =>
          binaryCoordinateEquiv (F := Theorem61Field n) (theorem61BlockDimension n + 1)
              (traceEvaluationDirection
                (n := (theorem61BlockDimension n + 1) *
                  Module.finrank (ZMod 2) (Theorem61Field n)) ab.1 ab.2) +
            shift)
        (theorem61Bias n) ∧
      ((Fintype.card (GaloisField 2 r × GaloisField 2 r) : ℕ) : ℝ) <
        4 * (((((theorem61BlockDimension n + 1) *
            Module.finrank (ZMod 2) (Theorem61Field n) : ℕ) : ℝ) /
          theorem61Bias n) + 1) ^ 2 := by
  apply exists_nonzero_galoisTraceEvaluation_basis_of_largeTarget
  · rw [theorem61Field_finrank]
    exact Nat.mul_pos (by omega) (theorem61FieldBits_pos n)
  · exact theorem61Bias_pos n
  · simpa [theorem61Field_finrank] using theorem61AGHPLarge n

/-- The seed length `r` of the AGHP direction set: seeds range over `GF(2^r) × GF(2^r)`. It is
the exponent chosen by `exists_theorem61Direction`. -/
noncomputable def theorem61SeedBits (n : ℕ) : ℕ :=
  Classical.choose (exists_theorem61Direction n)

theorem theorem61SeedBits_pos (n : ℕ) : 0 < theorem61SeedBits n :=
  (Classical.choose_spec (exists_theorem61Direction n)).1

/-- The shift added to every AGHP direction so that none of them is zero, chosen by
`exists_theorem61Direction`. -/
noncomputable def theorem61DirectionShift (n : ℕ) :
    Fin (theorem61BlockDimension n + 1) → Theorem61Field n :=
  Classical.choose (Classical.choose_spec (exists_theorem61Direction n)).2

/-- The direction set of the Theorem 6.1 low-degree test: the AGHP trace-evaluation direction of
seed `ab`, read in `Fin (theorem61BlockDimension n + 1) → Theorem61Field n` through
`binaryCoordinateEquiv` and shifted by `theorem61DirectionShift n`. It is nonzero
(`theorem61Direction_ne_zero`) and `theorem61Bias n`-biased (`theorem61Direction_smallBias`). -/
def theorem61Direction (n : ℕ) :
    (GaloisField 2 (theorem61SeedBits n) × GaloisField 2 (theorem61SeedBits n)) →
      (Fin (theorem61BlockDimension n + 1) → Theorem61Field n) :=
  fun ab =>
    binaryCoordinateEquiv (F := Theorem61Field n) (theorem61BlockDimension n + 1)
        (traceEvaluationDirection
          (n := (theorem61BlockDimension n + 1) *
            Module.finrank (ZMod 2) (Theorem61Field n)) ab.1 ab.2) +
      theorem61DirectionShift n

theorem theorem61Direction_ne_zero (n : ℕ) :
    ∀ ab, theorem61Direction n ab ≠ 0 := by
  exact (Classical.choose_spec
    (Classical.choose_spec (exists_theorem61Direction n)).2).1

theorem theorem61Direction_smallBias (n : ℕ) :
    finiteFieldSmallBias (F := Theorem61Field n) (theorem61Direction n)
      (theorem61Bias n) := by
  exact (Classical.choose_spec
    (Classical.choose_spec (exists_theorem61Direction n)).2).2.1

theorem theorem61Direction_card_lt (n : ℕ) :
    ((Fintype.card
        (GaloisField 2 (theorem61SeedBits n) × GaloisField 2 (theorem61SeedBits n)) : ℕ) : ℝ) <
      4 * (((((theorem61BlockDimension n + 1) * theorem61FieldBits n : ℕ) : ℝ) /
        theorem61Bias n) + 1) ^ 2 := by
  rw [← theorem61Field_finrank n]
  exact (Classical.choose_spec
    (Classical.choose_spec (exists_theorem61Direction n)).2).2.2

/-- The two AGHP seed coordinates use only logarithmically many bits in the binary ambient
dimension.  This is the natural-number estimate used in the Theorem 6.1 randomness bound. -/
theorem theorem61_two_mul_seedBits_le (n : ℕ) :
    2 * theorem61SeedBits n ≤
      204 + 4 * Nat.clog 2
        ((theorem61BlockDimension n + 1) * theorem61FieldBits n) := by
  let B := (theorem61BlockDimension n + 1) * theorem61FieldBits n
  let c := Nat.clog 2 B
  have hB : 0 < B := by
    dsimp [B]
    exact Nat.mul_pos (by omega) (theorem61FieldBits_pos n)
  have hBpow : B ≤ 2 ^ c := by
    dsimp [c]
    exact Nat.le_pow_clog (by norm_num) B
  have hinner : 2 ^ 100 * B ^ 2 + 1 ≤ 2 * (2 ^ 100 * B ^ 2) := by
    have hpos : 0 < 2 ^ 100 * B ^ 2 := by positivity
    have : 1 ≤ 2 ^ 100 * B ^ 2 := hpos
    omega
  have hsquare : (2 ^ 100 * B ^ 2 + 1) ^ 2 ≤
      (2 * (2 ^ 100 * B ^ 2)) ^ 2 := Nat.pow_le_pow_left hinner 2
  have hBfour : B ^ 4 ≤ (2 ^ c) ^ 4 := Nat.pow_le_pow_left hBpow 4
  have hpoly : 4 * (2 ^ 100 * B ^ 2 + 1) ^ 2 ≤ 2 ^ (204 + 4 * c) := by
    calc
      4 * (2 ^ 100 * B ^ 2 + 1) ^ 2 ≤
          4 * (2 * (2 ^ 100 * B ^ 2)) ^ 2 := Nat.mul_le_mul_left 4 hsquare
      _ = 2 ^ 204 * B ^ 4 := by ring
      _ ≤ 2 ^ 204 * (2 ^ c) ^ 4 := Nat.mul_le_mul_left _ hBfour
      _ = 2 ^ 204 * 2 ^ (c * 4) := by rw [← pow_mul]
      _ = 2 ^ (204 + c * 4) := by rw [pow_add]
      _ = 2 ^ (204 + 4 * c) := by congr 1; omega
  have hcard := theorem61Direction_card_lt n
  have hdiv :
      (((B : ℕ) : ℝ) / theorem61Bias n) = 2 ^ 100 * (B : ℝ) ^ 2 := by
    unfold theorem61Bias
    dsimp [B]
    field_simp
    push_cast
    ring
  have hseedReal :
      (((2 ^ (2 * theorem61SeedBits n) : ℕ) : ℝ)) <
        4 * (2 ^ 100 * (B : ℝ) ^ 2 + 1) ^ 2 := by
    rw [Fintype.card_prod,
      galoisField_binary_card (Nat.ne_of_gt (theorem61SeedBits_pos n))] at hcard
    rw [hdiv] at hcard
    push_cast at hcard
    have hpow :
        (((2 ^ (2 * theorem61SeedBits n) : ℕ) : ℝ)) =
          (((2 ^ theorem61SeedBits n : ℕ) : ℝ)) *
            (((2 ^ theorem61SeedBits n : ℕ) : ℝ)) := by
      rw [show 2 * theorem61SeedBits n =
        theorem61SeedBits n + theorem61SeedBits n by omega]
      exact_mod_cast (pow_add 2 (theorem61SeedBits n) (theorem61SeedBits n))
    have hcastPow :
        (((2 ^ theorem61SeedBits n : ℕ) : ℝ)) =
          (2 : ℝ) ^ theorem61SeedBits n := by norm_num
    rw [hpow]
    rw [hcastPow]
    exact hcard
  have hpolyReal :
      4 * (2 ^ 100 * (B : ℝ) ^ 2 + 1) ^ 2 ≤
        ((2 ^ (204 + 4 * c) : ℕ) : ℝ) := by
    exact_mod_cast hpoly
  have hpowers : 2 ^ (2 * theorem61SeedBits n) < 2 ^ (204 + 4 * c) := by
    exact_mod_cast hseedReal.trans_le hpolyReal
  have hexp : 2 * theorem61SeedBits n < 204 + 4 * c :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpowers
  simpa [c, B] using hexp.le

/-- For each seed, a coordinate at which its direction `theorem61Direction n y` is nonzero. -/
noncomputable def theorem61DirectionPivot (n : ℕ) :
    (GaloisField 2 (theorem61SeedBits n) × GaloisField 2 (theorem61SeedBits n)) →
      Fin (theorem61BlockDimension n + 1) :=
  nonzeroDirectionPivot (F := Theorem61Field n)
    (theorem61Direction n) (theorem61Direction_ne_zero n)

theorem theorem61DirectionPivot_spec (n : ℕ) :
    ∀ y, theorem61Direction n y (theorem61DirectionPivot n y) ≠ 0 := by
  exact nonzeroDirectionPivot_spec (F := Theorem61Field n)
    (theorem61Direction n) (theorem61Direction_ne_zero n)

/-- The canonical line system over the directions `theorem61Direction n`, normalized at the pivot
coordinates `theorem61DirectionPivot n`. -/
noncomputable def theorem61LineSystem (n : ℕ) :
    LineSystem (theorem61Direction n) :=
  canonicalLineSystem (theorem61Direction n) (theorem61DirectionPivot n)
    (theorem61DirectionPivot_spec n)

theorem theorem61LineSystem_canonical (n : ℕ) :
    IsCanonicalLineSystem (theorem61LineSystem n) := by
  exact isCanonicalLineSystem_canonicalLineSystem
    (theorem61Direction n) (theorem61DirectionPivot n)
    (theorem61DirectionPivot_spec n)

theorem theorem61Direction_card_le_field_pow (n : ℕ) :
    (Fintype.card
        (GaloisField 2 (theorem61SeedBits n) × GaloisField 2 (theorem61SeedBits n)) : ℝ) ≤
      (Fintype.card (Theorem61Field n) : ℝ) ^ (theorem61BlockDimension n + 1) := by
  have hseed := theorem61Direction_card_lt n
  have hlarge := theorem61AGHPLarge n
  have hcardfun :
      (Fintype.card (Fin (theorem61BlockDimension n + 1) → Theorem61Field n) : ℝ) =
        (Fintype.card (Theorem61Field n) : ℝ) ^ (theorem61BlockDimension n + 1) := by
    simp
  rw [← hcardfun]
  exact (hseed.trans (by
    simpa [theorem61Field_finrank] using hlarge)).le

end AGHPDirection

/-- The honest canonical bundled polynomial fits in the advertised outer degree. -/
theorem structuredHonestBundledDegree_le_theorem61Degree
    (n : ℕ) (basis : Module.Basis (Fin (theorem61FieldBits n)) (ZMod 2)
      (Theorem61Field n)) (hh4 : 4 ≤ theorem61FieldBits n)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card (Theorem61Field n)) :
    structuredHonestBundledDegree
        (h := theorem61BlockHeight n) (l := theorem61LayerCount n)
        (theorem61BlockDimension n) basis hh4
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := Theorem61Field n)))
        (theorem61BlockDimension n *
          (Fintype.card (Fin (theorem61BlockHeight n) → ZMod 2) - 1))
        (theorem61BlockDimension n *
          Fintype.card (Fin (theorem61BlockHeight n) → ZMod 2)) ≤
      theorem61Degree n := by
  have hA : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
  have hH : Fintype.card (Fin (theorem61BlockHeight n) → ZMod 2) =
      2 ^ theorem61BlockHeight n := by simp
  have hpsi := totalDegree_gateRuleInterpolate_le
    (canonicalConstantGateNodesOf hGateCard)
    (fun v : Fin 4 → ZMod 2 =>
      structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
    (constantGateRule (F := Theorem61Field n))
  rw [constantGateType_card_eq, hA] at hpsi
  have hP : (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := Theorem61Field n))).totalDegree ≤ 116 := by
    omega
  have hassign := natDegree_structuredAssignmentPolynomial_eq_card basis hh4
  rw [hA] at hassign
  rw [structuredHonestBundledDegree, structuredHonestNodeDegree,
    card_structuredConstraintNode_theorem61, hH, hassign]
  unfold theorem61Degree
  have hm := theorem61BlockDimension_pos n
  have hgate : theorem61BlockDimension n * (2 ^ theorem61BlockHeight n - 1) ≤
      theorem61BlockDimension n * 2 ^ theorem61BlockHeight n :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hnode :
      max (theorem61BlockDimension n * 2 ^ theorem61BlockHeight n)
        (max
            (16 * (theorem61BlockDimension n * 2 ^ theorem61BlockHeight n))
            ((gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
              (fun v : Fin 4 → ZMod 2 =>
                structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
              (constantGateRule (F := Theorem61Field n))).totalDegree *
                (max
                  (theorem61BlockDimension n * (2 ^ theorem61BlockHeight n - 1))
                  (theorem61BlockDimension n * 2 ^ theorem61BlockHeight n))) +
          theorem61BlockDimension n * (2 ^ theorem61BlockHeight n - 1)) ≤
        117 * theorem61BlockDimension n * 2 ^ theorem61BlockHeight n := by
    apply max_le
    · nlinarith
    · have hmax :
          max
              (theorem61BlockDimension n * (2 ^ theorem61BlockHeight n - 1))
              (theorem61BlockDimension n * 2 ^ theorem61BlockHeight n) ≤
            theorem61BlockDimension n * 2 ^ theorem61BlockHeight n :=
        max_le hgate le_rfl
      have hmul := Nat.mul_le_mul hP hmax
      have hinner :
          max (16 * (theorem61BlockDimension n * 2 ^ theorem61BlockHeight n))
              ((gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
                  (fun v : Fin 4 → ZMod 2 =>
                    structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
                  (constantGateRule (F := Theorem61Field n))).totalDegree *
                max
                  (theorem61BlockDimension n * (2 ^ theorem61BlockHeight n - 1))
                  (theorem61BlockDimension n * 2 ^ theorem61BlockHeight n)) ≤
            116 * (theorem61BlockDimension n * 2 ^ theorem61BlockHeight n) := by
        apply max_le
        · nlinarith
        · exact hmul
      have hadd := Nat.add_le_add hinner hgate
      calc
        _ ≤ 116 * (theorem61BlockDimension n * 2 ^ theorem61BlockHeight n) +
              theorem61BlockDimension n * 2 ^ theorem61BlockHeight n := hadd
        _ = 117 * theorem61BlockDimension n * 2 ^ theorem61BlockHeight n := by ring
  exact Nat.add_le_add (Nat.sub_le _ _) hnode

/-- The canonical NO-instance Schwartz--Zippel numerator is at most `116*d`. -/
theorem structuredConstraintDegreeThreshold_le_theorem61
    (n : ℕ) (basis : Module.Basis (Fin (theorem61FieldBits n)) (ZMod 2)
      (Theorem61Field n)) (hh4 : 4 ≤ theorem61FieldBits n)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card (Theorem61Field n)) :
    structuredConstraintDegreeThreshold
        (h := theorem61BlockHeight n) basis hh4
        (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := Theorem61Field n)))
        (theorem61BlockDimension n *
          (Fintype.card (Fin (theorem61BlockHeight n) → ZMod 2) - 1))
        (theorem61Degree n) ≤ 116 * theorem61Degree n := by
  have hA : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
  have hH : Fintype.card (Fin (theorem61BlockHeight n) → ZMod 2) =
      2 ^ theorem61BlockHeight n := by simp
  have hpsi := totalDegree_gateRuleInterpolate_le
    (canonicalConstantGateNodesOf hGateCard)
    (fun v : Fin 4 → ZMod 2 =>
      structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
    (constantGateRule (F := Theorem61Field n))
  rw [constantGateType_card_eq, hA] at hpsi
  have hP : (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
      (fun v : Fin 4 → ZMod 2 =>
        structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := Theorem61Field n))).totalDegree ≤ 116 := by
    omega
  have hassign := natDegree_structuredAssignmentPolynomial_eq_card basis hh4
  rw [hA] at hassign
  rw [structuredConstraintDegreeThreshold, hH, hassign]
  have hm := theorem61BlockDimension_pos n
  have hdpos : 0 < theorem61Degree n := by
    unfold theorem61Degree
    exact Nat.add_pos_right _ <|
      Nat.mul_pos (Nat.mul_pos (by norm_num) hm) (Nat.two_pow_pos _)
  have hHle : 2 ^ theorem61BlockHeight n ≤ theorem61Degree n := by
    unfold theorem61Degree
    have : 1 ≤ theorem61BlockDimension n := hm
    nlinarith
  have hgate : theorem61BlockDimension n * (2 ^ theorem61BlockHeight n - 1) ≤
      theorem61Degree n := by
    unfold theorem61Degree
    have hsub : 2 ^ theorem61BlockHeight n - 1 ≤ 2 ^ theorem61BlockHeight n :=
      Nat.sub_le _ _
    have hmul := Nat.mul_le_mul_left (theorem61BlockDimension n) hsub
    have hscale : theorem61BlockDimension n * 2 ^ theorem61BlockHeight n ≤
        117 * theorem61BlockDimension n * 2 ^ theorem61BlockHeight n := by
      nlinarith
    omega
  apply max_le
  · nlinarith
  apply max_le
  · apply max_le
    · nlinarith
    · have hmax :
          max
              (theorem61BlockDimension n * (2 ^ theorem61BlockHeight n - 1))
              (theorem61Degree n) ≤ theorem61Degree n :=
        max_le hgate le_rfl
      exact Nat.mul_le_mul hP hmax
  · omega

/-- The canonical NO-instance polynomial-test error for the Theorem 6.1 parameters. -/
def theorem61ConstraintError (n : ℕ) : ℝ :=
  (structuredConstraintDegreeThreshold
      (h := theorem61BlockHeight n) (theorem61Basis n) (theorem61_four_le_fieldBits n)
      (gateRuleInterpolate
        (canonicalConstantGateNodesOf (constantGateType_card_le_theorem61Field n))
        (fun v : Fin 4 → ZMod 2 ↦
          structuredBinaryBlockEmbedding (theorem61Basis n)
            (theorem61_four_le_fieldBits n) (m := 1) v 0)
        (constantGateRule (F := Theorem61Field n)))
      (theorem61BlockDimension n *
        (Fintype.card (Fin (theorem61BlockHeight n) → ZMod 2) - 1))
      (theorem61Degree n) : ℕ) /
    (Fintype.card (Theorem61Field n) : ℝ)

theorem theorem61ConstraintError_le (n : ℕ) :
    theorem61ConstraintError n ≤
      (116 * theorem61Degree n : ℕ) /
        (Fintype.card (Theorem61Field n) : ℝ) := by
  unfold theorem61ConstraintError
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast structuredConstraintDegreeThreshold_le_theorem61 n
    (theorem61Basis n) (theorem61_four_le_fieldBits n)
    (constantGateType_card_le_theorem61Field n)

/-- The three error terms in the structured verifier fit below the fixed gap
`1 - δ`; this is the quantitative endpoint needed by the canonical soundness theorem. -/
theorem theorem61_soundnessBudget (n : ℕ) :
    2 ^ 40 * theorem61Delta +
          (((theorem61BlockDimension n + 1) *
              (theorem61SurfaceLineCount n - 1) : ℕ) : ℝ) /
            Fintype.card (Theorem61Field n) +
        theorem61ConstraintError n +
          (((theorem61SurfaceDegree n +
              theorem61Degree n * theorem61SurfaceLineCount n : ℕ) : ℝ) /
            Fintype.card (Theorem61Field n))
      ≤ 1 - theorem61Delta := by
  let q : ℝ := Fintype.card (Theorem61Field n)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have herror := theorem61ConstraintError_le n
  have herror' : theorem61ConstraintError n ≤
      ((116 * theorem61Degree n : ℕ) : ℝ) / q := by
    simpa [q] using herror
  have hsum :
      (((theorem61BlockDimension n + 1) *
          (theorem61SurfaceLineCount n - 1) : ℕ) : ℝ) / q +
        theorem61ConstraintError n +
          (((theorem61SurfaceDegree n +
              theorem61Degree n * theorem61SurfaceLineCount n : ℕ) : ℝ) / q)
        ≤ (theorem61BudgetNumerator n : ℝ) / q := by
    calc
      _ ≤ (((theorem61BlockDimension n + 1) *
              (theorem61SurfaceLineCount n - 1) : ℕ) : ℝ) / q +
            ((116 * theorem61Degree n : ℕ) : ℝ) / q +
              (((theorem61SurfaceDegree n +
                  theorem61Degree n * theorem61SurfaceLineCount n : ℕ) : ℝ) / q) := by
        linarith
      _ = (theorem61BudgetNumerator n : ℝ) / q := by
        unfold theorem61BudgetNumerator
        push_cast
        ring
  have hhalf : (theorem61BudgetNumerator n : ℝ) / q ≤ 1 / 2 := by
    rw [div_le_iff₀ hq]
    have hcast : ((2 * theorem61BudgetNumerator n : ℕ) : ℝ) ≤ q := by
      dsimp [q]
      exact_mod_cast theorem61_two_mul_budgetNumerator_le_field n
    push_cast at hcast
    linarith
  have hdelta : 2 ^ 40 * theorem61Delta = (1 : ℝ) / 4 := by
    norm_num [theorem61Delta]
  change 2 ^ 40 * theorem61Delta +
      (((theorem61BlockDimension n + 1) *
          (theorem61SurfaceLineCount n - 1) : ℕ) : ℝ) / q +
        theorem61ConstraintError n +
          (((theorem61SurfaceDegree n +
              theorem61Degree n * theorem61SurfaceLineCount n : ℕ) : ℝ) / q)
      ≤ 1 - theorem61Delta
  rw [hdelta]
  have hdeltaSmall : theorem61Delta ≤ (1 : ℝ) / 4 := by
    norm_num [theorem61Delta]
  linarith

end

end
end PCP.BSVW03
