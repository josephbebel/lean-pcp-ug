import Codes.Framing.DigitCapacity
import ForMathlib.Analysis.SpecialFunctions.ExponentialBounds
import ForMathlib.Data.Nat.DivisionRecurrence
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PCP.DFKRS.MainReduction
import PCP.DFKRS.SubspaceVsPoint.RestrictedActiveReader

/-!
# Verifier composition in the DFKRS construction

The composition framework, parameter estimates, and realizations whose reconstruction inputs are explicit. The separate dimension-three reader module supplies concrete low-dimensional reconstruction.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

local instance mainSubSpActiveReadDecidableEq {F0 : Type*} {d m : ℕ} :
    DecidableEq (SubspaceVsPoint.SubSpActiveRead F0 d m) :=
  Classical.decEq _

local instance mainSubSpRandDecidableEq {F0 : Type*} {d : ℕ} :
    DecidableEq (SubspaceVsPoint.SubSpRand F0 d) :=
  Classical.decEq _

/-! ### Structured product-check baseline -/

/-- The post-Lemma-3.1 / Section-5 input used by the DFKRS main reduction.

This is deliberately not an opaque `RestrictedEqSystem`: the paper's sum-check
step produces the structured product-check instance `Ψ`, and all later Claim
3.4 soundness uses the concrete system `prodCheckInputSystem Ψ`.

The paper uses two different size parameters here.  The original instance size
`inputSize` is the `n` in the asymptotic hypotheses
`|F| = 2^{Θ(log^β n)}` and `d = Θ(log^{1-β} n)`.  After Lemma 3.1 and the
uniformization before Claim 3.4, each generated equation has only a constant
number of variables from each domain; that per-equation arity is
`queryArity`.  The concrete `ProductCheckInput` keeps both parameters: its
global variable table is indexed by `inputSize`, while its local query width is
`Ψ.queryArity`. -/
structure GapQSBaseline (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  /-- Original instance size `n` from Theorem 2.2 / Lemma 3.1. -/
  inputSize : ℕ
  /-- The Section 5 product-check input produced by Lemma 3.1. -/
  Ψ : ProductCheckInput F inputSize
  /-- The equation index set is finite. -/
  [eqInFintype : Fintype Ψ.EqIn]
  /-- The equation index set is nonempty, as required by the
  averaging and conjunction-replacement soundness lemmas. -/
  [eqInNonempty : Nonempty Ψ.EqIn]
  /-- Lemma 3.1 / Section 5 YES-side good-assignment promise: a fully
  satisfying assignment to the structured input system is represented by a
  low-degree LDF whose doubled-product table still lies inside the product-check
  lower-degree window, and the distinguished point reads as `1`. This is the
  paper's completeness datum for the product-check lift: §5.6 constructs
  `f` with degree small enough that `g(x₁,x₂)=f(x₁)f(x₂)` is a good assignment to
  the new domain. -/
  complete_good :
    ∀ a : (prodCheckInputSystem Ψ).Assignment, a.satFrac = 1 →
      ∃ (k : ℕ) (f : LDF F Ψ.d k),
        ((k * 1 + k * 1 : ℕ) : ℝ) ≤
            (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) ∧
          f.eval Ψ.xI = 1 ∧
          ∀ v, f.eval (Ψ.xPt v) = a.core v

/- The NO-instance far-ness promise is deliberately not a field of this structure.
Theorem 2.2 is a many-one reduction on an input instance: completeness and
soundness are separate implications about that same instance.  The final
reduction endpoints therefore take far-ness as an explicit hypothesis. -/

attribute [instance] GapQSBaseline.eqInFintype GapQSBaseline.eqInNonempty

namespace GapQSBaseline

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The uniformized per-equation query arity of the stored product-check input.
The global variable-table size is `baseline.inputSize`. -/
abbrev queryArity (baseline : GapQSBaseline F) : ℕ :=
  baseline.Ψ.queryArity

/-- Alias for `queryArity` used by the concrete Section-5 code.  This is the per-equation
query arity, not the instance size `n` of the paper (`inputSize`). -/
abbrev n (baseline : GapQSBaseline F) : ℕ :=
  baseline.queryArity

omit [Fintype F] in
local instance subSpActiveReadDecidableEq {d m : ℕ} :
    DecidableEq (SubspaceVsPoint.SubSpActiveRead F d m) :=
  Classical.decEq _

/-- The concrete reader threshold used by the product-check specialization of
DFKRS Lemma 3.3 / Claim 3.4.  The paper later chooses a polynomially small
`ρ`; for the formal product-check endpoint we use the value
`|F|^{-1/8}`. -/
def claim34ReaderRho (F : Type) [Fintype F] : ℝ :=
  (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)

/-- The inner `ρ'` used by the first §4.5 composition round after the concrete
SP base reader.  At round `0`, the outer error is
`crErrorConst (C+7) (C+7) 0 * ρ^crExponent 0`, and Lemma 4.21 applies the
inner SP constructor at `ρ' = ε₀^(3/4)`. -/
def firstCompositionInnerRho (F : Type) [Fintype F] (C : ℝ) : ℝ :=
  (crErrorConst (C + 7) (C + 7) 0 *
    (claim34ReaderRho F) ^ crExponent 0) ^ ((3 : ℝ) / 4)

/-- The paper's product-check reader threshold `|F|^{-1/8}` is positive. -/
theorem claim34ReaderRho_pos (F : Type) [Field F] [Fintype F] :
    0 < claim34ReaderRho F := by
  have hqpos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold claim34ReaderRho
  exact Real.rpow_pos_of_pos hqpos _

/-- The paper's product-check reader threshold is at most one. -/
theorem claim34ReaderRho_le_one (F : Type) [Field F] [Fintype F] :
    claim34ReaderRho F ≤ 1 := by
  have hqone : 1 ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))
  unfold claim34ReaderRho
  exact Real.rpow_le_one_of_one_le_of_nonpos hqone (by norm_num)

/-- If the CR base constant is at least one and the peripheral constant is
nonnegative, then every finite constant `A_K` in the §4.7 recurrence remains
at least one.  This is the finite form of the paper's hidden constant
bookkeeping in the `O(ρ^c)` induction. -/
theorem crErrorConst_ge_one {A₀ Cp : ℝ}
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp) (K : ℕ) :
    1 ≤ crErrorConst A₀ Cp K := by
  induction K with
  | zero =>
      simpa using hA₀
  | succ K ih =>
      rw [crErrorConst_succ]
      have hfactor : 1 ≤ Cp + 2 := by linarith
      have hpow : 1 ≤ (crErrorConst A₀ Cp K) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow ih (by norm_num)
      nlinarith [mul_le_mul hfactor hpow (by positivity : (0 : ℝ) ≤ 1)
        (by linarith : (0 : ℝ) ≤ Cp + 2)]

/-- In every fixed §4.7 CR round, the inner SubSp threshold
`(A_K ρ^{c_K})^{3/4}` still dominates the original product-check threshold
`ρ = |F|^{-1/8}`.  This is the round-uniform version of the paper's
threshold transfer from the base reader to the composed readers. -/
theorem claim34ReaderRho_le_crRoundInnerRho
    (F : Type) [Field F] [Fintype F] {A₀ Cp : ℝ}
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp) (K : ℕ) :
    claim34ReaderRho F ≤
      (crErrorConst A₀ Cp K *
          (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) := by
  let ρ := claim34ReaderRho F
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    exact claim34ReaderRho_pos F
  have hρle : ρ ≤ 1 := by
    dsimp [ρ]
    exact claim34ReaderRho_le_one F
  have hA : 1 ≤ crErrorConst A₀ Cp K :=
    crErrorConst_ge_one hA₀ hCp K
  have hρpow_nonneg : 0 ≤ ρ ^ crExponent K :=
    Real.rpow_nonneg hρpos.le _
  have hmul :
      ρ ^ crExponent K ≤
        crErrorConst A₀ Cp K * ρ ^ crExponent K := by
    calc
      ρ ^ crExponent K = 1 * ρ ^ crExponent K := by ring
      _ ≤ crErrorConst A₀ Cp K * ρ ^ crExponent K :=
          mul_le_mul_of_nonneg_right hA hρpow_nonneg
  have hroot :
      (ρ ^ crExponent K) ^ ((3 : ℝ) / 4) ≤
        (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hρpow_nonneg hmul (by norm_num)
  have hcollapse :
      (ρ ^ crExponent K) ^ ((3 : ℝ) / 4) =
        ρ ^ (crExponent K * ((3 : ℝ) / 4)) := by
    rw [← Real.rpow_mul hρpos.le]
  have hexp_le_one : crExponent K * ((3 : ℝ) / 4) ≤ 1 := by
    have h := crExponent_le_one_third K
    nlinarith
  have hρ_le_innerBase :
      ρ ≤ ρ ^ (crExponent K * ((3 : ℝ) / 4)) := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ (crExponent K * ((3 : ℝ) / 4)) :=
          Real.rpow_le_rpow_of_exponent_ge hρpos hρle hexp_le_one
  calc
    claim34ReaderRho F = ρ := rfl
    _ ≤ ρ ^ (crExponent K * ((3 : ℝ) / 4)) := hρ_le_innerBase
    _ = (ρ ^ crExponent K) ^ ((3 : ℝ) / 4) := hcollapse.symm
    _ ≤ (crErrorConst A₀ Cp K * ρ ^ crExponent K) ^ ((3 : ℝ) / 4) := hroot

/-- If the round-`0` CR error rate is at most one, then the first composition
inner threshold `ρ' = ε₀^(3/4)` is also at most one. -/
theorem firstCompositionInnerRho_le_one_of_baseRate_le_one
    (F : Type) [Field F] [Fintype F] {C : ℝ} (hC : 0 < C)
    (hbase :
      crErrorConst (C + 7) (C + 7) 0 *
          (claim34ReaderRho F) ^ crExponent 0 ≤ 1) :
    firstCompositionInnerRho F C ≤ 1 := by
  have hA₀ : 0 ≤ crErrorConst (C + 7) (C + 7) 0 := by
    simp
    linarith
  have hρpow :
      0 ≤ (claim34ReaderRho F) ^ crExponent 0 :=
    Real.rpow_nonneg (claim34ReaderRho_pos F).le _
  have hrate_nonneg :
      0 ≤ crErrorConst (C + 7) (C + 7) 0 *
        (claim34ReaderRho F) ^ crExponent 0 :=
    mul_nonneg hA₀ hρpow
  unfold firstCompositionInnerRho
  exact Real.rpow_le_one hrate_nonneg hbase (by norm_num)

/-- In the first paper §4.5 composition round, the inner threshold
`ρ' = ε₀^(3/4)` still dominates the original product-check reader threshold
`ρ = |F|^{-1/8}`.  This is the monotonicity fact used in §4.7 when the paper
notes that each composition-round requirement follows from the original
threshold. -/
theorem claim34ReaderRho_le_firstCompositionInnerRho
    (F : Type) [Field F] [Fintype F] {C : ℝ} (hC : 0 < C) :
    claim34ReaderRho F ≤ firstCompositionInnerRho F C := by
  let ρ := claim34ReaderRho F
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    exact claim34ReaderRho_pos F
  have hρle : ρ ≤ 1 := by
    dsimp [ρ]
    exact claim34ReaderRho_le_one F
  have hC1 : 1 ≤ C + 7 := by
    linarith
  have hpow_nonneg : 0 ≤ ρ ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg hρpos.le _
  have hmul :
      ρ ^ ((1 : ℝ) / 3) ≤
        (C + 7) * ρ ^ ((1 : ℝ) / 3) := by
    calc
      ρ ^ ((1 : ℝ) / 3) = 1 * ρ ^ ((1 : ℝ) / 3) := by ring
      _ ≤ (C + 7) * ρ ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hC1 hpow_nonneg
  have hroot :
      (ρ ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) ≤
        ((C + 7) * ρ ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hpow_nonneg hmul (by norm_num)
  have hcollapse :
      (ρ ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
        ρ ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hρpos.le]
    congr 1
    ring
  have hrho_le_quarter : ρ ≤ ρ ^ ((1 : ℝ) / 4) := by
    calc
      ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_ge hρpos hρle (by norm_num)
  calc
    claim34ReaderRho F = ρ := rfl
    _ ≤ ρ ^ ((1 : ℝ) / 4) := hrho_le_quarter
    _ = (ρ ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := hcollapse.symm
    _ ≤ ((C + 7) * ρ ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := hroot
    _ = firstCompositionInnerRho F C := by
      simp [firstCompositionInnerRho, ρ, crExponent_zero]

/-- The raw-chart loss input for the inner SP call in the first §4.5
composition round follows from the baseline raw-loss input because
`ρ ≤ ρ'`. -/
theorem firstCompositionInnerRawLoss_of_spBaseRawLoss
    (F : Type) [Field F] [Fintype F] {C : ℝ} (hC : 0 < C)
    (hraw :
      1 / (Fintype.card F : ℝ) ≤
        (claim34ReaderRho F) ^ ((1 : ℝ) / 3)) :
    1 / (Fintype.card F : ℝ) ≤
      (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3) := by
  have hmono := claim34ReaderRho_le_firstCompositionInnerRho F hC
  have hpowmono :
      (claim34ReaderRho F) ^ ((1 : ℝ) / 3) ≤
        (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (claim34ReaderRho_pos F).le hmono (by norm_num)
  exact hraw.trans hpowmono

/-- The square field-gap input for the inner SP call in the first §4.5
composition round follows from the product-check base field gap because
`ρ ≤ ρ'`. -/
theorem firstCompositionInnerFieldGap_of_spBaseFieldGap
    (F : Type) [Field F] [Fintype F] {C : ℝ} (hC : 0 < C) {r : ℕ}
    (hfield :
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤
        (claim34ReaderRho F) ^ (2 : ℕ) / 4) :
    ((r : ℝ) / (Fintype.card F : ℝ)) ≤
      (firstCompositionInnerRho F C) ^ (2 : ℕ) / 4 := by
  have hmono := claim34ReaderRho_le_firstCompositionInnerRho F hC
  have hρnonneg : 0 ≤ claim34ReaderRho F := (claim34ReaderRho_pos F).le
  have hinner_nonneg : 0 ≤ firstCompositionInnerRho F C :=
    hρnonneg.trans hmono
  have hsquare :
      (claim34ReaderRho F) ^ (2 : ℕ) ≤
        (firstCompositionInnerRho F C) ^ (2 : ℕ) :=
    (sq_le_sq₀ hρnonneg hinner_nonneg).2 hmono
  nlinarith

/-- The Raz--Safra threshold scale is monotone in the ambient dimension
parameter. This is the formal version of the paper's use of one base
large-field threshold to cover the constant-dimensional inner domains created
by the composition step. -/
theorem rs97ErrorScalePlus_le_of_dim_le
    (F : Type) [Field F] [Fintype F] {d₁ d₂ r : ℕ} {c : ℝ}
    (hdim : d₁ ≤ d₂) :
    RazSafra.rs97ErrorScalePlus (F := F) d₁ r c ≤
      RazSafra.rs97ErrorScalePlus (F := F) d₂ r c := by
  unfold RazSafra.rs97ErrorScalePlus
  have hpow_nonneg :
      0 ≤ Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) :=
    Real.rpow_nonneg (RazSafra.alphaPlus_nonneg (F := F) r) _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) hpow_nonneg

/-- The Raz--Safra threshold scale is monotone in the upper-degree parameter
when the Lemma 4.2 exponent constant satisfies the paper's `c ≥ 2`
normalization.  This is used in §4.7 when comparing degree-one final
linearized domains against the product-check upper-degree window. -/
theorem rs97ErrorScalePlus_le_of_upperDeg_le
    (F : Type) [Field F] [Fintype F] {d r₁ r₂ : ℕ} {c : ℝ}
    (hc : 2 ≤ c) (hr : r₁ ≤ r₂) :
    RazSafra.rs97ErrorScalePlus (F := F) d r₁ c ≤
      RazSafra.rs97ErrorScalePlus (F := F) d r₂ c := by
  unfold RazSafra.rs97ErrorScalePlus
  have hcinv : 0 ≤ 1 / c := by
    have hcpos : 0 < c := by linarith
    positivity
  have halpha :
      RazSafra.alphaPlus (F := F) r₁ ≤
        RazSafra.alphaPlus (F := F) r₂ := by
    unfold RazSafra.alphaPlus
    have hdiv :
        ((r₁ : ℝ) / (Fintype.card F : ℝ)) ≤
          ((r₂ : ℝ) / (Fintype.card F : ℝ)) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hr)
        (by positivity)
    linarith
  have hpow :
      Real.rpow (RazSafra.alphaPlus (F := F) r₁) (1 / c) ≤
        Real.rpow (RazSafra.alphaPlus (F := F) r₂) (1 / c) :=
    Real.rpow_le_rpow (RazSafra.alphaPlus_nonneg (F := F) r₁) halpha hcinv
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Combined monotonicity of the Raz--Safra threshold scale in the two
parameters that §4.7 compares: active dimension and upper degree. -/
theorem rs97ErrorScalePlus_le_of_dim_le_upperDeg_le
    (F : Type) [Field F] [Fintype F] {d₁ d₂ r₁ r₂ : ℕ} {c : ℝ}
    (hc : 2 ≤ c) (hdim : d₁ ≤ d₂) (hr : r₁ ≤ r₂) :
    RazSafra.rs97ErrorScalePlus (F := F) d₁ r₁ c ≤
      RazSafra.rs97ErrorScalePlus (F := F) d₂ r₂ c := by
  exact
    (rs97ErrorScalePlus_le_of_upperDeg_le F (d := d₁) hc hr).trans
      (rs97ErrorScalePlus_le_of_dim_le F hdim)

/-- Constant-factor dimension monotonicity for the Raz--Safra threshold scale.

This is the §4.7 form needed after a power-substitution extension: the inner
SubSp dimension is only bounded by a fixed constant multiple of the original
product-check dimension, while the upper-degree parameter is no larger than
the original product-check upper degree. -/
theorem rs97ErrorScalePlus_le_nat_mul_of_dim_le_nat_mul_upperDeg_le
    (F : Type) [Field F] [Fintype F]
    {B dInner dBase rInner rBase : ℕ} {c : ℝ}
    (hc : 2 ≤ c) (hdim : dInner ≤ B * dBase) (hr : rInner ≤ rBase) :
    RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c ≤
      (B : ℝ) * RazSafra.rs97ErrorScalePlus (F := F) dBase rBase c := by
  have hscale :
      RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c ≤
        RazSafra.rs97ErrorScalePlus (F := F) (B * dBase) rBase c :=
    rs97ErrorScalePlus_le_of_dim_le_upperDeg_le F hc hdim hr
  have hmul :
      RazSafra.rs97ErrorScalePlus (F := F) (B * dBase) rBase c =
        (B : ℝ) * RazSafra.rs97ErrorScalePlus (F := F) dBase rBase c := by
    unfold RazSafra.rs97ErrorScalePlus
    norm_num [Nat.cast_mul]
    ring
  exact hscale.trans_eq hmul

/-- The first §4.5 composition inner threshold follows from the product-check
base threshold when the new constant active dimension is bounded by the
product-check active dimension. The final inequality uses `ρ ≤ ρ'`, proved in
`claim34ReaderRho_le_firstCompositionInnerRho`. -/
theorem firstCompositionInnerThreshold_of_spBaseThreshold
    (F : Type) [Field F] [Fintype F] {C c : ℝ} (hC : 0 < C)
    {dInner dBase r : ℕ}
    (hdim : dInner ≤ dBase)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F) dBase r c <
        claim34ReaderRho F) :
    C * RazSafra.rs97ErrorScalePlus (F := F) dInner r c <
      firstCompositionInnerRho F C := by
  have hscale :
      RazSafra.rs97ErrorScalePlus (F := F) dInner r c ≤
        RazSafra.rs97ErrorScalePlus (F := F) dBase r c :=
    rs97ErrorScalePlus_le_of_dim_le F hdim
  have hleft :
      C * RazSafra.rs97ErrorScalePlus (F := F) dInner r c ≤
        C * RazSafra.rs97ErrorScalePlus (F := F) dBase r c :=
    mul_le_mul_of_nonneg_left hscale hC.le
  have hinner_lt_rho :
      C * RazSafra.rs97ErrorScalePlus (F := F) dInner r c <
        claim34ReaderRho F :=
    lt_of_le_of_lt hleft hthreshold
  exact hinner_lt_rho.trans_le
    (claim34ReaderRho_le_firstCompositionInnerRho F hC)

/-- Legacy CR/SP threshold interface for the product-check specialization of
Lemma 3.3. Its universal bounds range over every valid choice of soundness
constants. The finite entry points use `PaperSPThresholds` at the selected
constants.

This is a field-size/dimension regime hypothesis. It records:
* the base SP dimension condition;
* the paper's `d ≥ k + 2` condition for the first §4.5 composition round;
* the large-field threshold needed for `ρ = |F|^{-1/8}` to dominate the
  Raz--Safra/MR threshold used by the proved Lemma 4.2 constants;
* the raw-chart loss absorption; and
* the fixed-constant round-0 absorption needed to make the inner
  `ρ' = ε₀^(3/4)` a valid threshold.

The underlying field-size estimates concern `d = Θ(log^{1−β} n)`,
constant query arity, and a sufficiently large field. -/
structure PaperCRThresholdRegime (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) : Prop where
  spBaseDim :
    3 ≤ (prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  firstCompositionDim :
    productCheckQueryArity baseline.queryArity + 2 ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  threshold :
    ∀ C c : ℝ,
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c →
        C * RazSafra.rs97ErrorScalePlus (F := F)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg
          c <
          claim34ReaderRho F
  rawLoss :
    2 / (Fintype.card F : ℝ) ≤
      (claim34ReaderRho F) ^ ((1 : ℝ) / 3)
  firstCompositionBaseRate :
    ∀ C c : ℝ,
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c →
        (C + 7) * (claim34ReaderRho F) ^ ((1 : ℝ) / 3) ≤ 1

/-- Lowercase name for `PaperCRThresholdRegime`, used by the main theorem statements. -/
abbrev paperCRThresholdRegime (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) : Prop :=
  PaperCRThresholdRegime baseline hcard

/-- The finite SP base conditions at the constants of a selected reader bound. -/
structure PaperSPThresholds (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (C c : ℝ) : Prop where
  spBaseDim :
    3 ≤ (prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  threshold :
    C * RazSafra.rs97ErrorScalePlus (F := F)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg
      c < claim34ReaderRho F
  rawLoss :
    2 / (Fintype.card F : ℝ) ≤ (claim34ReaderRho F) ^ ((1 : ℝ) / 3)

theorem PaperCRThresholdRegime.toSPThresholds
    {baseline : GapQSBaseline F} {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hregime : PaperCRThresholdRegime baseline hcard) {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    PaperSPThresholds baseline hcard C c :=
  ⟨hregime.spBaseDim, hregime.threshold C c hconstants, hregime.rawLoss⟩

/-- The paper's Lemma 3.3 / §4.7 asymptotic regime for the concrete
product-check baseline.

This is the asymptotic data that is absent from `PaperCRThresholdRegime`.
The local threshold regime records finite SP/SubSp applicability conditions;
this structure records the paper hypotheses used by the §4.7 recurrence:
`0 < β < 1`, constants `c₁ < c₂`, the field/log relation
`|F| = 2^{Θ(log^β n)}`, the product-check dimension scale
`D = Θ(log^{1-β} n)`, and the lower/upper degree windows
`s ≤ |F|^{c₁}` and `r ≥ |F|^{c₂}`.

The two-sided `Θ` assumptions are formalized by explicit positive constants.
The degree-window fields use the Section-5 product-check domain
specialized to the field-size window already used throughout Claim 3.4. -/
structure PaperCRLemma33AsymptoticRegime (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) where
  beta : ℝ
  c₁ : ℝ
  c₂ : ℝ
  beta_pos : 0 < beta
  beta_lt_one : beta < 1
  c₁_pos : 0 < c₁
  c₁_lt_c₂ : c₁ < c₂
  c₂_lt_one : c₂ < 1
  log_inputSize_pos : 0 < Real.log (baseline.inputSize : ℝ)
  fieldLogLowerConst : ℝ
  fieldLogUpperConst : ℝ
  fieldLogLowerConst_pos : 0 < fieldLogLowerConst
  fieldLogUpperConst_pos : 0 < fieldLogUpperConst
  fieldLog_lower :
    fieldLogLowerConst * (Real.log (baseline.inputSize : ℝ)) ^ beta ≤
      Real.log (Fintype.card F : ℝ)
  fieldLog_upper :
    Real.log (Fintype.card F : ℝ) ≤
      fieldLogUpperConst * (Real.log (baseline.inputSize : ℝ)) ^ beta
  dimLowerConst : ℝ
  dimUpperConst : ℝ
  dimLowerConst_pos : 0 < dimLowerConst
  dimUpperConst_pos : 0 < dimUpperConst
  dim_lower :
    dimLowerConst * (Real.log (baseline.inputSize : ℝ)) ^ (1 - beta) ≤
      ((prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ)
  dim_upper :
    ((prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) ≤
      dimUpperConst * (Real.log (baseline.inputSize : ℝ)) ^ (1 - beta)
  lowerDeg_bound :
    ((prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) ≤
      (Fintype.card F : ℝ) ^ c₁
  upperDeg_bound :
    (Fintype.card F : ℝ) ^ c₂ ≤
      ((prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ)

/-- Lowercase name for `PaperCRLemma33AsymptoticRegime`, the paper's Lemma 3.3
asymptotic regime. -/
abbrev paperCRLemma33AsymptoticRegime (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :=
  PaperCRLemma33AsymptoticRegime baseline hcard

/-- Finite extraction from the paper's `|F| = 2^{Θ(log^β n)}` and
`D = Θ(log^{1-β} n)` hypotheses: every fixed constant eventually fits inside
the product-check dimension budget.

This is the concrete §4.7 local-reader accounting fact.  The paper uses it
when the number of CR rounds and the per-equation query arity are fixed
constants, while the product-check dimension grows like `log^{1-β} n`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_prodCheckDim_ge_const_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (B : ℕ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      B ≤ (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let M : ℝ := max 1 (((B : ℝ) + 1) / hasymp.dimLowerConst)
  let γ : ℝ := (1 - hasymp.beta) / hasymp.beta
  let q₀ : ℝ :=
    Real.exp
      (hasymp.fieldLogUpperConst * M ^ (hasymp.beta / (1 - hasymp.beta)))
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hden_pos : 0 < 1 - hasymp.beta := sub_pos.mpr hasymp.beta_lt_one
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]
    exact le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst *
          M ^ (hasymp.beta / (1 - hasymp.beta)) ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog := Real.log_le_log hq₀_pos hlarge
    simpa [q₀] using hlog
  have hfield :
      hasymp.fieldLogUpperConst *
          M ^ (hasymp.beta / (1 - hasymp.beta)) ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hMpow_le_xpow :
      M ^ (hasymp.beta / (1 - hasymp.beta)) ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    exact div_pos hden_pos hasymp.beta_pos
  have hrpow :
      (M ^ (hasymp.beta / (1 - hasymp.beta))) ^ γ ≤
        (x ^ hasymp.beta) ^ γ :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg hM_pos.le _) hMpow_le_xpow hγ_pos.le
  have hleft :
      (M ^ (hasymp.beta / (1 - hasymp.beta))) ^ γ = M := by
    rw [← Real.rpow_mul hM_pos.le]
    have hmul : hasymp.beta / (1 - hasymp.beta) * γ = 1 := by
      dsimp [γ]
      field_simp [hasymp.beta_pos.ne', hden_pos.ne']
    rw [hmul]
    simp
  have hright :
      (x ^ hasymp.beta) ^ γ = x ^ (1 - hasymp.beta) := by
    rw [← Real.rpow_mul hasymp.log_inputSize_pos.le]
    have hmul : hasymp.beta * γ = 1 - hasymp.beta := by
      dsimp [γ]
      field_simp [hasymp.beta_pos.ne']
    rw [hmul]
  have hM_le_xpow : M ≤ x ^ (1 - hasymp.beta) := by
    simpa [hleft, hright] using hrpow
  have hM_ge_ratio :
      (((B : ℝ) + 1) / hasymp.dimLowerConst) ≤ M := by
    dsimp [M]
    exact le_max_right _ _
  have hB_le_LM : (B : ℝ) ≤ hasymp.dimLowerConst * M := by
    have hmul :=
      mul_le_mul_of_nonneg_left hM_ge_ratio hasymp.dimLowerConst_pos.le
    have hcancel :
        hasymp.dimLowerConst *
            (((B : ℝ) + 1) / hasymp.dimLowerConst) =
          (B : ℝ) + 1 := by
      field_simp [hasymp.dimLowerConst_pos.ne']
    linarith
  have hLM_le :
      hasymp.dimLowerConst * M ≤
        hasymp.dimLowerConst * x ^ (1 - hasymp.beta) :=
    mul_le_mul_of_nonneg_left hM_le_xpow hasymp.dimLowerConst_pos.le
  have hdim_lower :
      hasymp.dimLowerConst * x ^ (1 - hasymp.beta) ≤ (D.dim : ℝ) := by
    simpa [D, x] using hasymp.dim_lower
  have hB_le_D : (B : ℝ) ≤ (D.dim : ℝ) :=
    hB_le_LM.trans (hLM_le.trans hdim_lower)
  exact_mod_cast hB_le_D

/-- The product-check dimension is positive in the paper's Lemma 3.3
asymptotic regime.  This is the non-asymptotic consequence of the lower
`D = Ω(log^{1-β} n)` hypothesis used when the §4.7 schedule takes the full
dimension as a digit height. -/
theorem PaperCRLemma33AsymptoticRegime.prodCheckDim_pos
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard) :
    0 < (prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hxpow_pos : 0 < x ^ (1 - hasymp.beta) :=
    Real.rpow_pos_of_pos hasymp.log_inputSize_pos _
  have hleft_pos :
      0 < hasymp.dimLowerConst * x ^ (1 - hasymp.beta) :=
    mul_pos hasymp.dimLowerConst_pos hxpow_pos
  have hD_pos_real : 0 < (D.dim : ℝ) := by
    exact hleft_pos.trans_le (by simpa [D, x] using hasymp.dim_lower)
  exact_mod_cast hD_pos_real

/-- Large-field threshold ensuring the logarithmic input scale is already at
least `e`.

This is the finite extraction used whenever §4.7 switches from powers of
`log n` to powers of `log log n`: it makes `log log n ≥ 1`, so monotonicity
and affine poly-log-log estimates can be applied without extra side cases. -/
theorem PaperCRLemma33AsymptoticRegime.exists_exp_one_le_log_inputSize_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      Real.exp 1 ≤ Real.log (baseline.inputSize : ℝ) := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let q₀ : ℝ :=
    Real.exp (hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta)
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog := Real.log_le_log hq₀_pos hlarge
    simpa [q₀] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hexp_pow_le_xpow :
      (Real.exp 1) ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  exact
    (Real.rpow_le_rpow_iff (by positivity : 0 ≤ Real.exp 1)
      hasymp.log_inputSize_pos.le hasymp.beta_pos).mp hexp_pow_le_xpow

/-- Finite field-size extraction for any fixed lower bound on
`log(inputSize)`.

The paper repeatedly passes from a real threshold in the asymptotic variable
`log n` to a field-size threshold using `|F| = 2^{Θ(log^β n)}`.  This theorem
names that extraction once. -/
theorem PaperCRLemma33AsymptoticRegime.exists_log_inputSize_ge_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (X₀ : ℝ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      X₀ ≤ Real.log (baseline.inputSize : ℝ) ∧
        1 ≤ Real.log (baseline.inputSize : ℝ) := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let X : ℝ := max 1 X₀
  let q₀ : ℝ := Real.exp (hasymp.fieldLogUpperConst * X ^ hasymp.beta)
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hX_ge_one : 1 ≤ X := by
    dsimp [X]
    exact le_max_left 1 X₀
  have hX₀_le_X : X₀ ≤ X := by
    dsimp [X]
    exact le_max_right 1 X₀
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge_one
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog := Real.log_le_log hq₀_pos hlarge
    simpa [q₀] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hXpow_le_xpow : X ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hX_le_x : X ≤ x := by
    exact
      (Real.rpow_le_rpow_iff hX_pos.le hasymp.log_inputSize_pos.le
        hasymp.beta_pos).mp hXpow_le_xpow
  exact ⟨hX₀_le_X.trans hX_le_x, hX_ge_one.trans hX_le_x⟩

/-- Initial lower-degree envelope for the §4.7 recurrence.

The base reader `R₀` comes from the SP/product-check domain, whose active
lower degree is bounded by `|F|^{c₁}`.  Combining this with the upper side of
the paper's `|F| = 2^{Θ(log^β n)}` hypothesis gives the concrete exponential
envelope for `s_*(R₀)+1` used to start the induction (4.24). -/
theorem PaperCRLemma33AsymptoticRegime.initialLowerDeg_succ_le_exp_fieldUpper
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard) :
    (((prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg + 1 : ℕ) : ℝ) ≤
      Real.exp
        (Real.log 2 + hasymp.c₁ * hasymp.fieldLogUpperConst *
          (Real.log (baseline.inputSize : ℝ)) ^ hasymp.beta) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let q : ℝ := Fintype.card F
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let E : ℝ := hasymp.c₁ * hasymp.fieldLogUpperConst * x ^ hasymp.beta
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hxpow_nonneg : 0 ≤ x ^ hasymp.beta :=
    Real.rpow_nonneg hasymp.log_inputSize_pos.le _
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg
      (mul_nonneg hasymp.c₁_pos.le hasymp.fieldLogUpperConst_pos.le)
      hxpow_nonneg
  have hlower_q : (D.lowerDeg : ℝ) ≤ q ^ hasymp.c₁ := by
    simpa [D, q] using hasymp.lowerDeg_bound
  have hlog_scaled :
      hasymp.c₁ * Real.log q ≤
        hasymp.c₁ * (hasymp.fieldLogUpperConst * x ^ hasymp.beta) :=
    mul_le_mul_of_nonneg_left
      (by simpa [q, x] using hasymp.fieldLog_upper) hasymp.c₁_pos.le
  have hqpow_exp :
      q ^ hasymp.c₁ ≤ Real.exp E := by
    calc
      q ^ hasymp.c₁ = Real.exp (hasymp.c₁ * Real.log q) := by
        rw [Real.rpow_def_of_pos hq_pos]
        ring_nf
      _ ≤ Real.exp (hasymp.c₁ * (hasymp.fieldLogUpperConst * x ^ hasymp.beta)) :=
        Real.exp_le_exp.mpr hlog_scaled
      _ = Real.exp E := by
        congr 1
        simp [E, mul_assoc]
  have hlower_exp : (D.lowerDeg : ℝ) ≤ Real.exp E :=
    hlower_q.trans hqpow_exp
  have hexp_ge_one : 1 ≤ Real.exp E := by
    simpa using Real.exp_le_exp.mpr hE_nonneg
  calc
    (((D.lowerDeg + 1 : ℕ) : ℝ)) = (D.lowerDeg : ℝ) + 1 := by
      norm_num [Nat.cast_add]
    _ ≤ Real.exp E + 1 := by
      exact add_le_add hlower_exp le_rfl
    _ ≤ Real.exp E + Real.exp E := by
      linarith
    _ = 2 * Real.exp E := by
      ring
    _ = Real.exp (Real.log 2 + E) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ = Real.exp
        (Real.log 2 + hasymp.c₁ * hasymp.fieldLogUpperConst *
          (Real.log (baseline.inputSize : ℝ)) ^ hasymp.beta) := by
      rfl

/-- Finite extraction for the final §4.7 polylog-log stopping estimate.

From the paper's `|F| = 2^{Θ(log^β n)}` and
`D = Θ(log^{1-β} n)` hypotheses, every fixed constant times every fixed power
of `log log n` is eventually bounded by the product-check dimension.  This is
the analytic core needed after the last base-`2` power-substitution round,
where the active lower degree becomes polylog-logarithmic. -/
theorem PaperCRLemma33AsymptoticRegime.exists_const_mul_logLogInput_rpow_le_prodCheckDim_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (M p : ℝ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      M * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ p ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let Mpos : ℝ := max M 1
  have hden_pos : 0 < 1 - hasymp.beta := sub_pos.mpr hasymp.beta_lt_one
  have hMpos_pos : 0 < Mpos := by
    dsimp [Mpos]
    exact lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hsmall :
      ∀ᶠ y : ℝ in Filter.atTop,
        ‖Real.log y ^ p‖ ≤
          (hasymp.dimLowerConst / Mpos) * ‖y ^ (1 - hasymp.beta)‖ := by
    exact
      (isLittleO_log_rpow_rpow_atTop p hden_pos).def
        (div_pos hasymp.dimLowerConst_pos hMpos_pos)
  rcases Filter.eventually_atTop.1 hsmall with ⟨x₀, hx₀⟩
  let X : ℝ := max 1 x₀
  let q₀ : ℝ := Real.exp (hasymp.fieldLogUpperConst * X ^ hasymp.beta)
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hX_ge_one : 1 ≤ X := by
    dsimp [X]
    exact le_max_left 1 x₀
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge_one
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog := Real.log_le_log hq₀_pos hlarge
    simpa [q₀] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hXpow_le_xpow : X ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hX_le_x : X ≤ x := by
    exact
      (Real.rpow_le_rpow_iff hX_pos.le hasymp.log_inputSize_pos.le
        hasymp.beta_pos).mp hXpow_le_xpow
  have hx_ge_one : 1 ≤ x := hX_ge_one.trans hX_le_x
  have hx₀_le_x : x₀ ≤ x := by
    exact (le_max_right 1 x₀).trans hX_le_x
  have hsmall_x :
      ‖Real.log x ^ p‖ ≤
        (hasymp.dimLowerConst / Mpos) * ‖x ^ (1 - hasymp.beta)‖ :=
    hx₀ x hx₀_le_x
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx_ge_one
  have hxpow_nonneg : 0 ≤ x ^ (1 - hasymp.beta) :=
    Real.rpow_nonneg hasymp.log_inputSize_pos.le _
  have hsmall_x' :
      Real.log x ^ p ≤
        (hasymp.dimLowerConst / Mpos) * x ^ (1 - hasymp.beta) := by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nonneg p),
      Real.norm_of_nonneg hxpow_nonneg] using hsmall_x
  have hM_le_Mpos : M ≤ Mpos := by
    dsimp [Mpos]
    exact le_max_left M 1
  have hleft_le :
      M * Real.log x ^ p ≤ Mpos * Real.log x ^ p :=
    mul_le_mul_of_nonneg_right hM_le_Mpos
      (Real.rpow_nonneg hlog_nonneg p)
  have hright_le :
      Mpos * Real.log x ^ p ≤
        hasymp.dimLowerConst * x ^ (1 - hasymp.beta) := by
    calc
      Mpos * Real.log x ^ p ≤
          Mpos * ((hasymp.dimLowerConst / Mpos) *
            x ^ (1 - hasymp.beta)) := by
        exact mul_le_mul_of_nonneg_left hsmall_x' hMpos_pos.le
      _ = hasymp.dimLowerConst * x ^ (1 - hasymp.beta) := by
        field_simp [hMpos_pos.ne']
  have hdim_lower :
      hasymp.dimLowerConst * x ^ (1 - hasymp.beta) ≤ (D.dim : ℝ) := by
    simpa [D, x] using hasymp.dim_lower
  exact hleft_le.trans (hright_le.trans hdim_lower)

/-- §4.7 absorption for fixed powers of affine poly-log-log envelopes.

This is the asymptotic estimate used in the final stopping argument: after
the last base-`2` round, the linearization dimension is bounded by a fixed
natural power of an affine function of `log log n`, and
`D = Θ(log^{1-β} n)` eventually dominates every such quantity. -/
theorem PaperCRLemma33AsymptoticRegime.exists_affine_logLogInput_rpow_pow_le_prodCheckDim_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (A B p : ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      (A * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ p + B) ^ N ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let L : ℝ := Real.log x
  let M : ℝ := (A + B) ^ N
  let pN : ℝ := p * (N : ℝ)
  rcases hasymp.exists_const_mul_logLogInput_rpow_le_prodCheckDim_threshold
      M pN with ⟨qDim, hqDim⟩
  let qLog : ℝ :=
    Real.exp (hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta)
  let q₀ : ℝ := max qDim qLog
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hdim :
      M * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ pN ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) := by
    exact hqDim ((le_max_left qDim qLog).trans hlarge)
  have hqLog_pos : 0 < qLog := by
    dsimp [qLog]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog :=
      Real.log_le_log hqLog_pos ((le_max_right qDim qLog).trans hlarge)
    simpa [qLog] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hexp_pow_le_xpow :
      (Real.exp 1) ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hx_ge_exp : Real.exp 1 ≤ x := by
    exact
      (Real.rpow_le_rpow_iff (by positivity : 0 ≤ Real.exp 1)
        hasymp.log_inputSize_pos.le hasymp.beta_pos).mp hexp_pow_le_xpow
  have hL_ge_one : 1 ≤ L := by
    have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1) hx_ge_exp
    simpa [L] using hlog
  have hL_nonneg : 0 ≤ L := zero_le_one.trans hL_ge_one
  have hLp_ge_one : 1 ≤ L ^ p := Real.one_le_rpow hL_ge_one hp
  have hBterm : B ≤ B * L ^ p := by
    calc
      B = B * 1 := by ring
      _ ≤ B * L ^ p := mul_le_mul_of_nonneg_left hLp_ge_one hB
  have hbase_le :
      A * L ^ p + B ≤ (A + B) * L ^ p := by
    calc
      A * L ^ p + B ≤ A * L ^ p + B * L ^ p := by
        exact add_le_add le_rfl hBterm
      _ = (A + B) * L ^ p := by ring
  have hbase_nonneg : 0 ≤ A * L ^ p + B := by
    positivity
  have hpow_le :
      (A * L ^ p + B) ^ N ≤ ((A + B) * L ^ p) ^ N :=
    pow_le_pow_left₀ hbase_nonneg hbase_le N
  have hrewrite :
      ((A + B) * L ^ p) ^ N = M * L ^ pN := by
    have hLp_pow : (L ^ p) ^ N = L ^ pN := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_nonneg]
    simp [M, pN, mul_pow, hLp_pow]
  have hleft :
      (A * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ p + B) ^ N ≤
        M * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ pN := by
    simpa [x, L, hrewrite] using hpow_le
  exact hleft.trans hdim

/-- Finite field-size extraction for the basic §4.7 degree-window separation:
if `c₁ < c₂`, then any fixed constant multiple of `q^c₁` is eventually bounded
by `q^c₂`. -/
theorem exists_const_mul_rpow_le_rpow_threshold
    {B c₁ c₂ : ℝ} (hc : c₁ < c₂) :
    ∃ q₀ : ℝ, ∀ q : ℝ, q₀ ≤ q → 1 ≤ q →
      B * q ^ c₁ ≤ q ^ c₂ := by
  let γ : ℝ := c₂ - c₁
  have hγ : 0 < γ := by
    dsimp [γ]
    linarith
  have htend :
      Filter.Tendsto (fun q : ℝ => q ^ γ)
        Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hγ
  rw [Filter.tendsto_atTop_atTop] at htend
  rcases htend B with ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro q hlarge hqone
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hqone
  have hlargePow : B ≤ q ^ γ := hq₀ q hlarge
  have hqpow_nonneg : 0 ≤ q ^ c₁ := (Real.rpow_pos_of_pos hqpos c₁).le
  have hmul := mul_le_mul_of_nonneg_right hlargePow hqpow_nonneg
  calc
    B * q ^ c₁ ≤ q ^ γ * q ^ c₁ := hmul
    _ = q ^ c₂ := by
      rw [← Real.rpow_add hqpos]
      congr 1
      dsimp [γ]
      ring

/-- A fixed constant multiple of the paper reader threshold
`ρ = |F|^{-1/8}` is eventually dominated by the round-`K` inner threshold
`(A_K ρ^{c_K})^{3/4}`.

This is the explicit finite version of the hidden §4.7 constant absorption
used when a composition round has inner dimension `O(log^{1-β} n)` rather than
literally at most the product-check dimension. -/
theorem exists_nat_mul_claim34ReaderRho_le_crRoundInnerRho_threshold
    (F : Type) [Field F] [Fintype F] {A₀ Cp : ℝ}
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp) (K B : ℕ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      (B : ℝ) * claim34ReaderRho F ≤
        (crErrorConst A₀ Cp K *
            (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) := by
  let e : ℝ := crExponent K * ((3 : ℝ) / 4)
  have he_pos : 0 < e := by
    dsimp [e]
    exact mul_pos (crExponent_pos K) (by norm_num)
  have he_lt_one : e < 1 := by
    have hK := crExponent_le_one_third K
    dsimp [e]
    nlinarith
  have hexp_lt : (-(1 : ℝ) / 8) < (-(1 : ℝ) / 8) * e := by
    nlinarith
  rcases exists_const_mul_rpow_le_rpow_threshold
      (B := (B : ℝ)) hexp_lt with
    ⟨qPow, hqPow⟩
  refine ⟨max 1 qPow, ?_⟩
  intro hlarge
  let q : ℝ := Fintype.card F
  have hqPowLarge : qPow ≤ q := by
    dsimp [q]
    exact (le_max_right 1 qPow).trans hlarge
  have hq_one : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_one
  have hpow :
      (B : ℝ) * q ^ (-(1 : ℝ) / 8) ≤
        q ^ ((-(1 : ℝ) / 8) * e) :=
    hqPow q hqPowLarge hq_one
  have hρ_pos : 0 < claim34ReaderRho F := claim34ReaderRho_pos F
  have hρpow_nonneg : 0 ≤ (claim34ReaderRho F) ^ crExponent K :=
    Real.rpow_nonneg hρ_pos.le _
  have hinnerBase :
      (claim34ReaderRho F ^ crExponent K) ^ ((3 : ℝ) / 4) =
        q ^ ((-(1 : ℝ) / 8) * e) := by
    calc
      (claim34ReaderRho F ^ crExponent K) ^ ((3 : ℝ) / 4)
          = claim34ReaderRho F ^ (crExponent K * ((3 : ℝ) / 4)) := by
            rw [← Real.rpow_mul hρ_pos.le]
      _ = (q ^ (-(1 : ℝ) / 8)) ^ e := by
            simp [claim34ReaderRho, q, e]
      _ = q ^ ((-(1 : ℝ) / 8) * e) := by
            rw [Real.rpow_mul hq_pos.le]
  have hA : 1 ≤ crErrorConst A₀ Cp K :=
    crErrorConst_ge_one hA₀ hCp K
  have hmul :
      (claim34ReaderRho F) ^ crExponent K ≤
        crErrorConst A₀ Cp K * (claim34ReaderRho F) ^ crExponent K := by
    calc
      (claim34ReaderRho F) ^ crExponent K =
          1 * (claim34ReaderRho F) ^ crExponent K := by ring
      _ ≤ crErrorConst A₀ Cp K * (claim34ReaderRho F) ^ crExponent K :=
          mul_le_mul_of_nonneg_right hA hρpow_nonneg
  have hroot :
      (claim34ReaderRho F ^ crExponent K) ^ ((3 : ℝ) / 4) ≤
        (crErrorConst A₀ Cp K *
            (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hρpow_nonneg hmul (by norm_num)
  calc
    (B : ℝ) * claim34ReaderRho F
        = (B : ℝ) * q ^ (-(1 : ℝ) / 8) := by
          simp [claim34ReaderRho, q]
    _ ≤ q ^ ((-(1 : ℝ) / 8) * e) := hpow
    _ = (claim34ReaderRho F ^ crExponent K) ^ ((3 : ℝ) / 4) :=
        hinnerBase.symm
    _ ≤ (crErrorConst A₀ Cp K *
          (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) := hroot

/-- Round-`K` constant-factor threshold transfer.

If the inner SubSp dimension is bounded by `B` times the product-check
dimension and the inner upper-degree is bounded by the product-check upper
degree, then the base Lemma 4.2 threshold plus the large-field absorption above
implies the round-`K` Lemma 4.2 threshold. -/
theorem crRoundInnerThreshold_of_spBaseThreshold_nat_mul
    (F : Type) [Field F] [Fintype F] {A₀ Cp C c : ℝ}
    {B dInner dBase rInner rBase K : ℕ}
    (hC : 0 < C) (hc : 2 ≤ c) (hB : 0 < B)
    (hdim : dInner ≤ B * dBase) (hr : rInner ≤ rBase)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F) dBase rBase c <
        claim34ReaderRho F)
    (habsorb :
      (B : ℝ) * claim34ReaderRho F ≤
        (crErrorConst A₀ Cp K *
            (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4)) :
    C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c <
      (crErrorConst A₀ Cp K *
          (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) := by
  have hscale :
      RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c ≤
        (B : ℝ) * RazSafra.rs97ErrorScalePlus (F := F) dBase rBase c :=
    rs97ErrorScalePlus_le_nat_mul_of_dim_le_nat_mul_upperDeg_le F hc hdim hr
  have hleft :
      C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c ≤
        (B : ℝ) *
          (C * RazSafra.rs97ErrorScalePlus (F := F) dBase rBase c) := by
    calc
      C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c
          ≤ C * ((B : ℝ) *
              RazSafra.rs97ErrorScalePlus (F := F) dBase rBase c) :=
            mul_le_mul_of_nonneg_left hscale hC.le
      _ = (B : ℝ) *
            (C * RazSafra.rs97ErrorScalePlus (F := F) dBase rBase c) := by
            ring
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast hB
  have hbaseMul :
      (B : ℝ) *
          (C * RazSafra.rs97ErrorScalePlus (F := F) dBase rBase c) <
        (B : ℝ) * claim34ReaderRho F :=
    mul_lt_mul_of_pos_left hthreshold hBpos
  exact (lt_of_le_of_lt hleft hbaseMul).trans_le habsorb

/-- Uniform finite version of
`exists_nat_mul_claim34ReaderRho_le_crRoundInnerRho_threshold`.

The CR schedule has a constant number of rounds, so §4.7 chooses one
large-field threshold that absorbs the same fixed dimension constant in every
composition round. -/
theorem exists_nat_mul_claim34ReaderRho_le_crRoundInnerRho_threshold_upto
    (F : Type) [Field F] [Fintype F] {A₀ Cp : ℝ}
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp) (N B : ℕ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ K : ℕ, K ≤ N →
        (B : ℝ) * claim34ReaderRho F ≤
          (crErrorConst A₀ Cp K *
              (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) := by
  induction N with
  | zero =>
      rcases exists_nat_mul_claim34ReaderRho_le_crRoundInnerRho_threshold
          F hA₀ hCp 0 B with
        ⟨q₀, hq₀⟩
      refine ⟨q₀, ?_⟩
      intro hlarge K hK
      have hK_zero : K = 0 := by omega
      subst K
      exact hq₀ hlarge
  | succ N ih =>
      rcases ih with ⟨qPrev, hqPrev⟩
      rcases exists_nat_mul_claim34ReaderRho_le_crRoundInnerRho_threshold
          F hA₀ hCp (N + 1) B with
        ⟨qLast, hqLast⟩
      refine ⟨max qPrev qLast, ?_⟩
      intro hlarge K hK
      by_cases hKN : K ≤ N
      · exact hqPrev ((le_max_left qPrev qLast).trans hlarge) K hKN
      · have hKlast : K = N + 1 := by omega
        subst K
        exact hqLast ((le_max_right qPrev qLast).trans hlarge)

/-- Uniform round-threshold transfer for §4.7 schedules with bounded active
dimension.

This is the threshold theorem used by the constructor: if every inner composition
domain has dimension at most `B · D` and upper degree at most the original
product-check upper-degree window, then one finite large-field threshold makes
all round-`K` Lemma 4.2 threshold inequalities follow from the base threshold
recorded in `paperCRThresholdRegime`. -/
theorem exists_crRoundInnerThreshold_of_spBaseThreshold_nat_mul_upto
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    {A₀ Cp C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp)
    {B : ℕ} (hB : 0 < B) (N : ℕ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ K : ℕ, K ≤ N →
      ∀ {dInner rInner : ℕ},
        dInner ≤ B *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim →
        rInner ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c <
          (crErrorConst A₀ Cp K *
              (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) := by
  rcases exists_nat_mul_claim34ReaderRho_le_crRoundInnerRho_threshold_upto
      F hA₀ hCp N B with
    ⟨qAbsorb, hAbsorb⟩
  refine ⟨qAbsorb, ?_⟩
  intro hlarge K hK dInner rInner hdim hr
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c <
        claim34ReaderRho F := by
    simpa [D] using hregime.threshold C c hconstants
  exact
    crRoundInnerThreshold_of_spBaseThreshold_nat_mul
      F hconstants.1 hconstants.2.1 hB
      (by simpa [D] using hdim) (by simpa [D] using hr)
      hthreshold (hAbsorb hlarge K hK)

/-- Round field-gap transfer from a product-check upper-degree bound.

For power-substitution rounds the inner SubSp upper degree is
`r_*(R_i)/b_i^(t_i-1)`, not the final degree-one numerator handled by
`exists_crSquareFieldGap_threshold`.  This §4.7 lemma is used by the recursive
constructor and does not depend on it: if that numerator is bounded by the
original product-check upper-degree window, then the product-check square-gap
estimate and `ρ ≤ ρ_i` give the Lemma 4.2 field input for round `K`. -/
theorem crRoundInnerFieldGap_of_prodCheckUpper_bound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (baseline : GapQSBaseline F)
    {A₀ Cp : ℝ} {K rInner : ℕ}
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp)
    (hr :
      rInner ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg) :
    ((rInner : ℝ) / (Fintype.card F : ℝ)) ≤
      ((crErrorConst A₀ Cp K *
          (claim34ReaderRho F) ^ crExponent K) ^
        ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4 := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let inner : ℝ :=
    (crErrorConst A₀ Cp K *
      (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4)
  have hcard_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hrReal : (rInner : ℝ) ≤ (D.upperDeg : ℝ) := by
    exact_mod_cast hr
  have hdiv :
      ((rInner : ℝ) / (Fintype.card F : ℝ)) ≤
        ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) :=
    div_le_div_of_nonneg_right hrReal hcard_pos.le
  have hbase :
      ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤
        (claim34ReaderRho F) ^ (2 : ℕ) / 4 := by
    simpa [D, claim34ReaderRho] using
      prodCheckDomain_spBaseFieldGap_eighth F baseline.Ψ.d hcard
  have hρinner :
      claim34ReaderRho F ≤ inner := by
    simpa [inner] using
      claim34ReaderRho_le_crRoundInnerRho F hA₀ hCp K
  have hρ_nonneg : 0 ≤ claim34ReaderRho F :=
    (claim34ReaderRho_pos F).le
  have hinner_nonneg : 0 ≤ inner := hρ_nonneg.trans hρinner
  have hsquare :
      (claim34ReaderRho F) ^ (2 : ℕ) / 4 ≤ inner ^ (2 : ℕ) / 4 := by
    have hpow :
        (claim34ReaderRho F) ^ (2 : ℕ) ≤ inner ^ (2 : ℕ) :=
      pow_le_pow_left₀ hρ_nonneg hρinner 2
    nlinarith
  exact hdiv.trans (hbase.trans (by simpa [inner] using hsquare))

/-- Uniform per-round Lemma 4.2 numeric inputs from plain §4.7 bounds.

These inputs follow from plain bounds and do not depend on the recursive schedule
constructor.  After choosing one finite large-field threshold, any round whose
inner SubSp dimension is bounded by `B · D.dim` and whose inner upper degree
is bounded by the original product-check upper-degree window automatically has
the Lemma 4.2 threshold, raw-loss, field-gap, and Claim 4.13 budget inputs.
-/
theorem exists_crRoundLemma42Inputs_of_bounds_upto
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    {A₀ Cp C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp) (hCp_eq : Cp = C + 7)
    {B : ℕ} (hB : 0 < B) (N : ℕ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ K : ℕ, K ≤ N →
      ∀ {dInner rInner : ℕ},
        dInner ≤ B *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim →
        rInner ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        let inner :=
          (crErrorConst A₀ Cp K *
              (claim34ReaderRho F) ^ crExponent K) ^
            ((3 : ℝ) / 4)
        inner ≤ 1 ∧
          C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c < inner ∧
          1 / (Fintype.card F : ℝ) ≤ inner ^ ((1 : ℝ) / 3) ∧
          ((rInner : ℝ) / (Fintype.card F : ℝ)) ≤
            inner ^ (2 : ℕ) / 4 ∧
          C * inner ^ ((1 : ℝ) / 3) +
              SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
            Cp * inner ^ ((1 : ℝ) / 3) := by
  subst Cp
  have hA₀_nonneg : 0 ≤ A₀ := by linarith
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one hA₀
  rcases exists_crInnerRho_le_one_threshold_upto
      (A₀ := A₀) (Cp := C + 7) hA₀_nonneg hCp N with
    ⟨qInner, hqInner⟩
  rcases
      exists_crRoundInnerThreshold_of_spBaseThreshold_nat_mul_upto
        F baseline hregime hconstants hA₀ hCp hB N with
    ⟨qThreshold, hqThreshold⟩
  rcases exists_crRawLoss_threshold_upto
      (A₀ := A₀) (Cp := C + 7) hA₀_pos hCp N with
    ⟨qRaw, hqRaw⟩
  refine ⟨max qInner (max qThreshold qRaw), ?_⟩
  intro hlarge K hK dInner rInner hdim hr
  let inner : ℝ :=
    (crErrorConst A₀ (C + 7) K *
        (claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4)
  have hcard_one : 1 ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))
  have hlargeInner : qInner ≤ (Fintype.card F : ℝ) :=
    (le_max_left qInner (max qThreshold qRaw)).trans hlarge
  have hlargeThreshold : qThreshold ≤ (Fintype.card F : ℝ) :=
    ((le_max_left qThreshold qRaw).trans
      (le_max_right qInner (max qThreshold qRaw))).trans hlarge
  have hlargeRaw : qRaw ≤ (Fintype.card F : ℝ) :=
    ((le_max_right qThreshold qRaw).trans
      (le_max_right qInner (max qThreshold qRaw))).trans hlarge
  have hinner_le_one : inner ≤ 1 := by
    simpa [inner, claim34ReaderRho] using
      hqInner (Fintype.card F : ℝ) hlargeInner hcard_one K hK
  have hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c < inner := by
    simpa [inner, claim34ReaderRho] using
      hqThreshold hlargeThreshold K hK hdim hr
  have hraw :
      1 / (Fintype.card F : ℝ) ≤ inner ^ ((1 : ℝ) / 3) := by
    simpa [inner, claim34ReaderRho] using
      hqRaw (Fintype.card F : ℝ) hlargeRaw hcard_one K hK
  have hfield :
      ((rInner : ℝ) / (Fintype.card F : ℝ)) ≤
        inner ^ (2 : ℕ) / 4 := by
    simpa [inner] using
      crRoundInnerFieldGap_of_prodCheckUpper_bound
        F (hcard := hcard) baseline hA₀ hCp
        (K := K) (rInner := rInner) hr
  have hrawInv :
      (Fintype.card F : ℝ)⁻¹ ≤ inner ^ ((1 : ℝ) / 3) := by
    simpa [one_div] using hraw
  have hslack :
      SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        7 * inner ^ ((1 : ℝ) / 3) := by
    exact
      (SubspaceVsPoint.Claims.claim413PlaneSlack_le_seven_inv_card
        (F := F)).trans
        (mul_le_mul_of_nonneg_left hrawInv (by norm_num : (0 : ℝ) ≤ 7))
  have hbudget :
      C * inner ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        (C + 7) * inner ^ ((1 : ℝ) / 3) := by
    nlinarith [hslack]
  exact
    ⟨by simpa [inner] using hinner_le_one,
      by simpa [inner] using hthreshold,
      by simpa [inner] using hraw,
      by simpa [inner] using hfield,
      by simpa [inner] using hbudget⟩

/-- Logarithmic factors are eventually dominated by any positive power.

This is the finite scalar form used in §4.7 when a polylogarithmic transition
loss is absorbed into the initial lower/upper-degree gap. -/
theorem exists_const_mul_log_le_const_mul_rpow_threshold
    {A E β : ℝ} (hE : 0 < E) (hβ : 0 < β) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 1 ≤ x →
      A * Real.log x ≤ E * x ^ β := by
  let Apos : ℝ := max A 1
  have hApos_pos : 0 < Apos := by
    dsimp [Apos]
    exact lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hsmall :
      ∀ᶠ y : ℝ in Filter.atTop,
        ‖Real.log y ^ (1 : ℝ)‖ ≤ (E / Apos) * ‖y ^ β‖ := by
    exact
      (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hβ).def
        (div_pos hE hApos_pos)
  rcases Filter.eventually_atTop.1 hsmall with ⟨x₀, hx₀⟩
  refine ⟨max 1 x₀, ?_⟩
  intro x hx hge_one
  have hx₀_le : x₀ ≤ x := (le_max_right 1 x₀).trans hx
  have hx_nonneg : 0 ≤ x := zero_le_one.trans hge_one
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hge_one
  have hxpow_nonneg : 0 ≤ x ^ β := Real.rpow_nonneg hx_nonneg _
  have hsmall_x :
      Real.log x ≤ (E / Apos) * x ^ β := by
    have h := hx₀ x hx₀_le
    simpa [Real.rpow_one, Real.norm_of_nonneg hlog_nonneg,
      Real.norm_of_nonneg hxpow_nonneg] using h
  have hA_le : A ≤ Apos := by
    dsimp [Apos]
    exact le_max_left A 1
  calc
    A * Real.log x ≤ Apos * Real.log x := by
      exact mul_le_mul_of_nonneg_right hA_le hlog_nonneg
    _ ≤ Apos * ((E / Apos) * x ^ β) := by
      exact mul_le_mul_of_nonneg_left hsmall_x hApos_pos.le
    _ = E * x ^ β := by
      field_simp [hApos_pos.ne']

/-- If `η < β`, then a fixed multiple of `x^η` is eventually bounded by a
fixed positive multiple of `x^β`.  This is the finite scalar form of the
strict exponent margin used throughout §4.7. -/
theorem exists_const_mul_rpow_le_const_mul_rpow_threshold
    {A E η β : ℝ} (hE : 0 < E) (hηβ : η < β) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 1 ≤ x →
      A * x ^ η ≤ E * x ^ β := by
  rcases exists_const_mul_rpow_le_rpow_threshold
      (B := A / E) hηβ with
    ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_⟩
  intro x hx hge_one
  have h := hx₀ x hx hge_one
  have hmul := mul_le_mul_of_nonneg_left h hE.le
  calc
    A * x ^ η = E * ((A / E) * x ^ η) := by
      field_simp [hE.ne']
    _ ≤ E * x ^ β := hmul

/-- The product-check lower/upper degree windows in Lemma 3.3 have the paper's
eventual separation: any fixed constant multiple of the lower-degree window
is eventually below the upper-degree window.  This is the finite form of the
initial `s_*(R₀)/r_*(R₀) = |F|^{c₁-c₂}` margin used in §4.7. -/
theorem PaperCRLemma33AsymptoticRegime.exists_const_mul_lowerDeg_le_upperDeg_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℝ} (hB : 0 < B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      B *
          ((prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) := by
  rcases exists_const_mul_rpow_le_rpow_threshold
      (B := B) hasymp.c₁_lt_c₂ with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge
  let q : ℝ := Fintype.card F
  have hqone : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card F))
  have hsep : B * q ^ hasymp.c₁ ≤ q ^ hasymp.c₂ :=
    hq₀ q hlarge hqone
  have hlow :
      ((prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) ≤
        q ^ hasymp.c₁ := by
    simpa [q] using hasymp.lowerDeg_bound
  have hup :
      q ^ hasymp.c₂ ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) := by
    simpa [q] using hasymp.upperDeg_bound
  exact (mul_le_mul_of_nonneg_left hlow hB.le).trans (hsep.trans hup)

/-- Natural-number form of the §4.7 initial degree-gap margin: any fixed
natural multiplicative loss can eventually be absorbed by the product-check
upper-degree window. -/
theorem PaperCRLemma33AsymptoticRegime.exists_nat_mul_lowerDeg_le_upperDeg_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℕ} (hB : 0 < B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      B *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  rcases hasymp.exists_const_mul_lowerDeg_le_upperDeg_threshold
      (B := (B : ℝ)) (by exact_mod_cast hB) with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge
  exact_mod_cast hq₀ hlarge

/-- §4.7 lower/upper-degree gap absorption.

This is the finite version of the paper's paragraph after Equation (4.24):
the initial ratio `s_*(R₀)/r_*(R₀) ≤ |F|^{c₁-c₂}` absorbs any fixed
polylogarithmic factor times a sub-`β` exponential factor over the constant
number of CR rounds.  The theorem is stated directly against the concrete
product-check degree window, so it applies directly to the recursive schedule's
Proposition 4.19 gap checks. -/
theorem PaperCRLemma33AsymptoticRegime.exists_polylog_subexp_lowerDeg_le_upperDeg_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A B p η : ℝ} (hη : η < hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      A * (Real.log (baseline.inputSize : ℝ)) ^ p *
          Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
          ((prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let q : ℝ := Fintype.card F
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let gap : ℝ := hasymp.c₂ - hasymp.c₁
  let E : ℝ := gap * hasymp.fieldLogLowerConst / 4
  let Apos : ℝ := max A 1
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    linarith [hasymp.c₁_lt_c₂]
  have hE_pos : 0 < E := by
    dsimp [E]
    exact div_pos (mul_pos hgap_pos hasymp.fieldLogLowerConst_pos) (by norm_num)
  have hApos_pos : 0 < Apos := by
    dsimp [Apos]
    exact lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hA_le_Apos : A ≤ Apos := by
    dsimp [Apos]
    exact le_max_left A 1
  have hApos_ge_one : 1 ≤ Apos := by
    dsimp [Apos]
    exact le_max_right A 1
  rcases exists_const_mul_rpow_le_const_mul_rpow_threshold
      (A := Real.log Apos) (E := E) (η := 0) (β := hasymp.beta)
      hE_pos hasymp.beta_pos with
    ⟨xConst, hxConst⟩
  rcases exists_const_mul_rpow_le_const_mul_rpow_threshold
      (A := B) (E := E) (η := η) (β := hasymp.beta)
      hE_pos hη with
    ⟨xExp, hxExp⟩
  rcases exists_const_mul_log_le_const_mul_rpow_threshold
      (A := p) (E := E) hE_pos hasymp.beta_pos with
    ⟨xLog, hxLog⟩
  let X : ℝ := max 1 (max xConst (max xExp xLog))
  let q₀ : ℝ := Real.exp (hasymp.fieldLogUpperConst * X ^ hasymp.beta)
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hX_ge_one : 1 ≤ X := by
    dsimp [X]
    exact le_max_left 1 (max xConst (max xExp xLog))
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge_one
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤ Real.log q := by
    have hlog := Real.log_le_log hq₀_pos hlarge
    simpa [q₀, q] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x, q] using hasymp.fieldLog_upper)
  have hXpow_le_xpow : X ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hX_le_x : X ≤ x := by
    exact
      (Real.rpow_le_rpow_iff hX_pos.le hasymp.log_inputSize_pos.le
        hasymp.beta_pos).mp hXpow_le_xpow
  have hx_ge_one : 1 ≤ x := hX_ge_one.trans hX_le_x
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hx_nonneg : 0 ≤ x := hx_pos.le
  have hxpow_nonneg : 0 ≤ x ^ hasymp.beta :=
    Real.rpow_nonneg hx_nonneg _
  have hxConst_le : xConst ≤ x := by
    exact (le_max_left xConst (max xExp xLog)).trans
      ((le_max_right 1 (max xConst (max xExp xLog))).trans hX_le_x)
  have hxExp_le : xExp ≤ x := by
    exact ((le_max_left xExp xLog).trans
      (le_max_right xConst (max xExp xLog))).trans
      ((le_max_right 1 (max xConst (max xExp xLog))).trans hX_le_x)
  have hxLog_le : xLog ≤ x := by
    exact ((le_max_right xExp xLog).trans
      (le_max_right xConst (max xExp xLog))).trans
      ((le_max_right 1 (max xConst (max xExp xLog))).trans hX_le_x)
  have hconst_exp :
      A ≤ Real.exp (E * x ^ hasymp.beta) := by
    have hlogApos :
        Real.log Apos ≤ E * x ^ hasymp.beta := by
      have h := hxConst x hxConst_le hx_ge_one
      simpa [Real.rpow_zero] using h
    have hApos_le_exp :
        Apos ≤ Real.exp (E * x ^ hasymp.beta) :=
      (Real.log_le_iff_le_exp hApos_pos).mp hlogApos
    exact hA_le_Apos.trans hApos_le_exp
  have hsubexp_exp :
      Real.exp (B * x ^ η) ≤ Real.exp (E * x ^ hasymp.beta) := by
    exact Real.exp_le_exp.mpr (hxExp x hxExp_le hx_ge_one)
  have hpoly_exp :
      x ^ p ≤ Real.exp (E * x ^ hasymp.beta) := by
    rw [Real.rpow_def_of_pos hx_pos]
    exact Real.exp_le_exp.mpr (by
      have hlog := hxLog x hxLog_le hx_ge_one
      linarith)
  have hconsumption :
      A * x ^ p * Real.exp (B * x ^ η) ≤
        Real.exp (3 * E * x ^ hasymp.beta) := by
    have hleft :
        A * x ^ p ≤
          Real.exp (E * x ^ hasymp.beta) *
            Real.exp (E * x ^ hasymp.beta) := by
      exact mul_le_mul hconst_exp hpoly_exp
        (Real.rpow_nonneg hx_nonneg p) (Real.exp_pos _).le
    have hright :
        A * x ^ p * Real.exp (B * x ^ η) ≤
          (Real.exp (E * x ^ hasymp.beta) *
              Real.exp (E * x ^ hasymp.beta)) *
            Real.exp (E * x ^ hasymp.beta) := by
      exact mul_le_mul hleft hsubexp_exp (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hexp :
        (Real.exp (E * x ^ hasymp.beta) *
              Real.exp (E * x ^ hasymp.beta)) *
            Real.exp (E * x ^ hasymp.beta) =
          Real.exp (3 * E * x ^ hasymp.beta) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    exact hright.trans_eq hexp
  have hthreeE_le :
      3 * E * x ^ hasymp.beta ≤
        gap * hasymp.fieldLogLowerConst * x ^ hasymp.beta := by
    have hE_eq : 3 * E = (3 / 4) * (gap * hasymp.fieldLogLowerConst) := by
      dsimp [E]
      ring
    rw [hE_eq]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [mul_pos hgap_pos hasymp.fieldLogLowerConst_pos])
      hxpow_nonneg
  have hconsumption_gap :
      A * x ^ p * Real.exp (B * x ^ η) ≤
        Real.exp (gap * hasymp.fieldLogLowerConst * x ^ hasymp.beta) := by
    exact hconsumption.trans (Real.exp_le_exp.mpr hthreeE_le)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hgap_log_le :
      gap * hasymp.fieldLogLowerConst * x ^ hasymp.beta ≤ gap * Real.log q := by
    have hbase : hasymp.fieldLogLowerConst * x ^ hasymp.beta ≤ Real.log q := by
      simpa [x, q] using hasymp.fieldLog_lower
    nlinarith [hbase, hgap_pos]
  have hexp_gap_le_qpow :
      Real.exp (gap * hasymp.fieldLogLowerConst * x ^ hasymp.beta) ≤
        q ^ gap := by
    calc
      Real.exp (gap * hasymp.fieldLogLowerConst * x ^ hasymp.beta)
          ≤ Real.exp (gap * Real.log q) := Real.exp_le_exp.mpr hgap_log_le
      _ = q ^ gap := by
        rw [Real.rpow_def_of_pos hq_pos]
        ring_nf
  have hconsume_q :
      A * x ^ p * Real.exp (B * x ^ η) ≤ q ^ gap :=
    hconsumption_gap.trans hexp_gap_le_qpow
  have hqgap_nonneg : 0 ≤ q ^ gap :=
    (Real.rpow_pos_of_pos hq_pos gap).le
  have hlower_nonneg : 0 ≤ (D.lowerDeg : ℝ) := by positivity
  have hwith_lower :
      A * x ^ p * Real.exp (B * x ^ η) * (D.lowerDeg : ℝ) ≤
        q ^ gap * (D.lowerDeg : ℝ) :=
    mul_le_mul_of_nonneg_right hconsume_q hlower_nonneg
  have hlower_bound :
      (D.lowerDeg : ℝ) ≤ q ^ hasymp.c₁ := by
    simpa [D, q] using hasymp.lowerDeg_bound
  have hq_to_upper :
      q ^ gap * (D.lowerDeg : ℝ) ≤ (D.upperDeg : ℝ) := by
    calc
      q ^ gap * (D.lowerDeg : ℝ) ≤ q ^ gap * q ^ hasymp.c₁ := by
        exact mul_le_mul_of_nonneg_left hlower_bound hqgap_nonneg
      _ = q ^ hasymp.c₂ := by
        rw [← Real.rpow_add hq_pos]
        congr 1
        dsimp [gap]
        ring
      _ ≤ (D.upperDeg : ℝ) := by
        simpa [D, q] using hasymp.upperDeg_bound
  simpa [x, D] using hwith_lower.trans hq_to_upper

/-- Natural-number form of the §4.7 lower/upper-degree gap absorption.

The recurrence proof ultimately produces concrete natural degree losses.  This
corollary puts the asymptotic margin above into the form needed by the
Proposition 4.19 `powerGap` checks: once a concrete consumed degree is bounded
by a polylogarithmic factor times a sub-`β` exponential factor times the initial
product-check lower degree, it is eventually below the product-check upper
degree. -/
theorem PaperCRLemma33AsymptoticRegime.exists_nat_le_upperDeg_threshold_of_polylog_subexp
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A B p η : ℝ} (hη : η < hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ M : ℕ,
        (M : ℝ) ≤
          A * (Real.log (baseline.inputSize : ℝ)) ^ p *
              Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) →
        M ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  rcases hasymp.exists_polylog_subexp_lowerDeg_le_upperDeg_threshold hη with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge M hM
  exact_mod_cast hM.trans (hq₀ hlarge)

/-- The rounded-base ceiling loss `3^t` is subexponential at the scale of the
paper's product-check dimension.

This is the finite version of the §4.7 bookkeeping hidden in the `O(·)`
notation: every scheduled digit height is at most
`D = Θ(log^{1-β} n)`, so the multiplicative rounding factor `3^t` is bounded
by `exp(O(log^{1-β} n))`. -/
theorem PaperCRLemma33AsymptoticRegime.three_pow_height_le_exp_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {height : ℕ}
    (hheight :
      height ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) :
    ((3 ^ height : ℕ) : ℝ) ≤
      Real.exp
        (Real.log 3 * hasymp.dimUpperConst *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta)) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  have hheightReal : (height : ℝ) ≤ (D.dim : ℝ) := by
    exact_mod_cast hheight
  have hlog3_nonneg : 0 ≤ Real.log 3 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  have hpow_eq :
      ((3 ^ height : ℕ) : ℝ) =
        Real.exp ((height : ℝ) * Real.log 3) := by
    calc
      ((3 ^ height : ℕ) : ℝ) = (3 : ℝ) ^ height := by
        norm_num [Nat.cast_pow]
      _ = (3 : ℝ) ^ (height : ℝ) := by
        rw [Real.rpow_natCast]
      _ = Real.exp ((height : ℝ) * Real.log 3) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
        ring_nf
  have hdim_bound :
      (D.dim : ℝ) ≤ hasymp.dimUpperConst * x ^ (1 - hasymp.beta) := by
    simpa [D, x] using hasymp.dim_upper
  have hexp_arg :
      (height : ℝ) * Real.log 3 ≤
        Real.log 3 * hasymp.dimUpperConst *
          x ^ (1 - hasymp.beta) := by
    calc
      (height : ℝ) * Real.log 3 ≤ (D.dim : ℝ) * Real.log 3 :=
        mul_le_mul_of_nonneg_right hheightReal hlog3_nonneg
      _ ≤ (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) * Real.log 3 :=
        mul_le_mul_of_nonneg_right hdim_bound hlog3_nonneg
      _ = Real.log 3 * hasymp.dimUpperConst *
            x ^ (1 - hasymp.beta) := by ring
  rw [hpow_eq]
  exact Real.exp_le_exp.mpr (by simpa [x] using hexp_arg)

/-! ### Section 4.7 round-count arithmetic -/

/-- The critical §4.7 exponent index
`i₀ = ceil(β / (1 - β))`.  The paper writes `i₀ := β/(1-β)` and suppresses
rounding; this is the finite-index version used by the formal schedule. -/
def paperCRSection47CriticalIndex (β : ℝ) : ℕ :=
  Nat.ceil (β / (1 - β))

/-- The rounded critical index is positive in the Lemma 3.3 regime
`0 < β < 1`. -/
theorem paperCRSection47CriticalIndex_pos
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt_one : β < 1) :
    0 < paperCRSection47CriticalIndex β := by
  have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hratio_pos : 0 < β / (1 - β) := div_pos hβ_pos hden_pos
  simpa [paperCRSection47CriticalIndex] using
    (Nat.ceil_pos.mpr hratio_pos)

/-- The number of power-substitution transitions before the final
linearization source.  With the paper's notation `K = i₀ + 2`, the final
linearization source is `R_{K-1} = R_{i₀+1}`, so the formal schedule records
`i₀ + 1` power rounds. -/
def paperCRSection47PowerRoundCount (β : ℝ) : ℕ :=
  paperCRSection47CriticalIndex β + 1

export ForMathlib (nat_sequence_le_initial_of_div_succ nat_sequence_le_of_mul_denoms_le_initial)

/-- Exact cumulative-loss comparison for the §4.7 power-substitution gap.

After replacing the true denominator `b_j^(t_j-1)` by the exact
Proposition 4.19 bound `s_j+1`, the cumulative loss for round `i` is bounded
by the product of the lower-degree windows already produced by the recurrence.
This is the finite arithmetic behind the paper's
`s_{i+1}/r_{i+1} = O((s_i/r_i) t_i b_i)` paragraph, stated without any
asymptotic notation. -/
theorem paperCRSection47_cumulative_powerDigit_loss_le_lower_product
    {lowerDeg dim height base denom : ℕ → ℕ} {i : ℕ}
    (hsucc :
      lowerDeg (i + 1) = dim i * height i * (base i - 1))
    (hdenom_le : ∀ j : ℕ, j < i → denom j ≤ lowerDeg j + 1) :
    (dim i * height i * (base i - 1) * (lowerDeg i + 1)) *
        (∏ j ∈ Finset.range i, denom j) ≤
      lowerDeg (i + 1) *
        (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) := by
  have hprod :
      (∏ j ∈ Finset.range i, denom j) ≤
        (∏ j ∈ Finset.range i, (lowerDeg j + 1)) := by
    apply Finset.prod_le_prod
    intro j hj
    exact hdenom_le j (by simpa using hj)
  rw [hsucc, Finset.prod_range_succ]
  calc
    (dim i * height i * (base i - 1) * (lowerDeg i + 1)) *
        (∏ j ∈ Finset.range i, denom j)
        ≤
      (dim i * height i * (base i - 1) * (lowerDeg i + 1)) *
        (∏ j ∈ Finset.range i, (lowerDeg j + 1)) := by
          exact Nat.mul_le_mul_left _ hprod
    _ =
      dim i * height i * (base i - 1) *
        ((∏ j ∈ Finset.range i, (lowerDeg j + 1)) * (lowerDeg i + 1)) := by
          ac_rfl

export ForMathlib (nat_prod_cast_le_exp_sum_of_bounds)

/-- Cumulative §4.7 lower-product split into the initial lower-degree window
and the later tail factors.

The gap argument must not charge the initial lower degree twice.  This finite
inequality packages the paper's split: the current successor factor and all
previous lower-degree windows are bounded by the complete product through
`i+1`, which then factors as the initial `s_0+1` term times the noninitial
tail. -/
theorem paperCRSection47_lower_product_le_initial_mul_tail
    (lowerDeg : ℕ → ℕ) (i : ℕ) :
    lowerDeg (i + 1) *
        (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) ≤
      (lowerDeg 0 + 1) *
        (∏ j ∈ (Finset.range (i + 2)).erase 0, (lowerDeg j + 1)) := by
  let f : ℕ → ℕ := fun j => lowerDeg j + 1
  let n : ℕ := i + 1
  have hhead : 0 ∈ Finset.range (n + 1) := by
    simp [n]
  have hprod_succ :
      lowerDeg n * (∏ j ∈ Finset.range n, f j) ≤
        (∏ j ∈ Finset.range (n + 1), f j) := by
    have hsucc_eq :
        (∏ j ∈ Finset.range (n + 1), f j) =
          (∏ j ∈ Finset.range n, f j) * f n := by
      rw [Finset.prod_range_succ]
    rw [hsucc_eq]
    calc
      lowerDeg n * (∏ j ∈ Finset.range n, f j)
          = (∏ j ∈ Finset.range n, f j) * lowerDeg n := by
            rw [Nat.mul_comm]
      _ ≤ (∏ j ∈ Finset.range n, f j) * f n := by
            exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hfactor :
      (∏ j ∈ Finset.range (n + 1), f j) =
        f 0 * (∏ j ∈ (Finset.range (n + 1)).erase 0, f j) := by
    rw [← Finset.prod_erase_mul _ _ hhead]
    rw [Nat.mul_comm]
  calc
    lowerDeg (i + 1) *
        (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1))
        = lowerDeg n * (∏ j ∈ Finset.range n, f j) := by
          simp [f, n]
    _ ≤ (∏ j ∈ Finset.range (n + 1), f j) := hprod_succ
    _ = f 0 * (∏ j ∈ (Finset.range (n + 1)).erase 0, f j) := hfactor
    _ =
      (lowerDeg 0 + 1) *
        (∏ j ∈ (Finset.range (i + 2)).erase 0, (lowerDeg j + 1)) := by
          simp [f, n]

/-- One-step extension of the cumulative lower-product.

The two late §4.7 rounds are handled by taking the
positive-prefix lower-product envelope and multiplying by the new lower-degree
window.  Since every produced lower degree is positive in the CR schedule,
`s_i+1 ≤ 2s_i`; this finite inequality packages that exact bookkeeping. -/
theorem paperCRSection47_lower_product_step_le
    (lowerDeg : ℕ → ℕ) {i : ℕ}
    (hi : 1 ≤ lowerDeg i) :
    lowerDeg (i + 1) *
        (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) ≤
      2 * lowerDeg (i + 1) *
        (lowerDeg i * (∏ j ∈ Finset.range i, (lowerDeg j + 1))) := by
  rw [Finset.prod_range_succ]
  have hsucc : lowerDeg i + 1 ≤ 2 * lowerDeg i := by
    omega
  calc
    lowerDeg (i + 1) *
        ((∏ j ∈ Finset.range i, (lowerDeg j + 1)) *
          (lowerDeg i + 1))
        ≤
      lowerDeg (i + 1) *
        ((∏ j ∈ Finset.range i, (lowerDeg j + 1)) *
          (2 * lowerDeg i)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsucc)
    _ =
      2 * lowerDeg (i + 1) *
        (lowerDeg i * (∏ j ∈ Finset.range i, (lowerDeg j + 1))) := by
        ac_rfl

/-- Two-step late-round extension of the cumulative lower-product.

This is the finite algebra used for the two exceptional §4.7 transitions:
the round that reaches the polylogarithmic critical lower degree and the
subsequent base-`2` round.  Once the two intermediate lower degrees are
positive, the cumulative loss after both transitions is the previous
cumulative loss multiplied by the two new lower-degree windows, up to the
explicit factor `4`. -/
theorem paperCRSection47_lower_product_two_steps_le
    (lowerDeg : ℕ → ℕ) {i : ℕ}
    (hi : 1 ≤ lowerDeg i) (his : 1 ≤ lowerDeg (i + 1)) :
    lowerDeg (i + 2) *
        (∏ j ∈ Finset.range (i + 2), (lowerDeg j + 1)) ≤
      4 * lowerDeg (i + 2) * lowerDeg (i + 1) *
        (lowerDeg i * (∏ j ∈ Finset.range i, (lowerDeg j + 1))) := by
  have hstep₁ :=
    paperCRSection47_lower_product_step_le lowerDeg (i := i) hi
  have hstep₂ :=
    paperCRSection47_lower_product_step_le lowerDeg (i := i + 1) his
  calc
    lowerDeg (i + 2) *
        (∏ j ∈ Finset.range (i + 2), (lowerDeg j + 1))
        ≤
      2 * lowerDeg (i + 2) *
        (lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1))) := by
        simpa [Nat.add_assoc] using hstep₂
    _ ≤
      2 * lowerDeg (i + 2) *
        (2 * lowerDeg (i + 1) *
          (lowerDeg i *
            (∏ j ∈ Finset.range i, (lowerDeg j + 1)))) := by
        exact Nat.mul_le_mul_left (2 * lowerDeg (i + 2)) hstep₁
    _ =
      4 * lowerDeg (i + 2) * lowerDeg (i + 1) *
        (lowerDeg i * (∏ j ∈ Finset.range i, (lowerDeg j + 1))) := by
        ring_nf

/-- Real-valued one-step version of the late lower-product extension.

If the cumulative product through round `i` is already bounded by `P`, and
the next lower degree is bounded by `A`, then extending the exact §4.7
lower-product by one positive late round costs only the explicit factor
`2 * A`. -/
theorem paperCRSection47_lower_product_step_cast_le
    {lowerDeg : ℕ → ℕ} {i : ℕ} {A P : ℝ}
    (hi : 1 ≤ lowerDeg i)
    (hnext : ((lowerDeg (i + 1) : ℕ) : ℝ) ≤ A)
    (hprev :
      (((lowerDeg i *
          (∏ j ∈ Finset.range i, (lowerDeg j + 1)) : ℕ) : ℝ)) ≤ P) :
    (((lowerDeg (i + 1) *
        (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
      2 * A * P := by
  have hfinite :=
    paperCRSection47_lower_product_step_le lowerDeg (i := i) hi
  have hcast :
      (((lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
        ((2 * lowerDeg (i + 1) *
            (lowerDeg i *
              (∏ j ∈ Finset.range i, (lowerDeg j + 1)) : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast hfinite
  let next : ℝ := ((lowerDeg (i + 1) : ℕ) : ℝ)
  let prev : ℝ :=
    ((lowerDeg i *
      (∏ j ∈ Finset.range i, (lowerDeg j + 1)) : ℕ) : ℝ)
  have hA_nonneg : 0 ≤ A := by
    exact (by positivity : 0 ≤ next).trans (by simpa [next] using hnext)
  have hprev_nonneg : 0 ≤ prev := by
    positivity
  have hmul : next * prev ≤ A * P := by
    exact mul_le_mul
      (by simpa [next] using hnext)
      (by simpa [prev] using hprev)
      hprev_nonneg hA_nonneg
  calc
    (((lowerDeg (i + 1) *
        (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ))
        ≤
      ((2 * lowerDeg (i + 1) *
          (lowerDeg i *
            (∏ j ∈ Finset.range i, (lowerDeg j + 1)) : ℕ) : ℕ) : ℝ) :=
        hcast
    _ = 2 * (next * prev) := by
      simp [next, prev, Nat.cast_mul, mul_assoc]
    _ ≤ 2 * (A * P) := by
      exact mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
    _ = 2 * A * P := by
      ring

/-- Real-valued two-step version of the late lower-product extension.

This is the exact algebraic shape needed for the two exceptional §4.7
rounds: the pre-critical polylogarithmic transition and the final base-`2`
transition.  It converts the prefix lower-product envelope plus
separate bounds on the two late lower degrees into the cumulative product
bound required by the Proposition 4.19 gap check. -/
theorem paperCRSection47_lower_product_two_steps_cast_le
    {lowerDeg : ℕ → ℕ} {i : ℕ} {A B P : ℝ}
    (hi : 1 ≤ lowerDeg i) (his : 1 ≤ lowerDeg (i + 1))
    (hnext : ((lowerDeg (i + 1) : ℕ) : ℝ) ≤ A)
    (hfinal : ((lowerDeg (i + 2) : ℕ) : ℝ) ≤ B)
    (hprev :
      (((lowerDeg i *
          (∏ j ∈ Finset.range i, (lowerDeg j + 1)) : ℕ) : ℝ)) ≤ P) :
    (((lowerDeg (i + 2) *
        (∏ j ∈ Finset.range (i + 2), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
      4 * B * A * P := by
  have hfinite :=
    paperCRSection47_lower_product_two_steps_le lowerDeg
      (i := i) hi his
  have hcast :
      (((lowerDeg (i + 2) *
          (∏ j ∈ Finset.range (i + 2), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
        ((4 * lowerDeg (i + 2) * lowerDeg (i + 1) *
            (lowerDeg i *
              (∏ j ∈ Finset.range i, (lowerDeg j + 1)) : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast hfinite
  let final : ℝ := ((lowerDeg (i + 2) : ℕ) : ℝ)
  let next : ℝ := ((lowerDeg (i + 1) : ℕ) : ℝ)
  let prev : ℝ :=
    ((lowerDeg i *
      (∏ j ∈ Finset.range i, (lowerDeg j + 1)) : ℕ) : ℝ)
  have hA_nonneg : 0 ≤ A := by
    exact (by positivity : 0 ≤ next).trans (by simpa [next] using hnext)
  have hB_nonneg : 0 ≤ B := by
    exact (by positivity : 0 ≤ final).trans (by simpa [final] using hfinal)
  have hprev_nonneg : 0 ≤ prev := by
    positivity
  have hnext_prev : next * prev ≤ A * P := by
    exact mul_le_mul
      (by simpa [next] using hnext)
      (by simpa [prev] using hprev)
      hprev_nonneg hA_nonneg
  have hfinal_all : final * (next * prev) ≤ B * (A * P) := by
    exact mul_le_mul
      (by simpa [final] using hfinal)
      hnext_prev
      (mul_nonneg (by positivity : 0 ≤ next) hprev_nonneg)
      hB_nonneg
  calc
    (((lowerDeg (i + 2) *
        (∏ j ∈ Finset.range (i + 2), (lowerDeg j + 1)) : ℕ) : ℝ))
        ≤
      ((4 * lowerDeg (i + 2) * lowerDeg (i + 1) *
          (lowerDeg i *
            (∏ j ∈ Finset.range i, (lowerDeg j + 1)) : ℕ) : ℕ) : ℝ) :=
        hcast
    _ = 4 * (final * (next * prev)) := by
      simp [final, next, prev, Nat.cast_mul, mul_assoc]
    _ ≤ 4 * (B * (A * P)) := by
      exact mul_le_mul_of_nonneg_left hfinal_all (by norm_num : (0 : ℝ) ≤ 4)
    _ = 4 * B * A * P := by
      ring

/-- Critical-index specialization of the late lower-product extensions.

For the paper's two exceptional §4.7 transitions, the positive-prefix product
ends at `i₀-1`.  This theorem fixes that indexing once: the one-step bound
controls the product needed for the pre-critical transition, and the two-step
bound controls the product needed for the final base-`2` transition. -/
theorem paperCRSection47_critical_late_lower_products_cast_le
    {lowerDeg : ℕ → ℕ} {crit : ℕ} {A B P : ℝ}
    (hcrit_pos : 0 < crit)
    (hpred_pos : 1 ≤ lowerDeg (crit - 1))
    (hcrit_lower_pos : 1 ≤ lowerDeg crit)
    (hcrit_bound : ((lowerDeg crit : ℕ) : ℝ) ≤ A)
    (hfinal_bound : ((lowerDeg (crit + 1) : ℕ) : ℝ) ≤ B)
    (hprefix :
      (((lowerDeg (crit - 1) *
          (∏ j ∈ Finset.range (crit - 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤ P) :
    (((lowerDeg crit *
        (∏ j ∈ Finset.range crit, (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
        2 * A * P ∧
      (((lowerDeg (crit + 1) *
        (∏ j ∈ Finset.range (crit + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
        4 * B * A * P := by
  have hpred_succ : crit - 1 + 1 = crit := by
    omega
  have hpred_two : crit - 1 + 2 = crit + 1 := by
    omega
  constructor
  · have h :=
      paperCRSection47_lower_product_step_cast_le
        (lowerDeg := lowerDeg) (i := crit - 1) hpred_pos
        (by simpa [hpred_succ] using hcrit_bound)
        hprefix
    simpa [hpred_succ] using h
  · have h :=
      paperCRSection47_lower_product_two_steps_cast_le
        (lowerDeg := lowerDeg) (i := crit - 1) hpred_pos
        (by simpa [hpred_succ] using hcrit_lower_pos)
        (by simpa [hpred_succ] using hcrit_bound)
        (by simpa [hpred_two] using hfinal_bound)
        hprefix
    simpa [hpred_succ, hpred_two] using h

/-- Real-envelope form of `paperCRSection47_lower_product_le_initial_mul_tail`.

Once every noninitial lower-degree window has an exponential envelope, the
cumulative §4.7 lower product is bounded by the initial window times the
exponential of the sum of the tail exponents. -/
theorem paperCRSection47_lower_product_cast_le_initial_mul_exp_tail_sum
    {lowerDeg : ℕ → ℕ} {E : ℕ → ℝ} (i : ℕ)
    (htail :
      ∀ j ∈ (Finset.range (i + 2)).erase 0,
        (((lowerDeg j + 1 : ℕ) : ℝ)) ≤ Real.exp (E j)) :
    (((lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
      ((lowerDeg 0 + 1 : ℕ) : ℝ) *
        Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) := by
  have hfinite :=
    paperCRSection47_lower_product_le_initial_mul_tail lowerDeg i
  have hcast :
      (((lowerDeg (i + 1) *
            (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
        (((lowerDeg 0 + 1) *
            (∏ j ∈ (Finset.range (i + 2)).erase 0,
              (lowerDeg j + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hfinite
  have htailProd :
      (((∏ j ∈ (Finset.range (i + 2)).erase 0,
            (lowerDeg j + 1) : ℕ) : ℝ)) ≤
        Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) := by
    exact
      nat_prod_cast_le_exp_sum_of_bounds
        (s := (Finset.range (i + 2)).erase 0)
        (f := fun j => lowerDeg j + 1) (E := E) htail
  calc
    (((lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ))
        ≤
      (((lowerDeg 0 + 1) *
          (∏ j ∈ (Finset.range (i + 2)).erase 0,
            (lowerDeg j + 1)) : ℕ) : ℝ) := hcast
    _ =
      ((lowerDeg 0 + 1 : ℕ) : ℝ) *
        (((∏ j ∈ (Finset.range (i + 2)).erase 0,
          (lowerDeg j + 1) : ℕ) : ℝ)) := by
        norm_num [Nat.cast_mul]
    _ ≤
      ((lowerDeg 0 + 1 : ℕ) : ℝ) *
        Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) := by
        exact mul_le_mul_of_nonneg_left htailProd (by positivity)

/-- The previous tail-envelope bound with the initial window replaced by
`2 * initial`.

For the product-check initial lower degree, positivity gives
`s_0+1 ≤ 2s_0`; this is the finite form used before feeding the asymptotic
gap absorption theorem. -/
theorem paperCRSection47_lower_product_cast_le_two_initial_mul_exp_tail_sum
    {lowerDeg : ℕ → ℕ} {E : ℕ → ℝ} {initial : ℕ} (i : ℕ)
    (hzero : lowerDeg 0 = initial) (hinitial : 1 ≤ initial)
    (htail :
      ∀ j ∈ (Finset.range (i + 2)).erase 0,
        (((lowerDeg j + 1 : ℕ) : ℝ)) ≤ Real.exp (E j)) :
    (((lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
      2 * Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) *
        (initial : ℝ) := by
  have hbase :=
    paperCRSection47_lower_product_cast_le_initial_mul_exp_tail_sum
      (lowerDeg := lowerDeg) (E := E) i htail
  have hsucc_le : lowerDeg 0 + 1 ≤ 2 * initial := by
    rw [hzero]
    omega
  have hsucc_cast :
      ((lowerDeg 0 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * (initial : ℝ) := by
    exact_mod_cast hsucc_le
  have hexp_nonneg :
      0 ≤ Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) :=
    (Real.exp_pos _).le
  calc
    (((lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ))
        ≤ ((lowerDeg 0 + 1 : ℕ) : ℝ) *
          Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) := hbase
    _ ≤ ((2 : ℝ) * (initial : ℝ)) *
          Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) := by
        exact mul_le_mul_of_nonneg_right hsucc_cast hexp_nonneg
    _ =
      2 * Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) *
        (initial : ℝ) := by
        ring

/-- A finite sum whose terms are uniformly bounded is bounded by cardinality
times that uniform bound. -/
theorem finset_sum_le_card_mul_of_forall_le
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {E : ι → ℝ} {B : ℝ}
    (hE : ∀ i ∈ s, E i ≤ B) :
    ∑ i ∈ s, E i ≤ (s.card : ℝ) * B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      have htail : ∑ i ∈ s, E i ≤ (s.card : ℝ) * B := by
        exact ih (fun i hi => hE i (Finset.mem_insert_of_mem hi))
      have hhead : E a ≤ B := hE a (Finset.mem_insert_self a s)
      calc
        ∑ i ∈ insert a s, E i = E a + ∑ i ∈ s, E i := by
          rw [Finset.sum_insert ha]
        _ ≤ B + (s.card : ℝ) * B := add_le_add hhead htail
        _ = ((insert a s).card : ℝ) * B := by
          rw [Finset.card_insert_of_notMem ha]
          norm_num
          ring

/-- Uniform-tail form of the §4.7 lower-product envelope.

If every noninitial lower-degree factor in the cumulative product is bounded
by `exp B`, then the whole product is bounded by `exp(card * B)`, with the
initial lower-degree window charged only once. -/
theorem paperCRSection47_lower_product_cast_le_two_initial_mul_exp_uniform_tail
    {lowerDeg : ℕ → ℕ} {E : ℕ → ℝ} {initial : ℕ} {B : ℝ} (i : ℕ)
    (hzero : lowerDeg 0 = initial) (hinitial : 1 ≤ initial)
    (htail :
      ∀ j ∈ (Finset.range (i + 2)).erase 0,
        (((lowerDeg j + 1 : ℕ) : ℝ)) ≤ Real.exp (E j))
    (hE : ∀ j ∈ (Finset.range (i + 2)).erase 0, E j ≤ B) :
    (((lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
      2 * Real.exp ((((Finset.range (i + 2)).erase 0).card : ℝ) * B) *
        (initial : ℝ) := by
  have hsum :
      ∑ j ∈ (Finset.range (i + 2)).erase 0, E j ≤
        (((Finset.range (i + 2)).erase 0).card : ℝ) * B :=
    finset_sum_le_card_mul_of_forall_le hE
  have hbase :=
    paperCRSection47_lower_product_cast_le_two_initial_mul_exp_tail_sum
      (lowerDeg := lowerDeg) (E := E) (initial := initial) i
      hzero hinitial htail
  have hexp :
      Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) ≤
        Real.exp ((((Finset.range (i + 2)).erase 0).card : ℝ) * B) :=
    Real.exp_le_exp.mpr hsum
  calc
    (((lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ))
        ≤
      2 * Real.exp (∑ j ∈ (Finset.range (i + 2)).erase 0, E j) *
        (initial : ℝ) := hbase
    _ ≤
      2 * Real.exp ((((Finset.range (i + 2)).erase 0).card : ℝ) * B) *
        (initial : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2))
          (by positivity)

/-- Round-count form of the uniform-tail lower-product envelope.

For a stored prefix of length `N`, the noninitial tail in any round
`i < N` has at most `N+1` factors.  This is the finite cardinality
bookkeeping behind §4.7's constant-number-of-rounds product estimate. -/
theorem paperCRSection47_lower_product_cast_le_two_initial_mul_exp_uniform_tail_upto
    {lowerDeg : ℕ → ℕ} {E : ℕ → ℝ} {initial : ℕ} {B : ℝ} {N i : ℕ}
    (hi : i < N) (hB : 0 ≤ B)
    (hzero : lowerDeg 0 = initial) (hinitial : 1 ≤ initial)
    (htail :
      ∀ j ∈ (Finset.range (i + 2)).erase 0,
        (((lowerDeg j + 1 : ℕ) : ℝ)) ≤ Real.exp (E j))
    (hE : ∀ j ∈ (Finset.range (i + 2)).erase 0, E j ≤ B) :
    (((lowerDeg (i + 1) *
          (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
      2 * Real.exp ((N + 1 : ℝ) * B) * (initial : ℝ) := by
  have hbase :=
    paperCRSection47_lower_product_cast_le_two_initial_mul_exp_uniform_tail
      (lowerDeg := lowerDeg) (E := E) (initial := initial) (B := B) i
      hzero hinitial htail hE
  have hcard_nat : ((Finset.range (i + 2)).erase 0).card ≤ N + 1 := by
    have hsub :
        (Finset.range (i + 2)).erase 0 ⊆ Finset.range (i + 2) :=
      Finset.erase_subset 0 (Finset.range (i + 2))
    have hcard_le :
        ((Finset.range (i + 2)).erase 0).card ≤ (Finset.range (i + 2)).card :=
      Finset.card_le_card hsub
    have hrange_card : (Finset.range (i + 2)).card = i + 2 := by
      simp
    have hrange_le : (Finset.range (i + 2)).card ≤ N + 1 := by
      rw [hrange_card]
      omega
    exact hcard_le.trans hrange_le
  have hcard_real :
      (((Finset.range (i + 2)).erase 0).card : ℝ) * B ≤
        (N + 1 : ℝ) * B := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nat) hB
  have hexp :
      Real.exp ((((Finset.range (i + 2)).erase 0).card : ℝ) * B) ≤
        Real.exp ((N + 1 : ℝ) * B) :=
    Real.exp_le_exp.mpr hcard_real
  exact hbase.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity))

/-- Every formal power-round index is at most the critical index `i₀` once
the rounded §4.7 count `i₀ + 1` has been chosen. -/
theorem paperCRSection47PowerRoundIndex_le_critical_of_count_eq
    {β : ℝ} {powerRoundCount : ℕ}
    (hcount : powerRoundCount = paperCRSection47PowerRoundCount β)
    (i : Fin powerRoundCount) :
    i.1 ≤ paperCRSection47CriticalIndex β := by
  subst powerRoundCount
  have hi : i.1 < paperCRSection47PowerRoundCount β := i.2
  dsimp [paperCRSection47PowerRoundCount] at hi
  omega

/-- The last stored power-substitution transition is the critical-index
round `i₀`.  The schedule records `i₀ + 1` power rounds, indexed
`0, ..., i₀`; this is the natural-number form used before a concrete
`Fin powerRoundCount` value has been introduced. -/
theorem paperCRSection47PowerRoundCount_pred_eq_critical_of_count_eq
    {β : ℝ} {powerRoundCount : ℕ}
    (hcount : powerRoundCount = paperCRSection47PowerRoundCount β) :
    powerRoundCount - 1 = paperCRSection47CriticalIndex β := by
  subst powerRoundCount
  simp [paperCRSection47PowerRoundCount]

/-- The paper's restricted-reader index count `K = i₀ + 2`. -/
def paperCRSection47RestrictedRoundCount (β : ℝ) : ℕ :=
  paperCRSection47CriticalIndex β + 2

/-- At the critical index, the §4.7 exponent has reached zero:
`β - i₀(1-β) ≤ 0`. -/
theorem paperCRSection47CriticalIndex_exponent_nonpos
    {β : ℝ} (hβ_lt_one : β < 1) :
    β - (paperCRSection47CriticalIndex β : ℝ) * (1 - β) ≤ 0 := by
  have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hceil :
      β / (1 - β) ≤ (paperCRSection47CriticalIndex β : ℝ) := by
    simp [paperCRSection47CriticalIndex, Nat.le_ceil]
  have hmul := mul_le_mul_of_nonneg_right hceil hden_pos.le
  have hcancel : β / (1 - β) * (1 - β) = β := by
    field_simp [hden_pos.ne']
  linarith

/-- One step before the critical index, the §4.7 exponent is still positive:
`β - (i₀-1)(1-β) > 0`. -/
theorem paperCRSection47CriticalIndex_pred_exponent_pos
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt_one : β < 1) :
    0 <
      β - ((paperCRSection47CriticalIndex β - 1 : ℕ) : ℝ) * (1 - β) := by
  have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hratio_pos : 0 < β / (1 - β) := div_pos hβ_pos hden_pos
  have hcrit_pos : 0 < paperCRSection47CriticalIndex β := by
    simpa [paperCRSection47CriticalIndex] using
      (Nat.ceil_pos.mpr hratio_pos)
  have hpred_lt :
      ((paperCRSection47CriticalIndex β - 1 : ℕ) : ℝ) <
        β / (1 - β) := by
    have hnat :
        paperCRSection47CriticalIndex β - 1 <
          paperCRSection47CriticalIndex β :=
      Nat.sub_one_lt (Nat.ne_of_gt hcrit_pos)
    simpa [paperCRSection47CriticalIndex] using
      (Nat.lt_ceil.mp hnat)
  have hmul := mul_lt_mul_of_pos_right hpred_lt hden_pos
  have hcancel : β / (1 - β) * (1 - β) = β := by
    field_simp [hden_pos.ne']
  linarith

/-- One step before the critical index, the remaining exponent is at most the
target `1-β` exponent used for the final polylogarithmic stopping round. -/
theorem paperCRSection47CriticalIndex_pred_exponent_le_one_sub
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt_one : β < 1) :
    β - ((paperCRSection47CriticalIndex β - 1 : ℕ) : ℝ) * (1 - β) ≤
      1 - β := by
  have hcrit_ge :
      β ≤ (paperCRSection47CriticalIndex β : ℝ) * (1 - β) := by
    have h := paperCRSection47CriticalIndex_exponent_nonpos
      (β := β) hβ_lt_one
    linarith
  have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hratio_pos : 0 < β / (1 - β) := div_pos hβ_pos hden_pos
  have hcrit_pos : 0 < paperCRSection47CriticalIndex β := by
    simpa [paperCRSection47CriticalIndex] using
      (Nat.ceil_pos.mpr hratio_pos)
  have hcrit_cast :
      (paperCRSection47CriticalIndex β : ℝ) =
        ((paperCRSection47CriticalIndex β - 1 : ℕ) : ℝ) + 1 := by
    have hnat :
        paperCRSection47CriticalIndex β - 1 + 1 =
          paperCRSection47CriticalIndex β :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt hcrit_pos)
    exact_mod_cast hnat.symm
  nlinarith

/-- The rounded §4.7 restricted-reader count is still `O(1/(1-β))`; the
explicit finite bound below is enough for all later constant-round accounting. -/
theorem paperCRSection47RestrictedRoundCount_lt_three_div_one_sub
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt_one : β < 1) :
    (paperCRSection47RestrictedRoundCount β : ℝ) < 3 / (1 - β) := by
  have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hratio_nonneg : 0 ≤ β / (1 - β) :=
    (div_pos hβ_pos hden_pos).le
  have hceil_lt :
      (paperCRSection47CriticalIndex β : ℝ) <
        β / (1 - β) + 1 := by
    simpa [paperCRSection47CriticalIndex] using
      (Nat.ceil_lt_add_one hratio_nonneg)
  have hround_lt :
      (paperCRSection47RestrictedRoundCount β : ℝ) <
        β / (1 - β) + 3 := by
    dsimp [paperCRSection47RestrictedRoundCount]
    norm_num
    linarith
  have hratio_bound : β / (1 - β) + 3 ≤ 3 / (1 - β) := by
    have hnum : β + 3 * (1 - β) ≤ 3 := by
      nlinarith [hβ_pos]
    calc
      β / (1 - β) + 3 = (β + 3 * (1 - β)) / (1 - β) := by
        field_simp [hden_pos.ne']
      _ ≤ 3 / (1 - β) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
  exact hround_lt.trans_le hratio_bound

/-- Finite rounded height parameter for the §4.7 power-substitution rounds.

The paper writes `t = log^{1-β} n` and suppresses floors and ceilings.  The
formal constructor receives the rounded natural parameter, with this helper
ensuring that the extension procedure always sees a positive height. -/
def paperCRSection47PowerHeight (L : ℕ) : ℕ :=
  max 1 L

/-- The paper's rounded base choice
`b = max { (s+1)^(1/t), 2 }` for a power-substitution round.

The `Nat.ceil` makes this the smallest natural base, up to the paper's
mandatory lower bound `b ≥ 2`, that can encode all exponents `0,...,s` in
`t` base-`b` digits. -/
noncomputable def paperCRSection47PowerBase (s t : ℕ) : ℕ :=
  max 2 (Nat.ceil (((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)))

theorem paperCRSection47PowerHeight_pos (L : ℕ) :
    0 < paperCRSection47PowerHeight L := by
  simp [paperCRSection47PowerHeight]

theorem paperCRSection47PowerHeight_ge_one (L : ℕ) :
    1 ≤ paperCRSection47PowerHeight L :=
  paperCRSection47PowerHeight_pos L

theorem paperCRSection47PowerHeight_ge_self (L : ℕ) :
    L ≤ paperCRSection47PowerHeight L := by
  simp [paperCRSection47PowerHeight]

theorem paperCRSection47PowerHeight_eq_of_pos {L : ℕ} (hL : 0 < L) :
    paperCRSection47PowerHeight L = L := by
  simp [paperCRSection47PowerHeight, Nat.succ_le_iff.mpr hL]

/-- In the product-check regime used by the CR constructor, the rounded
height `max 1 D.dim` is the product-check dimension itself. -/
theorem paperCRSection47PowerHeight_prodCheckDomain_eq
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hregime : baseline.paperCRThresholdRegime hcard) :
    paperCRSection47PowerHeight
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim =
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  apply paperCRSection47PowerHeight_eq_of_pos
  have hdim := hregime.spBaseDim
  omega

theorem paperCRSection47PowerBase_ge_two (s t : ℕ) :
    2 ≤ paperCRSection47PowerBase s t := by
  simp [paperCRSection47PowerBase]

theorem paperCRSection47PowerBase_pos (s t : ℕ) :
    0 < paperCRSection47PowerBase s t := by
  exact lt_of_lt_of_le (by norm_num) (paperCRSection47PowerBase_ge_two s t)

/-- The rounded §4.7 base dominates the real root used in the paper. -/
theorem paperCRSection47Root_le_powerBase (s t : ℕ) :
    ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹) ≤
      (paperCRSection47PowerBase s t : ℝ) := by
  have hceil :
      ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹) ≤
        (Nat.ceil (((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)) : ℝ) :=
    Nat.le_ceil _
  have hceil_le :
      (Nat.ceil (((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)) : ℝ) ≤
        (paperCRSection47PowerBase s t : ℝ) := by
    exact_mod_cast Nat.le_max_right 2
      (Nat.ceil (((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)))
  exact hceil.trans hceil_le

/-- The rounded §4.7 base loses only a fixed additive constant relative to the
paper's real root `(s+1)^(1/t)`.

This is the finite ceiling estimate needed for the ratio-consumption paragraph:
the formal `b_i = max {ceil((s_i+1)^(1/t_i)), 2}` is still controlled by the
paper's real-root parameter up to an additive `2`. -/
theorem paperCRSection47PowerBase_cast_le_two_add_root (s t : ℕ) :
    (paperCRSection47PowerBase s t : ℝ) ≤
      2 + ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹) := by
  let root : ℝ := ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)
  have hroot_nonneg : 0 ≤ root := by
    dsimp [root]
    exact Real.rpow_nonneg (by positivity) _
  have hceil_le : (Nat.ceil root : ℝ) ≤ root + 1 :=
    (Nat.ceil_lt_add_one hroot_nonneg).le
  rw [paperCRSection47PowerBase]
  change ((max 2 (Nat.ceil root) : ℕ) : ℝ) ≤ 2 + root
  rw [Nat.cast_max]
  exact max_le
    (by
      norm_num
      exact hroot_nonneg)
    (by linarith)

/-- The rounded §4.7 base is at most a fixed multiple of the paper's real
root `(s+1)^(1/t)`.

This is the first exact ceiling/max-loss estimate needed for the §4.7
ratio calculation: since `(s+1)^(1/t) ≥ 1`, the additive loss in
`max 2 ceil((s+1)^(1/t))` is absorbed by a factor `3`. -/
theorem paperCRSection47PowerBase_cast_le_three_mul_root (s t : ℕ) :
    (paperCRSection47PowerBase s t : ℝ) ≤
      3 * ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹) := by
  let root : ℝ := ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)
  have hs_ge_one : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
  have hroot_ge_one : (1 : ℝ) ≤ root := by
    dsimp [root]
    exact Real.one_le_rpow hs_ge_one (by positivity)
  calc
    (paperCRSection47PowerBase s t : ℝ) ≤ 2 + root := by
      simpa [root] using paperCRSection47PowerBase_cast_le_two_add_root s t
    _ ≤ 3 * root := by nlinarith

/-- Power form of the rounded-base ceiling estimate.

For positive digit height, the formal natural base satisfies
`b^t ≤ 3^t (s+1)`.  This is the finite replacement for the paper's informal
identification of `b^t` with `s+1` in the §4.7 lower/upper gap analysis. -/
theorem paperCRSection47PowerBase_pow_cast_le_three_pow_mul_succ
    {s t : ℕ} (ht : 0 < t) :
    (((paperCRSection47PowerBase s t) ^ t : ℕ) : ℝ) ≤
      (3 : ℝ) ^ t * ((s + 1 : ℕ) : ℝ) := by
  let root : ℝ := ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)
  have hbase :
      (paperCRSection47PowerBase s t : ℝ) ≤ 3 * root := by
    simpa [root] using paperCRSection47PowerBase_cast_le_three_mul_root s t
  have hbase_nonneg : 0 ≤ (paperCRSection47PowerBase s t : ℝ) := by
    positivity
  have hpow :
      (paperCRSection47PowerBase s t : ℝ) ^ t ≤ (3 * root) ^ t :=
    pow_le_pow_left₀ hbase_nonneg hbase t
  have hroot_pow : root ^ t = ((s + 1 : ℕ) : ℝ) := by
    dsimp [root]
    simpa [Real.rpow_natCast] using
      (Real.rpow_inv_natCast_pow
        (x := ((s + 1 : ℕ) : ℝ)) (n := t) (by positivity)
        (Nat.ne_of_gt ht))
  calc
    (((paperCRSection47PowerBase s t) ^ t : ℕ) : ℝ)
        = (paperCRSection47PowerBase s t : ℝ) ^ t := by
          norm_num [Nat.cast_pow]
    _ ≤ (3 * root) ^ t := hpow
    _ = (3 : ℝ) ^ t * root ^ t := by rw [mul_pow]
    _ = (3 : ℝ) ^ t * ((s + 1 : ℕ) : ℝ) := by rw [hroot_pow]

/-- Natural-number form of
`paperCRSection47PowerBase_pow_cast_le_three_pow_mul_succ`. -/
theorem paperCRSection47PowerBase_pow_le_three_pow_mul_succ
    {s t : ℕ} (ht : 0 < t) :
    paperCRSection47PowerBase s t ^ t ≤ 3 ^ t * (s + 1) := by
  have hreal :=
    paperCRSection47PowerBase_pow_cast_le_three_pow_mul_succ
      (s := s) (t := t) ht
  exact_mod_cast hreal

/-- If the current lower degree has an exponential envelope, then the rounded
§4.7 base is controlled by the corresponding root of that envelope, up to the
fixed ceiling loss.

This is the reusable formal step behind the paper's computation
`b_i = (2^{O(log^η n)})^{1/t_i}`. -/
theorem paperCRSection47PowerBase_cast_le_two_add_exp_root_bound
    {s t : ℕ} {E : ℝ}
    (hs : ((s + 1 : ℕ) : ℝ) ≤ Real.exp E) :
    (paperCRSection47PowerBase s t : ℝ) ≤
      2 + Real.exp (E * ((t : ℝ)⁻¹)) := by
  have hroot_le :
      ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹) ≤
        (Real.exp E) ^ ((t : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hs (by positivity)
  have hexp_root :
      (Real.exp E) ^ ((t : ℝ)⁻¹) =
        Real.exp (E * ((t : ℝ)⁻¹)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos E)]
    simp
  calc
    (paperCRSection47PowerBase s t : ℝ)
        ≤ 2 + ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹) :=
          paperCRSection47PowerBase_cast_le_two_add_root s t
    _ ≤ 2 + Real.exp (E * ((t : ℝ)⁻¹)) := by
      linarith [hroot_le.trans_eq hexp_root]

/-- A fixed additive constant in front of an exponential can be absorbed into
the exponent.  This is the scalar estimate used to keep the formal ceiling loss
inside the paper's `2^{O(...)}` envelope. -/
theorem two_add_exp_le_exp_add_log_three {y : ℝ} (hy : 0 ≤ y) :
    2 + Real.exp y ≤ Real.exp (y + Real.log 3) := by
  have hexp_ge_one : 1 ≤ Real.exp y := by
    simpa using Real.exp_le_exp.mpr hy
  calc
    2 + Real.exp y ≤ 3 * Real.exp y := by
      nlinarith [hexp_ge_one]
    _ = Real.exp (y + Real.log 3) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      ring

/-- Exponential-envelope form of the rounded base estimate, with the fixed
`max`/`ceil` loss already absorbed into the exponent. -/
theorem paperCRSection47PowerBase_cast_le_exp_root_bound
    {s t : ℕ} {E : ℝ}
    (hs : ((s + 1 : ℕ) : ℝ) ≤ Real.exp E)
    (hroot_nonneg : 0 ≤ E * ((t : ℝ)⁻¹)) :
    (paperCRSection47PowerBase s t : ℝ) ≤
      Real.exp (E * ((t : ℝ)⁻¹) + Real.log 3) := by
  exact
    (paperCRSection47PowerBase_cast_le_two_add_exp_root_bound hs).trans
      (two_add_exp_le_exp_add_log_three hroot_nonneg)

/-- One-step lower-degree envelope for the §4.7 recurrence.

Equation (4.23) says that a power-substitution round replaces the active
lower degree by `d * t * (b - 1)`, where
`b = max {ceil((s+1)^(1/t)), 2}`.  This lemma is the finite rounded version of
that computation: an exponential envelope for `s+1` gives an exponential-root
envelope for the successor lower degree, with the ceiling/max loss absorbed
into the fixed `log 3` term. -/
theorem paperCRSection47_successorLowerDeg_cast_le_exp_envelope
    {s d t : ℕ} {E B : ℝ}
    (hB : 0 ≤ B) (hd : (d : ℝ) ≤ B)
    (hs : ((s + 1 : ℕ) : ℝ) ≤ Real.exp E)
    (hroot_nonneg : 0 ≤ E * ((t : ℝ)⁻¹)) :
    ((d * t * (paperCRSection47PowerBase s t - 1) : ℕ) : ℝ) ≤
      B * (t : ℝ) * Real.exp (E * ((t : ℝ)⁻¹) + Real.log 3) := by
  let b : ℕ := paperCRSection47PowerBase s t
  let Y : ℝ := E * ((t : ℝ)⁻¹) + Real.log 3
  have hbase : (b : ℝ) ≤ Real.exp Y := by
    simpa [b, Y] using
      paperCRSection47PowerBase_cast_le_exp_root_bound
        (s := s) (t := t) hs hroot_nonneg
  have hbaseMinus : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast Nat.sub_le b 1
  have hbaseMinusExp : ((b - 1 : ℕ) : ℝ) ≤ Real.exp Y :=
    hbaseMinus.trans hbase
  have ht_nonneg : 0 ≤ (t : ℝ) := by
    positivity
  have hbminus_nonneg : 0 ≤ ((b - 1 : ℕ) : ℝ) := by
    positivity
  have hdt : (d : ℝ) * (t : ℝ) ≤ B * (t : ℝ) :=
    mul_le_mul_of_nonneg_right hd ht_nonneg
  have hBt_nonneg : 0 ≤ B * (t : ℝ) :=
    mul_nonneg hB ht_nonneg
  calc
    ((d * t * (paperCRSection47PowerBase s t - 1) : ℕ) : ℝ)
        = (d : ℝ) * (t : ℝ) * ((b - 1 : ℕ) : ℝ) := by
          simp [b, Nat.cast_mul, mul_assoc]
    _ ≤ B * (t : ℝ) * Real.exp Y :=
      mul_le_mul hdt hbaseMinusExp hbminus_nonneg hBt_nonneg

/-- Successor-envelope form with the `+1` needed for the next §4.7
base-choice step.

This is the inductive version of
`paperCRSection47_successorLowerDeg_cast_le_exp_envelope`: the next round
controls `(s_*(R_{i+1}) + 1)`, so the additive `1` is absorbed using
`exp(E/t + log 3) ≥ 1`. -/
theorem paperCRSection47_successorLowerDeg_succ_cast_le_exp_envelope
    {s d t : ℕ} {E B : ℝ}
    (hB : 0 ≤ B) (hd : (d : ℝ) ≤ B)
    (hs : ((s + 1 : ℕ) : ℝ) ≤ Real.exp E)
    (hroot_nonneg : 0 ≤ E * ((t : ℝ)⁻¹)) :
    (((d * t * (paperCRSection47PowerBase s t - 1) + 1 : ℕ) : ℝ)) ≤
      (B * (t : ℝ) + 1) *
        Real.exp (E * ((t : ℝ)⁻¹) + Real.log 3) := by
  let Y : ℝ := E * ((t : ℝ)⁻¹) + Real.log 3
  have hsucc :
      ((d * t * (paperCRSection47PowerBase s t - 1) : ℕ) : ℝ) ≤
        B * (t : ℝ) * Real.exp Y := by
    simpa [Y] using
      paperCRSection47_successorLowerDeg_cast_le_exp_envelope
        (s := s) (d := d) (t := t) (E := E) (B := B)
        hB hd hs hroot_nonneg
  have hY_nonneg : 0 ≤ Y := by
    have hlog3_nonneg : 0 ≤ Real.log 3 :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
    dsimp [Y]
    linarith
  have hexp_ge_one : 1 ≤ Real.exp Y := by
    simpa using Real.exp_le_exp.mpr hY_nonneg
  calc
    (((d * t * (paperCRSection47PowerBase s t - 1) + 1 : ℕ) : ℝ))
        = ((d * t * (paperCRSection47PowerBase s t - 1) : ℕ) : ℝ) + 1 := by
          norm_num [Nat.cast_add]
    _ ≤ B * (t : ℝ) * Real.exp Y + 1 := by
      exact add_le_add hsucc le_rfl
    _ ≤ B * (t : ℝ) * Real.exp Y + Real.exp Y := by
      linarith
    _ = (B * (t : ℝ) + 1) * Real.exp Y := by
      ring

/-- Scalar exponent-drop estimate for the §4.7 recurrence.

This is the analytic move behind (4.24): if the power-substitution digit
height satisfies `t ≥ τ * x^(1-β)`, then taking the `t`-th root of an
`exp(A*x^η)` envelope lowers the exponent from `η` to
`η - (1-β)`, up to the fixed constant `A/τ`. -/
theorem paperCRSection47_expEnvelope_div_height_le_exponent_drop
    {A τ η β x : ℝ} {t : ℕ}
    (hA : 0 ≤ A) (hτ : 0 < τ) (hx : 0 < x)
    (ht : τ * x ^ (1 - β) ≤ (t : ℝ)) :
    A * x ^ η * ((t : ℝ)⁻¹) ≤
      (A / τ) * x ^ (η - (1 - β)) := by
  have hxden_pos : 0 < x ^ (1 - β) :=
    Real.rpow_pos_of_pos hx _
  have hden_pos : 0 < τ * x ^ (1 - β) :=
    mul_pos hτ hxden_pos
  have hinv :
      ((t : ℝ)⁻¹) ≤ (τ * x ^ (1 - β))⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le hden_pos ht
  have hfactor_nonneg : 0 ≤ A * x ^ η :=
    mul_nonneg hA (Real.rpow_nonneg hx.le _)
  have hmul :
      A * x ^ η * ((t : ℝ)⁻¹) ≤
        A * x ^ η * (τ * x ^ (1 - β))⁻¹ :=
    mul_le_mul_of_nonneg_left hinv hfactor_nonneg
  calc
    A * x ^ η * ((t : ℝ)⁻¹)
        ≤ A * x ^ η * (τ * x ^ (1 - β))⁻¹ := hmul
    _ = A * x ^ η / (τ * x ^ (1 - β)) := by
      rw [div_eq_mul_inv]
    _ = (A / τ) * (x ^ η / x ^ (1 - β)) := by
      field_simp [hτ.ne', hxden_pos.ne']
    _ = (A / τ) * x ^ (η - (1 - β)) := by
      rw [← Real.rpow_sub hx η (1 - β)]

/-- Product-check-dimension specialization of the §4.7 exponent-drop step.

During the large-degree phase the formal schedule uses the product-check
dimension as the power-substitution digit height.  The lower side of the
paper's `D = Θ(log^{1-β} n)` hypothesis therefore turns the scalar
`E/t` estimate into the concrete exponent drop used in (4.24). -/
theorem PaperCRLemma33AsymptoticRegime.expEnvelope_div_prodCheckDim_le_exponent_drop
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A η : ℝ} (hA : 0 ≤ A) :
    A * (Real.log (baseline.inputSize : ℝ)) ^ η *
        (((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ)⁻¹) ≤
      (A / hasymp.dimLowerConst) *
        (Real.log (baseline.inputSize : ℝ)) ^
          (η - (1 - hasymp.beta)) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  exact
    (paperCRSection47_expEnvelope_div_height_le_exponent_drop
      (A := A) (τ := hasymp.dimLowerConst) (η := η)
      (β := hasymp.beta) (x := x) (t := D.dim)
      hA hasymp.dimLowerConst_pos hasymp.log_inputSize_pos
      (by simpa [D, x] using hasymp.dim_lower))

/-- One large-degree §4.7 recurrence step using the product-check
dimension as the digit height.

This combines the rounded-base successor estimate with the product-check
dimension lower bound.  It is the finite, directly reusable version of the
paper's transition
`s_*(R_{i+1}) = polylog(n) * s_*(R_i)^{1/log^{1-β} n}` in the phase where
the schedule takes `t_i = D`. -/
theorem PaperCRLemma33AsymptoticRegime.successorLowerDeg_succ_le_exp_prodCheckDim_drop
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {s d : ℕ} {A B η : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : (d : ℝ) ≤ B)
    (hs :
      ((s + 1 : ℕ) : ℝ) ≤
        Real.exp (A * (Real.log (baseline.inputSize : ℝ)) ^ η)) :
    (((d *
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
        (paperCRSection47PowerBase s
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) +
        1 : ℕ) : ℝ)) ≤
      (B *
          ((prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) +
          1) *
        Real.exp
          ((A / hasymp.dimLowerConst) *
              (Real.log (baseline.inputSize : ℝ)) ^
                (η - (1 - hasymp.beta)) +
            Real.log 3) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let E : ℝ := A * x ^ η
  let dropped : ℝ := (A / hasymp.dimLowerConst) * x ^ (η - (1 - hasymp.beta))
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg hA (Real.rpow_nonneg hasymp.log_inputSize_pos.le _)
  have hroot_nonneg : 0 ≤ E * ((D.dim : ℝ)⁻¹) := by
    exact mul_nonneg hE_nonneg (inv_nonneg.mpr (by positivity))
  have hsucc :
      (((d * D.dim * (paperCRSection47PowerBase s D.dim - 1) + 1 : ℕ) : ℝ)) ≤
        (B * (D.dim : ℝ) + 1) *
          Real.exp (E * ((D.dim : ℝ)⁻¹) + Real.log 3) := by
    simpa [D, x, E] using
      paperCRSection47_successorLowerDeg_succ_cast_le_exp_envelope
        (s := s) (d := d) (t := D.dim) (E := E) (B := B)
        hB hd (by simpa [E, x] using hs) hroot_nonneg
  have hdrop : E * ((D.dim : ℝ)⁻¹) ≤ dropped := by
    simpa [D, x, E, dropped] using
      hasymp.expEnvelope_div_prodCheckDim_le_exponent_drop
        (A := A) (η := η) hA
  have hexp :
      Real.exp (E * ((D.dim : ℝ)⁻¹) + Real.log 3) ≤
        Real.exp (dropped + Real.log 3) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfactor_nonneg : 0 ≤ B * (D.dim : ℝ) + 1 := by
    positivity
  exact hsucc.trans (mul_le_mul_of_nonneg_left hexp hfactor_nonneg)

/-- Uniform absorption threshold for one §4.7 recurrence step.

The threshold in the "polylogarithmic factor is absorbed in the exponent"
part of (4.24) depends only on the scalar envelope constants, not on the
particular current lower degree.  This is the form needed for the finite
reader schedule: choose the field-size threshold once for round `i`, then apply
it to the concrete reader produced by the previous transitions. -/
theorem PaperCRLemma33AsymptoticRegime.exists_successorLowerDeg_absorption_threshold
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A B η : ℝ}
    (hB : 0 ≤ B)
    (hdrop_pos : 0 < η - (1 - hasymp.beta)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      let D :=
        prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
      let x : ℝ := Real.log (baseline.inputSize : ℝ)
      let γ : ℝ := η - (1 - hasymp.beta)
      (B * (D.dim : ℝ) + 1) *
          Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) ≤
        Real.exp ((A / hasymp.dimLowerConst + 3) * x ^ γ) := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let γ : ℝ := η - (1 - hasymp.beta)
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let Cfac : ℝ := max (B * hasymp.dimUpperConst + 1) 1
  have hden_pos : 0 < 1 - hasymp.beta := sub_pos.mpr hasymp.beta_lt_one
  have hCfac_ge_one : 1 ≤ Cfac := by
    dsimp [Cfac]
    exact le_max_right _ _
  have hCfac_pos : 0 < Cfac := lt_of_lt_of_le zero_lt_one hCfac_ge_one
  rcases exists_const_mul_rpow_le_const_mul_rpow_threshold
      (A := Real.log Cfac) (E := 1) (η := 0) (β := γ)
      (by norm_num : (0 : ℝ) < 1) (by simpa [γ] using hdrop_pos) with
    ⟨xConst, hxConst⟩
  rcases exists_const_mul_log_le_const_mul_rpow_threshold
      (A := 1 - hasymp.beta) (E := 1) (β := γ)
      (by norm_num : (0 : ℝ) < 1) (by simpa [γ] using hdrop_pos) with
    ⟨xLog, hxLog⟩
  rcases exists_const_mul_rpow_le_const_mul_rpow_threshold
      (A := Real.log 3) (E := 1) (η := 0) (β := γ)
      (by norm_num : (0 : ℝ) < 1) (by simpa [γ] using hdrop_pos) with
    ⟨xThree, hxThree⟩
  let X : ℝ := max 1 (max xConst (max xLog xThree))
  let q₀ : ℝ := Real.exp (hasymp.fieldLogUpperConst * X ^ hasymp.beta)
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hX_ge_one : 1 ≤ X := by
    dsimp [X]
    exact le_max_left 1 (max xConst (max xLog xThree))
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge_one
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog := Real.log_le_log hq₀_pos hlarge
    simpa [q₀] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hXpow_le_xpow : X ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hX_le_x : X ≤ x := by
    exact
      (Real.rpow_le_rpow_iff hX_pos.le hasymp.log_inputSize_pos.le
        hasymp.beta_pos).mp hXpow_le_xpow
  have hx_ge_one : 1 ≤ x := hX_ge_one.trans hX_le_x
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hx_nonneg : 0 ≤ x := hx_pos.le
  have hxConst_le : xConst ≤ x := by
    exact (le_max_left xConst (max xLog xThree)).trans
      ((le_max_right 1 (max xConst (max xLog xThree))).trans hX_le_x)
  have hxLog_le : xLog ≤ x := by
    exact ((le_max_left xLog xThree).trans
      (le_max_right xConst (max xLog xThree))).trans
      ((le_max_right 1 (max xConst (max xLog xThree))).trans hX_le_x)
  have hxThree_le : xThree ≤ x := by
    exact ((le_max_right xLog xThree).trans
      (le_max_right xConst (max xLog xThree))).trans
      ((le_max_right 1 (max xConst (max xLog xThree))).trans hX_le_x)
  have hlogCfac_le :
      Real.log Cfac ≤ x ^ γ := by
    have h := hxConst x hxConst_le hx_ge_one
    simpa [Real.rpow_zero, γ] using h
  have hlogFactor_le :
      (1 - hasymp.beta) * Real.log x ≤ x ^ γ := by
    have h := hxLog x hxLog_le hx_ge_one
    simpa [γ] using h
  have hlog3_le :
      Real.log 3 ≤ x ^ γ := by
    have h := hxThree x hxThree_le hx_ge_one
    simpa [Real.rpow_zero, γ] using h
  have hxpowD_ge_one : 1 ≤ x ^ (1 - hasymp.beta) :=
    Real.one_le_rpow hx_ge_one hden_pos.le
  have hdim_bound : (D.dim : ℝ) ≤ hasymp.dimUpperConst * x ^ (1 - hasymp.beta) := by
    simpa [D, x] using hasymp.dim_upper
  have hfactor_poly :
      B * (D.dim : ℝ) + 1 ≤ Cfac * x ^ (1 - hasymp.beta) := by
    have hBD :
        B * (D.dim : ℝ) ≤
          B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) :=
      mul_le_mul_of_nonneg_left hdim_bound hB
    have hstep :
        B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1 ≤
          (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := by
      calc
        B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1
            ≤ B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) +
                x ^ (1 - hasymp.beta) := by
              exact add_le_add_right hxpowD_ge_one _
        _ = (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := by
          ring
    have hCfac_coeff :
        B * hasymp.dimUpperConst + 1 ≤ Cfac := by
      dsimp [Cfac]
      exact le_max_left _ _
    have hxpowD_nonneg : 0 ≤ x ^ (1 - hasymp.beta) :=
      Real.rpow_nonneg hx_nonneg _
    calc
      B * (D.dim : ℝ) + 1
          ≤ B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1 := by
            exact add_le_add hBD le_rfl
      _ ≤ (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := hstep
      _ ≤ Cfac * x ^ (1 - hasymp.beta) := by
        exact mul_le_mul_of_nonneg_right hCfac_coeff hxpowD_nonneg
  have hpoly_pos : 0 < Cfac * x ^ (1 - hasymp.beta) :=
    mul_pos hCfac_pos (Real.rpow_pos_of_pos hx_pos _)
  have hlog_poly :
      Real.log (Cfac * x ^ (1 - hasymp.beta)) ≤ 2 * x ^ γ := by
    have hlog_eq :
        Real.log (Cfac * x ^ (1 - hasymp.beta)) =
          Real.log Cfac + (1 - hasymp.beta) * Real.log x := by
      rw [Real.log_mul hCfac_pos.ne'
        (Real.rpow_pos_of_pos hx_pos _).ne']
      rw [Real.log_rpow hx_pos]
    rw [hlog_eq]
    linarith
  have hpoly_exp :
      Cfac * x ^ (1 - hasymp.beta) ≤ Real.exp (2 * x ^ γ) :=
    (Real.log_le_iff_le_exp hpoly_pos).mp hlog_poly
  have hfactor_exp :
      B * (D.dim : ℝ) + 1 ≤ Real.exp (2 * x ^ γ) :=
    hfactor_poly.trans hpoly_exp
  have hcombine :
      (B * (D.dim : ℝ) + 1) *
          Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) ≤
        Real.exp
          ((A / hasymp.dimLowerConst + 3) * x ^ γ) := by
    have hmul :
        (B * (D.dim : ℝ) + 1) *
            Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) ≤
          Real.exp (2 * x ^ γ) *
            Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) :=
      mul_le_mul_of_nonneg_right hfactor_exp (Real.exp_pos _).le
    have hprod_eq :
        Real.exp (2 * x ^ γ) *
            Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) =
          Real.exp
            (2 * x ^ γ + ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3)) := by
      rw [← Real.exp_add]
    have hexp_le :
        Real.exp
            (2 * x ^ γ + ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3)) ≤
          Real.exp
            ((A / hasymp.dimLowerConst + 3) * x ^ γ) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hlog3_le]
    exact hmul.trans (hprod_eq.le.trans hexp_le)
  simpa [D, x, γ] using hcombine

/-- Uniform absorbed one-step form of the §4.7 recurrence.

Compared with `successorLowerDeg_succ_le_exp_absorbed_drop`, this chooses the
large-field threshold before the current concrete round `s,d` is known.  That
is the shape the paper uses to build the finite sequence
`R₀,R₁,...` by induction. -/
theorem PaperCRLemma33AsymptoticRegime.exists_successorLowerDeg_succ_le_exp_absorbed_drop_uniform
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A B η : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdrop_pos : 0 < η - (1 - hasymp.beta)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {s d : ℕ},
        (d : ℝ) ≤ B →
        ((s + 1 : ℕ) : ℝ) ≤
          Real.exp (A * (Real.log (baseline.inputSize : ℝ)) ^ η) →
        (((d *
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
            (paperCRSection47PowerBase s
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) +
            1 : ℕ) : ℝ)) ≤
          Real.exp
            ((A / hasymp.dimLowerConst + 3) *
              (Real.log (baseline.inputSize : ℝ)) ^
                (η - (1 - hasymp.beta))) := by
  rcases hasymp.exists_successorLowerDeg_absorption_threshold
      (A := A) (B := B) (η := η) hB hdrop_pos with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge s d hd hs
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let γ : ℝ := η - (1 - hasymp.beta)
  have hsucc :
      (((d * D.dim * (paperCRSection47PowerBase s D.dim - 1) + 1 : ℕ) : ℝ)) ≤
        (B * (D.dim : ℝ) + 1) *
          Real.exp
            ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) := by
    simpa [D, x, γ] using
      hasymp.successorLowerDeg_succ_le_exp_prodCheckDim_drop
        (s := s) (d := d) (A := A) (B := B) (η := η)
        hA hB hd hs
  exact hsucc.trans (by simpa [D, x, γ] using hq₀ hlarge)

/-- Uniform critical-index successor bound for §4.7.

At the first index where the next envelope exponent is no longer positive,
the paper stops using (4.24) and observes that the rounded base is `O(1)`.
This theorem is the finite version of that observation: if the current lower
degree has envelope exponent `η ≤ 1-β`, then one product-check-height
power-substitution step produces a lower degree bounded by a fixed constant
times `log(n)^(1-β)`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_successorLowerDeg_succ_le_polylog_one_sub
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A B η : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη_le : η ≤ 1 - hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {s d : ℕ},
        (d : ℝ) ≤ B →
        ((s + 1 : ℕ) : ℝ) ≤
          Real.exp (A * (Real.log (baseline.inputSize : ℝ)) ^ η) →
        (((d *
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
            (paperCRSection47PowerBase s
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) +
            1 : ℕ) : ℝ)) ≤
          (max (B * hasymp.dimUpperConst + 1) 1 *
              Real.exp (A / hasymp.dimLowerConst + Real.log 3)) *
            (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
  rcases hasymp.exists_exp_one_le_log_inputSize_threshold with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge s d hd hs
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let Cfac : ℝ := max (B * hasymp.dimUpperConst + 1) 1
  let γ : ℝ := η - (1 - hasymp.beta)
  have hden_pos : 0 < 1 - hasymp.beta := sub_pos.mpr hasymp.beta_lt_one
  have hx_ge_exp : Real.exp 1 ≤ x := by
    simpa [x] using hq₀ hlarge
  have hx_ge_one : 1 ≤ x := by
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 := by
      exact
        (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1)).mp
          (by norm_num)
    exact hexp_one.trans hx_ge_exp
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hx_nonneg : 0 ≤ x := hx_pos.le
  have hγ_nonpos : γ ≤ 0 := by
    dsimp [γ]
    linarith
  have hxγ_le_one : x ^ γ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx_ge_one hγ_nonpos
  have hAdiv_nonneg : 0 ≤ A / hasymp.dimLowerConst :=
    div_nonneg hA hasymp.dimLowerConst_pos.le
  have hexp_le :
      Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) ≤
        Real.exp (A / hasymp.dimLowerConst + Real.log 3) := by
    apply Real.exp_le_exp.mpr
    have hmul :
        (A / hasymp.dimLowerConst) * x ^ γ ≤
          A / hasymp.dimLowerConst :=
      mul_le_of_le_one_right hAdiv_nonneg hxγ_le_one
    linarith
  have hxpowD_ge_one : 1 ≤ x ^ (1 - hasymp.beta) :=
    Real.one_le_rpow hx_ge_one hden_pos.le
  have hdim_bound : (D.dim : ℝ) ≤ hasymp.dimUpperConst * x ^ (1 - hasymp.beta) := by
    simpa [D, x] using hasymp.dim_upper
  have hCfac_ge :
      B * hasymp.dimUpperConst + 1 ≤ Cfac := by
    dsimp [Cfac]
    exact le_max_left _ _
  have hfactor_poly :
      B * (D.dim : ℝ) + 1 ≤ Cfac * x ^ (1 - hasymp.beta) := by
    have hBD :
        B * (D.dim : ℝ) ≤
          B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) :=
      mul_le_mul_of_nonneg_left hdim_bound hB
    have hstep :
        B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1 ≤
          (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := by
      calc
        B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1
            ≤ B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) +
                x ^ (1 - hasymp.beta) := by
              exact add_le_add_right hxpowD_ge_one _
        _ = (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := by
          ring
    have hxpowD_nonneg : 0 ≤ x ^ (1 - hasymp.beta) :=
      Real.rpow_nonneg hx_nonneg _
    calc
      B * (D.dim : ℝ) + 1
          ≤ B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1 := by
            exact add_le_add hBD le_rfl
      _ ≤ (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := hstep
      _ ≤ Cfac * x ^ (1 - hasymp.beta) := by
        exact mul_le_mul_of_nonneg_right hCfac_ge hxpowD_nonneg
  have hsucc :
      (((d * D.dim * (paperCRSection47PowerBase s D.dim - 1) + 1 : ℕ) : ℝ)) ≤
        (B * (D.dim : ℝ) + 1) *
          Real.exp
            ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) := by
    simpa [D, x, γ] using
      hasymp.successorLowerDeg_succ_le_exp_prodCheckDim_drop
        (s := s) (d := d) (A := A) (B := B) (η := η)
        hA hB hd hs
  calc
    (((d * D.dim * (paperCRSection47PowerBase s D.dim - 1) + 1 : ℕ) : ℝ))
        ≤ (B * (D.dim : ℝ) + 1) *
            Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) := hsucc
    _ ≤ (B * (D.dim : ℝ) + 1) *
          Real.exp (A / hasymp.dimLowerConst + Real.log 3) := by
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ (Cfac * x ^ (1 - hasymp.beta)) *
          Real.exp (A / hasymp.dimLowerConst + Real.log 3) := by
        exact mul_le_mul_of_nonneg_right hfactor_poly (Real.exp_pos _).le
    _ =
        (Cfac * Real.exp (A / hasymp.dimLowerConst + Real.log 3)) *
          x ^ (1 - hasymp.beta) := by
        ring
    _ =
        (max (B * hasymp.dimUpperConst + 1) 1 *
              Real.exp (A / hasymp.dimLowerConst + Real.log 3)) *
            (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
        simp [Cfac, x]

/-- Absorbed one-step form of the §4.7 recurrence.

This is the finite version of the sentence after Equation (4.23): while the
dropped exponent `η - (1-β)` is still positive, the explicit polylogarithmic
dimension factor and the rounding/ceiling loss are absorbed into the next
exponential envelope.  Thus a bound
`s_i + 1 ≤ exp(A * log(n)^η)` gives a bound
`s_{i+1}+1 ≤ exp((A/D_lower + 3) * log(n)^(η-(1-β)))` above a finite
field-size threshold. -/
theorem PaperCRLemma33AsymptoticRegime.successorLowerDeg_succ_le_exp_absorbed_drop
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {s d : ℕ} {A B η : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : (d : ℝ) ≤ B)
    (hdrop_pos : 0 < η - (1 - hasymp.beta))
    (hs :
      ((s + 1 : ℕ) : ℝ) ≤
        Real.exp (A * (Real.log (baseline.inputSize : ℝ)) ^ η)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      (((d *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase s
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) +
          1 : ℕ) : ℝ)) ≤
        Real.exp
          ((A / hasymp.dimLowerConst + 3) *
            (Real.log (baseline.inputSize : ℝ)) ^
              (η - (1 - hasymp.beta))) := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let γ : ℝ := η - (1 - hasymp.beta)
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let Cfac : ℝ := max (B * hasymp.dimUpperConst + 1) 1
  have hden_pos : 0 < 1 - hasymp.beta := sub_pos.mpr hasymp.beta_lt_one
  have hCfac_ge_one : 1 ≤ Cfac := by
    dsimp [Cfac]
    exact le_max_right _ _
  have hCfac_pos : 0 < Cfac := lt_of_lt_of_le zero_lt_one hCfac_ge_one
  rcases exists_const_mul_rpow_le_const_mul_rpow_threshold
      (A := Real.log Cfac) (E := 1) (η := 0) (β := γ)
      (by norm_num : (0 : ℝ) < 1) (by simpa [γ] using hdrop_pos) with
    ⟨xConst, hxConst⟩
  rcases exists_const_mul_log_le_const_mul_rpow_threshold
      (A := 1 - hasymp.beta) (E := 1) (β := γ)
      (by norm_num : (0 : ℝ) < 1) (by simpa [γ] using hdrop_pos) with
    ⟨xLog, hxLog⟩
  rcases exists_const_mul_rpow_le_const_mul_rpow_threshold
      (A := Real.log 3) (E := 1) (η := 0) (β := γ)
      (by norm_num : (0 : ℝ) < 1) (by simpa [γ] using hdrop_pos) with
    ⟨xThree, hxThree⟩
  let X : ℝ := max 1 (max xConst (max xLog xThree))
  let q₀ : ℝ := Real.exp (hasymp.fieldLogUpperConst * X ^ hasymp.beta)
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hX_ge_one : 1 ≤ X := by
    dsimp [X]
    exact le_max_left 1 (max xConst (max xLog xThree))
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge_one
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog := Real.log_le_log hq₀_pos hlarge
    simpa [q₀] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * X ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hXpow_le_xpow : X ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hX_le_x : X ≤ x := by
    exact
      (Real.rpow_le_rpow_iff hX_pos.le hasymp.log_inputSize_pos.le
        hasymp.beta_pos).mp hXpow_le_xpow
  have hx_ge_one : 1 ≤ x := hX_ge_one.trans hX_le_x
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hx_nonneg : 0 ≤ x := hx_pos.le
  have hxConst_le : xConst ≤ x := by
    exact (le_max_left xConst (max xLog xThree)).trans
      ((le_max_right 1 (max xConst (max xLog xThree))).trans hX_le_x)
  have hxLog_le : xLog ≤ x := by
    exact ((le_max_left xLog xThree).trans
      (le_max_right xConst (max xLog xThree))).trans
      ((le_max_right 1 (max xConst (max xLog xThree))).trans hX_le_x)
  have hxThree_le : xThree ≤ x := by
    exact ((le_max_right xLog xThree).trans
      (le_max_right xConst (max xLog xThree))).trans
      ((le_max_right 1 (max xConst (max xLog xThree))).trans hX_le_x)
  have hxγ_nonneg : 0 ≤ x ^ γ :=
    Real.rpow_nonneg hx_nonneg _
  have hlogCfac_le :
      Real.log Cfac ≤ x ^ γ := by
    have h := hxConst x hxConst_le hx_ge_one
    simpa [Real.rpow_zero, γ] using h
  have hlogFactor_le :
      (1 - hasymp.beta) * Real.log x ≤ x ^ γ := by
    have h := hxLog x hxLog_le hx_ge_one
    simpa [γ] using h
  have hlog3_le :
      Real.log 3 ≤ x ^ γ := by
    have h := hxThree x hxThree_le hx_ge_one
    simpa [Real.rpow_zero, γ] using h
  have hxpowD_ge_one : 1 ≤ x ^ (1 - hasymp.beta) :=
    Real.one_le_rpow hx_ge_one hden_pos.le
  have hdim_bound : (D.dim : ℝ) ≤ hasymp.dimUpperConst * x ^ (1 - hasymp.beta) := by
    simpa [D, x] using hasymp.dim_upper
  have hfactor_poly :
      B * (D.dim : ℝ) + 1 ≤ Cfac * x ^ (1 - hasymp.beta) := by
    have hBD :
        B * (D.dim : ℝ) ≤
          B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) :=
      mul_le_mul_of_nonneg_left hdim_bound hB
    have hstep :
        B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1 ≤
          (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := by
      calc
        B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1
            ≤ B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) +
                x ^ (1 - hasymp.beta) := by
              exact add_le_add_right hxpowD_ge_one _
        _ = (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := by
          ring
    have hCfac_coeff :
        B * hasymp.dimUpperConst + 1 ≤ Cfac := by
      dsimp [Cfac]
      exact le_max_left _ _
    have hxpowD_nonneg : 0 ≤ x ^ (1 - hasymp.beta) :=
      Real.rpow_nonneg hx_nonneg _
    calc
      B * (D.dim : ℝ) + 1
          ≤ B * (hasymp.dimUpperConst * x ^ (1 - hasymp.beta)) + 1 := by
            exact add_le_add hBD le_rfl
      _ ≤ (B * hasymp.dimUpperConst + 1) * x ^ (1 - hasymp.beta) := hstep
      _ ≤ Cfac * x ^ (1 - hasymp.beta) := by
        exact mul_le_mul_of_nonneg_right hCfac_coeff hxpowD_nonneg
  have hpoly_pos : 0 < Cfac * x ^ (1 - hasymp.beta) :=
    mul_pos hCfac_pos (Real.rpow_pos_of_pos hx_pos _)
  have hlog_poly :
      Real.log (Cfac * x ^ (1 - hasymp.beta)) ≤ 2 * x ^ γ := by
    have hlog_eq :
        Real.log (Cfac * x ^ (1 - hasymp.beta)) =
          Real.log Cfac + (1 - hasymp.beta) * Real.log x := by
      rw [Real.log_mul hCfac_pos.ne'
        (Real.rpow_pos_of_pos hx_pos _).ne']
      rw [Real.log_rpow hx_pos]
    rw [hlog_eq]
    linarith
  have hpoly_exp :
      Cfac * x ^ (1 - hasymp.beta) ≤ Real.exp (2 * x ^ γ) :=
    (Real.log_le_iff_le_exp hpoly_pos).mp hlog_poly
  have hfactor_exp :
      B * (D.dim : ℝ) + 1 ≤ Real.exp (2 * x ^ γ) :=
    hfactor_poly.trans hpoly_exp
  have hsucc :
      (((d * D.dim * (paperCRSection47PowerBase s D.dim - 1) + 1 : ℕ) : ℝ)) ≤
        (B * (D.dim : ℝ) + 1) *
          Real.exp
            ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) := by
    simpa [D, x, γ] using
      hasymp.successorLowerDeg_succ_le_exp_prodCheckDim_drop
        (s := s) (d := d) (A := A) (B := B) (η := η)
        hA hB hd hs
  have hfactor_nonneg : 0 ≤ B * (D.dim : ℝ) + 1 := by
    positivity
  have hcombine :
      (B * (D.dim : ℝ) + 1) *
          Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) ≤
        Real.exp
          ((A / hasymp.dimLowerConst + 3) * x ^ γ) := by
    have hmul :
        (B * (D.dim : ℝ) + 1) *
            Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) ≤
          Real.exp (2 * x ^ γ) *
            Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) :=
      mul_le_mul_of_nonneg_right hfactor_exp (Real.exp_pos _).le
    have hprod_eq :
        Real.exp (2 * x ^ γ) *
            Real.exp ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3) =
          Real.exp
            (2 * x ^ γ + ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3)) := by
      rw [← Real.exp_add]
    have hexp_le :
        Real.exp
            (2 * x ^ γ + ((A / hasymp.dimLowerConst) * x ^ γ + Real.log 3)) ≤
          Real.exp
            ((A / hasymp.dimLowerConst + 3) * x ^ γ) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hlog3_le]
    exact hmul.trans (hprod_eq.le.trans hexp_le)
  exact hsucc.trans hcombine

/-- The exponent appearing in the §4.7 induction (4.24):
`β - i(1-β)`. -/
def paperCRSection47EnvelopeExponent (β : ℝ) (i : ℕ) : ℝ :=
  β - (i : ℝ) * (1 - β)

/-- The explicit constant recurrence for the §4.7 exponential envelopes.

The absorbed one-step recurrence maps
`A_i * log(n)^(β-i(1-β))` to
`(A_i/D_lower + 3) * log(n)^(β-(i+1)(1-β))`; this definition records that
finite constant sequence. -/
noncomputable def paperCRSection47EnvelopeCoeff (τ A : ℝ) : ℕ → ℝ
  | 0 => A
  | i + 1 => paperCRSection47EnvelopeCoeff τ A i / τ + 3

@[simp] theorem paperCRSection47EnvelopeCoeff_zero (τ A : ℝ) :
    paperCRSection47EnvelopeCoeff τ A 0 = A := by
  rfl

@[simp] theorem paperCRSection47EnvelopeCoeff_succ (τ A : ℝ) (i : ℕ) :
    paperCRSection47EnvelopeCoeff τ A (i + 1) =
      paperCRSection47EnvelopeCoeff τ A i / τ + 3 := by
  rfl

theorem paperCRSection47EnvelopeCoeff_nonneg
    {τ A : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A) (i : ℕ) :
    0 ≤ paperCRSection47EnvelopeCoeff τ A i := by
  induction i with
  | zero =>
      simp [hA]
  | succ i ih =>
      have hdiv : 0 ≤ paperCRSection47EnvelopeCoeff τ A i / τ :=
        div_nonneg ih hτ.le
      simp [paperCRSection47EnvelopeCoeff]
      nlinarith

theorem paperCRSection47EnvelopeExponent_succ (β : ℝ) (i : ℕ) :
    paperCRSection47EnvelopeExponent β (i + 1) =
      paperCRSection47EnvelopeExponent β i - (1 - β) := by
  dsimp [paperCRSection47EnvelopeExponent]
  norm_num
  ring

theorem paperCRSection47EnvelopeExponent_pos_of_lt_critical
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt_one : β < 1) {i : ℕ}
    (hi : i < paperCRSection47CriticalIndex β) :
    0 < paperCRSection47EnvelopeExponent β i := by
  have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hi_ratio :
      (i : ℝ) < β / (1 - β) := by
    simpa [paperCRSection47CriticalIndex] using
      (Nat.lt_ceil.mp hi)
  have hmul := mul_lt_mul_of_pos_right hi_ratio hden_pos
  have hcancel : β / (1 - β) * (1 - β) = β := by
    field_simp [hden_pos.ne']
  dsimp [paperCRSection47EnvelopeExponent]
  linarith

/-- Common sub-`β` exponent for the noninitial positive-prefix lower-degree
factors in the §4.7 gap calculation.

The largest noninitial exponent in (4.24) is
`β - (1 - β)`.  This midpoint leaves a strict margin above that exponent and
below `β`, uniformly for every noninitial positive-prefix round. -/
def paperCRSection47TailEnvelopeExponent (β : ℝ) : ℝ :=
  β - (1 - β) / 2

/-- The common tail exponent is strictly below the original `β` exponent. -/
theorem paperCRSection47TailEnvelopeExponent_lt_beta
    {β : ℝ} (hβ_lt_one : β < 1) :
    paperCRSection47TailEnvelopeExponent β < β := by
  dsimp [paperCRSection47TailEnvelopeExponent]
  linarith

/-- Every noninitial §4.7 positive-prefix exponent is strictly below the
common tail exponent. -/
theorem paperCRSection47EnvelopeExponent_lt_tail_of_pos
    {β : ℝ} (hβ_lt_one : β < 1) {j : ℕ} (hj : 0 < j) :
    paperCRSection47EnvelopeExponent β j <
      paperCRSection47TailEnvelopeExponent β := by
  have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast hj
  dsimp [paperCRSection47EnvelopeExponent, paperCRSection47TailEnvelopeExponent]
  nlinarith

/-- Initial coefficient for the §4.7 envelope induction.

The base product-check lower-degree estimate gives
`s_*(R₀)+1 ≤ exp(log 2 + c₁ U log(n)^β)`.  Since `log(n)^β ≥ 1` eventually,
this is absorbed into the coefficient
`log 2 + c₁ U`. -/
def PaperCRLemma33AsymptoticRegime.initialEnvelopeCoeff
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard) : ℝ :=
  Real.log 2 + hasymp.c₁ * hasymp.fieldLogUpperConst

theorem PaperCRLemma33AsymptoticRegime.initialEnvelopeCoeff_pos
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard) :
    0 < hasymp.initialEnvelopeCoeff := by
  dsimp [PaperCRLemma33AsymptoticRegime.initialEnvelopeCoeff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hprod : 0 < hasymp.c₁ * hasymp.fieldLogUpperConst :=
    mul_pos hasymp.c₁_pos hasymp.fieldLogUpperConst_pos
  positivity

/-- Uniform finite absorption of all noninitial positive-prefix envelope terms
into the common sub-`β` tail exponent.

For every fixed prefix length `N`, the paper's large-field regime gives a
single threshold after which each term
`A_j log(n)^{β-j(1-β)}` with `0 < j ≤ N` is bounded by
`log(n)^{η_tail}`.  This is the finite version of the `O(·)` absorption used
in §4.7 after Equation (4.24). -/
theorem PaperCRLemma33AsymptoticRegime.exists_envelopeCoeff_rpow_le_tail_rpow_upto
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (N : ℕ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ j : ℕ, 0 < j → j ≤ N →
        paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
            hasymp.initialEnvelopeCoeff j *
          (Real.log (baseline.inputSize : ℝ)) ^
            paperCRSection47EnvelopeExponent hasymp.beta j ≤
        (Real.log (baseline.inputSize : ℝ)) ^
          paperCRSection47TailEnvelopeExponent hasymp.beta := by
  induction N with
  | zero =>
      refine ⟨0, ?_⟩
      intro _ j hjpos hjle
      omega
  | succ N ih =>
      rcases ih with ⟨qPrev, hqPrev⟩
      let coeff : ℝ :=
        paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
          hasymp.initialEnvelopeCoeff (N + 1)
      let sourceExp : ℝ :=
        paperCRSection47EnvelopeExponent hasymp.beta (N + 1)
      let targetExp : ℝ :=
        paperCRSection47TailEnvelopeExponent hasymp.beta
      have hsource_lt_target : sourceExp < targetExp := by
        simpa [sourceExp, targetExp] using
          paperCRSection47EnvelopeExponent_lt_tail_of_pos
            hasymp.beta_lt_one (Nat.succ_pos N)
      rcases exists_const_mul_rpow_le_const_mul_rpow_threshold
          (A := coeff) (E := 1) (η := sourceExp) (β := targetExp)
          (by norm_num : (0 : ℝ) < 1) hsource_lt_target with
        ⟨xStep, hxStep⟩
      rcases hasymp.exists_log_inputSize_ge_threshold xStep with
        ⟨qStep, hqStep⟩
      refine ⟨max qPrev qStep, ?_⟩
      intro hlarge j hjpos hjle
      by_cases hj_prev : j ≤ N
      · exact hqPrev ((le_max_left qPrev qStep).trans hlarge) j hjpos hj_prev
      · have hj_last : j = N + 1 := by omega
        subst j
        have hx := hqStep ((le_max_right qPrev qStep).trans hlarge)
        have hterm :=
          hxStep (Real.log (baseline.inputSize : ℝ)) hx.1 hx.2
        simpa [coeff, sourceExp, targetExp] using hterm

/-- Base case for the §4.7 exponential-envelope induction.

For sufficiently large field size, the initial product-check lower degree
satisfies the `i = 0` envelope used by (4.24). -/
theorem PaperCRLemma33AsymptoticRegime.exists_initialLowerDeg_succ_le_exp_envelope_zero
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      (((prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg + 1 : ℕ) : ℝ) ≤
        Real.exp
          (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
              hasymp.initialEnvelopeCoeff 0 *
            (Real.log (baseline.inputSize : ℝ)) ^
              paperCRSection47EnvelopeExponent hasymp.beta 0) := by
  rcases hasymp.exists_exp_one_le_log_inputSize_threshold with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let A : ℝ := hasymp.initialEnvelopeCoeff
  have hx_ge_exp : Real.exp 1 ≤ x := by
    simpa [x] using hq₀ hlarge
  have hx_ge_one : 1 ≤ x := by
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 := by
      exact
        (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1)).mp
          (by norm_num)
    exact hexp_one.trans hx_ge_exp
  have hxpow_ge_one : 1 ≤ x ^ hasymp.beta :=
    Real.one_le_rpow hx_ge_one hasymp.beta_pos.le
  have hlog2_nonneg : 0 ≤ Real.log 2 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hlog2_absorb :
      Real.log 2 ≤ Real.log 2 * x ^ hasymp.beta := by
    calc
      Real.log 2 = Real.log 2 * 1 := by ring
      _ ≤ Real.log 2 * x ^ hasymp.beta :=
        mul_le_mul_of_nonneg_left hxpow_ge_one hlog2_nonneg
  have harg :
      Real.log 2 +
          hasymp.c₁ * hasymp.fieldLogUpperConst * x ^ hasymp.beta ≤
        A * x ^ hasymp.beta := by
    dsimp [A, PaperCRLemma33AsymptoticRegime.initialEnvelopeCoeff]
    calc
      Real.log 2 +
          hasymp.c₁ * hasymp.fieldLogUpperConst * x ^ hasymp.beta
          ≤ Real.log 2 * x ^ hasymp.beta +
              hasymp.c₁ * hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
            exact add_le_add hlog2_absorb le_rfl
      _ = (Real.log 2 + hasymp.c₁ * hasymp.fieldLogUpperConst) *
            x ^ hasymp.beta := by
          ring
  have hbase := hasymp.initialLowerDeg_succ_le_exp_fieldUpper
  have hmono :
      Real.exp
        (Real.log 2 + hasymp.c₁ * hasymp.fieldLogUpperConst *
          (Real.log (baseline.inputSize : ℝ)) ^ hasymp.beta) ≤
      Real.exp
        (A * (Real.log (baseline.inputSize : ℝ)) ^ hasymp.beta) := by
    exact Real.exp_le_exp.mpr (by simpa [x, A] using harg)
  exact hbase.trans (by
    simpa [x, A, paperCRSection47EnvelopeExponent,
      PaperCRLemma33AsymptoticRegime.initialEnvelopeCoeff] using hmono)

/-- Inductive envelope step for Equation (4.24).

This theorem is the iteration-ready form of
`successorLowerDeg_succ_le_exp_absorbed_drop`: if round `i` satisfies the
envelope with coefficient `A_i` and exponent `β-i(1-β)`, and the next exponent
is still positive, then the formal rounded successor lower degree satisfies the
`i+1` envelope. -/
theorem PaperCRLemma33AsymptoticRegime.exists_successorLowerDeg_succ_le_exp_envelopeCoeff_succ
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {s d i : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : (d : ℝ) ≤ B)
    (hnext_exp_pos :
      0 < paperCRSection47EnvelopeExponent hasymp.beta (i + 1))
    (hs :
      ((s + 1 : ℕ) : ℝ) ≤
        Real.exp
          (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst A i *
            (Real.log (baseline.inputSize : ℝ)) ^
              paperCRSection47EnvelopeExponent hasymp.beta i)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      (((d *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase s
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) +
          1 : ℕ) : ℝ)) ≤
        Real.exp
          (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst A (i + 1) *
            (Real.log (baseline.inputSize : ℝ)) ^
              paperCRSection47EnvelopeExponent hasymp.beta (i + 1)) := by
  have hcoeff_nonneg :
      0 ≤ paperCRSection47EnvelopeCoeff hasymp.dimLowerConst A i :=
    paperCRSection47EnvelopeCoeff_nonneg hasymp.dimLowerConst_pos hA i
  have hdrop_pos :
      0 <
        paperCRSection47EnvelopeExponent hasymp.beta i -
          (1 - hasymp.beta) := by
    simpa [paperCRSection47EnvelopeExponent_succ] using hnext_exp_pos
  rcases
      hasymp.successorLowerDeg_succ_le_exp_absorbed_drop
        (s := s) (d := d)
        (A := paperCRSection47EnvelopeCoeff hasymp.dimLowerConst A i)
        (B := B)
        (η := paperCRSection47EnvelopeExponent hasymp.beta i)
        hcoeff_nonneg hB hd hdrop_pos hs with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge
  simpa [paperCRSection47EnvelopeCoeff_succ,
    paperCRSection47EnvelopeExponent_succ] using hq₀ hlarge

/-- Uniform, round-indexed form of the §4.7 envelope step.

This is the version used for the finite schedule induction: after choosing a
threshold depending only on the round index and constants, any concrete round
whose active dimension is bounded by `B` and whose lower degree satisfies the
`i`th envelope has its formal power-substitution successor bounded by the
`i+1` envelope. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_successorLowerDeg_succ_le_exp_envelopeCoeff_succ
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {i : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnext_exp_pos :
      0 < paperCRSection47EnvelopeExponent hasymp.beta (i + 1)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {s d : ℕ},
        (d : ℝ) ≤ B →
        ((s + 1 : ℕ) : ℝ) ≤
          Real.exp
            (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst A i *
              (Real.log (baseline.inputSize : ℝ)) ^
                paperCRSection47EnvelopeExponent hasymp.beta i) →
        (((d *
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
            (paperCRSection47PowerBase s
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) +
            1 : ℕ) : ℝ)) ≤
          Real.exp
            (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst A (i + 1) *
              (Real.log (baseline.inputSize : ℝ)) ^
                paperCRSection47EnvelopeExponent hasymp.beta (i + 1)) := by
  have hcoeff_nonneg :
      0 ≤ paperCRSection47EnvelopeCoeff hasymp.dimLowerConst A i :=
    paperCRSection47EnvelopeCoeff_nonneg hasymp.dimLowerConst_pos hA i
  have hdrop_pos :
      0 <
        paperCRSection47EnvelopeExponent hasymp.beta i -
          (1 - hasymp.beta) := by
    simpa [paperCRSection47EnvelopeExponent_succ] using hnext_exp_pos
  rcases
      hasymp.exists_successorLowerDeg_succ_le_exp_absorbed_drop_uniform
        (A := paperCRSection47EnvelopeCoeff hasymp.dimLowerConst A i)
        (B := B)
        (η := paperCRSection47EnvelopeExponent hasymp.beta i)
        hcoeff_nonneg hB hdrop_pos with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge s d hd hs
  simpa [paperCRSection47EnvelopeCoeff_succ,
    paperCRSection47EnvelopeExponent_succ] using hq₀ hlarge hd hs

/-- Finite positive-exponent prefix of the §4.7 envelope induction.

This is the formal version of Equation (4.24) for the large-degree phase.  It
applies to any concrete natural recurrence whose successor lower degree is
bounded by the Proposition 4.19 power-substitution formula using the
product-check digit height.  The theorem chooses one large-field threshold for
the whole finite prefix `0,...,N`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_powerLowerDeg_envelope_prefix
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (N : ℕ)
    (hN : N < paperCRSection47CriticalIndex hasymp.beta)
    {lowerDeg dim : ℕ → ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (hzero :
      lowerDeg 0 =
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hdim : ∀ i : ℕ, i < N → (dim i : ℝ) ≤ B)
    (hsucc : ∀ i : ℕ, i < N →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ i : ℕ, i ≤ N →
        ((lowerDeg i + 1 : ℕ) : ℝ) ≤
          Real.exp
            (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
                hasymp.initialEnvelopeCoeff i *
              (Real.log (baseline.inputSize : ℝ)) ^
                paperCRSection47EnvelopeExponent hasymp.beta i) := by
  induction N with
  | zero =>
      rcases hasymp.exists_initialLowerDeg_succ_le_exp_envelope_zero with
        ⟨q₀, hq₀⟩
      refine ⟨q₀, ?_⟩
      intro hlarge i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [hzero] using hq₀ hlarge
  | succ N ih =>
      have hNprev : N < paperCRSection47CriticalIndex hasymp.beta := by
        exact Nat.lt_trans (Nat.lt_succ_self N) hN
      rcases ih hNprev
          (fun i hi => hdim i (by omega))
          (fun i hi => hsucc i (by omega)) with
        ⟨qPrev, hqPrev⟩
      have hnext_exp_pos :
          0 < paperCRSection47EnvelopeExponent hasymp.beta (N + 1) :=
        paperCRSection47EnvelopeExponent_pos_of_lt_critical
          hasymp.beta_pos hasymp.beta_lt_one hN
      have hA_nonneg : 0 ≤ hasymp.initialEnvelopeCoeff :=
        hasymp.initialEnvelopeCoeff_pos.le
      rcases
          hasymp.exists_uniform_successorLowerDeg_succ_le_exp_envelopeCoeff_succ
            (i := N) (A := hasymp.initialEnvelopeCoeff) (B := B)
            hA_nonneg hB hnext_exp_pos with
        ⟨qStep, hqStep⟩
      let q₀ : ℝ := max qPrev qStep
      refine ⟨q₀, ?_⟩
      intro hlarge i hi
      by_cases hiPrev : i ≤ N
      · exact hqPrev ((le_max_left qPrev qStep).trans hlarge) i hiPrev
      · have hiLast : i = N + 1 := by omega
        subst i
        let D :=
          prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
        have hprev :
            ((lowerDeg N + 1 : ℕ) : ℝ) ≤
              Real.exp
                (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
                    hasymp.initialEnvelopeCoeff N *
                  (Real.log (baseline.inputSize : ℝ)) ^
                    paperCRSection47EnvelopeExponent hasymp.beta N) :=
          hqPrev ((le_max_left qPrev qStep).trans hlarge) N le_rfl
        have hstepEnvelope :
            (((dim N * D.dim *
                (paperCRSection47PowerBase (lowerDeg N) D.dim - 1) + 1 : ℕ) : ℝ)) ≤
              Real.exp
                (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
                    hasymp.initialEnvelopeCoeff (N + 1) *
                  (Real.log (baseline.inputSize : ℝ)) ^
                    paperCRSection47EnvelopeExponent hasymp.beta (N + 1)) := by
          simpa [D] using
            hqStep ((le_max_right qPrev qStep).trans hlarge)
              (s := lowerDeg N) (d := dim N) (hdim N (by omega)) hprev
        have hstepNat :
            lowerDeg (N + 1) ≤
              dim N * D.dim *
                (paperCRSection47PowerBase (lowerDeg N) D.dim - 1) := by
          simpa [D] using hsucc N (by omega)
        have hstepCast :
            ((lowerDeg (N + 1) + 1 : ℕ) : ℝ) ≤
              ((dim N * D.dim *
                  (paperCRSection47PowerBase (lowerDeg N) D.dim - 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ hstepNat
        exact hstepCast.trans hstepEnvelope

/-- Uniform finite positive-exponent prefix for the §4.7 envelope induction.

This is the same mathematical statement as
`exists_powerLowerDeg_envelope_prefix`, but with the concrete lower-degree
and active-dimension sequences quantified after the large-field threshold is
chosen.  This matches the paper's use in the CR constructor: choose a single
field-size cutoff from the asymptotic regime, then build the finite reader
sequence. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_powerLowerDeg_envelope_prefix
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (N : ℕ)
    (hN : N < paperCRSection47CriticalIndex hasymp.beta)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < N → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < N →
          lowerDeg (i + 1) ≤
            dim i *
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBase (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        ∀ i : ℕ, i ≤ N →
          ((lowerDeg i + 1 : ℕ) : ℝ) ≤
            Real.exp
              (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
                  hasymp.initialEnvelopeCoeff i *
                (Real.log (baseline.inputSize : ℝ)) ^
                  paperCRSection47EnvelopeExponent hasymp.beta i) := by
  induction N with
  | zero =>
      rcases hasymp.exists_initialLowerDeg_succ_le_exp_envelope_zero with
        ⟨q₀, hq₀⟩
      refine ⟨q₀, ?_⟩
      intro hlarge lowerDeg dim hzero hdim hsucc i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [hzero] using hq₀ hlarge
  | succ N ih =>
      have hNprev : N < paperCRSection47CriticalIndex hasymp.beta := by
        exact Nat.lt_trans (Nat.lt_succ_self N) hN
      rcases ih hNprev with ⟨qPrev, hqPrev⟩
      have hnext_exp_pos :
          0 < paperCRSection47EnvelopeExponent hasymp.beta (N + 1) :=
        paperCRSection47EnvelopeExponent_pos_of_lt_critical
          hasymp.beta_pos hasymp.beta_lt_one hN
      have hA_nonneg : 0 ≤ hasymp.initialEnvelopeCoeff :=
        hasymp.initialEnvelopeCoeff_pos.le
      rcases
          hasymp.exists_uniform_successorLowerDeg_succ_le_exp_envelopeCoeff_succ
            (i := N) (A := hasymp.initialEnvelopeCoeff) (B := B)
            hA_nonneg hB hnext_exp_pos with
        ⟨qStep, hqStep⟩
      let q₀ : ℝ := max qPrev qStep
      refine ⟨q₀, ?_⟩
      intro hlarge lowerDeg dim hzero hdim hsucc i hi
      by_cases hiPrev : i ≤ N
      · exact
          hqPrev ((le_max_left qPrev qStep).trans hlarge)
            hzero
            (fun j hj => hdim j (by omega))
            (fun j hj => hsucc j (by omega))
            i hiPrev
      · have hiLast : i = N + 1 := by omega
        subst i
        let D :=
          prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
        have hprev :
            ((lowerDeg N + 1 : ℕ) : ℝ) ≤
              Real.exp
                (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
                    hasymp.initialEnvelopeCoeff N *
                  (Real.log (baseline.inputSize : ℝ)) ^
                    paperCRSection47EnvelopeExponent hasymp.beta N) :=
          hqPrev ((le_max_left qPrev qStep).trans hlarge)
            hzero
            (fun j hj => hdim j (by omega))
            (fun j hj => hsucc j (by omega))
            N le_rfl
        have hstepEnvelope :
            (((dim N * D.dim *
                (paperCRSection47PowerBase (lowerDeg N) D.dim - 1) + 1 : ℕ) : ℝ)) ≤
              Real.exp
                (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
                    hasymp.initialEnvelopeCoeff (N + 1) *
                  (Real.log (baseline.inputSize : ℝ)) ^
                    paperCRSection47EnvelopeExponent hasymp.beta (N + 1)) := by
          simpa [D] using
            hqStep ((le_max_right qPrev qStep).trans hlarge)
              (s := lowerDeg N) (d := dim N) (hdim N (by omega)) hprev
        have hstepNat :
            lowerDeg (N + 1) ≤
              dim N * D.dim *
                (paperCRSection47PowerBase (lowerDeg N) D.dim - 1) := by
          simpa [D] using hsucc N (by omega)
        have hstepCast :
            ((lowerDeg (N + 1) + 1 : ℕ) : ℝ) ≤
              ((dim N * D.dim *
                  (paperCRSection47PowerBase (lowerDeg N) D.dim - 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ hstepNat
        exact hstepCast.trans hstepEnvelope

/-- The explicit constant in the §4.7 critical-index polylogarithmic
lower-degree bound.

After the positive-exponent prefix reaches `i₀-1`, the next
power-substitution round has constant base and leaves only a
`log(n)^(1-β)` factor. -/
noncomputable def PaperCRLemma33AsymptoticRegime.criticalPolylogCoeff
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (B : ℝ) : ℝ :=
  let i₀ := paperCRSection47CriticalIndex hasymp.beta
  let pred := i₀ - 1
  max (B * hasymp.dimUpperConst + 1) 1 *
    Real.exp
      (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
          hasymp.initialEnvelopeCoeff pred /
        hasymp.dimLowerConst +
        Real.log 3)

/-- The §4.7 critical-index polylogarithmic lower-degree bound.

This combines Equation (4.24) through `i₀-1` with the paper's next paragraph:
the `i₀`th power-substitution round has constant rounded base, so its
successor lower degree is `O(log(n)^(1-β))`.  The statement is still phrased
for the concrete natural recurrence that the reader schedule will later
produce. -/
theorem PaperCRLemma33AsymptoticRegime.exists_powerLowerDeg_critical_polylog_bound
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (hzero :
      lowerDeg 0 =
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hdim : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B)
    (hsucc : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ((lowerDeg (paperCRSection47CriticalIndex hasymp.beta) + 1 : ℕ) : ℝ) ≤
        hasymp.criticalPolylogCoeff B *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let pred : ℕ := crit - 1
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hden_pos : 0 < 1 - hasymp.beta := sub_pos.mpr hasymp.beta_lt_one
  have hratio_pos : 0 < hasymp.beta / (1 - hasymp.beta) :=
    div_pos hasymp.beta_pos hden_pos
  have hcrit_pos : 0 < crit := by
    simpa [crit, paperCRSection47CriticalIndex] using
      (Nat.ceil_pos.mpr hratio_pos)
  have hpred_lt : pred < crit := by
    exact Nat.sub_lt hcrit_pos (Nat.succ_pos 0)
  have hpred_succ : pred + 1 = crit := by
    dsimp [pred]
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt hcrit_pos)
  rcases
      hasymp.exists_powerLowerDeg_envelope_prefix pred hpred_lt
        (B := B) hB hzero
        (fun i hi => hdim i (hi.trans hpred_lt))
        (fun i hi => hsucc i (hi.trans hpred_lt)) with
    ⟨qPrefix, hqPrefix⟩
  have hη_le :
      paperCRSection47EnvelopeExponent hasymp.beta pred ≤ 1 - hasymp.beta := by
    simpa [paperCRSection47EnvelopeExponent, pred, crit] using
      paperCRSection47CriticalIndex_pred_exponent_le_one_sub
        hasymp.beta_pos hasymp.beta_lt_one
  have hA_nonneg :
      0 ≤ paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
        hasymp.initialEnvelopeCoeff pred :=
    paperCRSection47EnvelopeCoeff_nonneg hasymp.dimLowerConst_pos
      hasymp.initialEnvelopeCoeff_pos.le pred
  rcases
      hasymp.exists_successorLowerDeg_succ_le_polylog_one_sub
        (A := paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
          hasymp.initialEnvelopeCoeff pred)
        (B := B)
        (η := paperCRSection47EnvelopeExponent hasymp.beta pred)
        hA_nonneg hB hη_le with
    ⟨qStep, hqStep⟩
  let q₀ : ℝ := max qPrefix qStep
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hprev :
      ((lowerDeg pred + 1 : ℕ) : ℝ) ≤
        Real.exp
          (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
              hasymp.initialEnvelopeCoeff pred *
            (Real.log (baseline.inputSize : ℝ)) ^
              paperCRSection47EnvelopeExponent hasymp.beta pred) :=
    hqPrefix ((le_max_left qPrefix qStep).trans hlarge) pred le_rfl
  have hstepEnvelope :
      (((dim pred * D.dim *
          (paperCRSection47PowerBase (lowerDeg pred) D.dim - 1) + 1 : ℕ) : ℝ)) ≤
        hasymp.criticalPolylogCoeff B *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
    simpa [PaperCRLemma33AsymptoticRegime.criticalPolylogCoeff, D, pred, crit] using
      hqStep ((le_max_right qPrefix qStep).trans hlarge)
        (s := lowerDeg pred) (d := dim pred) (hdim pred hpred_lt) hprev
  have hstepNat :
      lowerDeg (pred + 1) ≤
        dim pred * D.dim *
          (paperCRSection47PowerBase (lowerDeg pred) D.dim - 1) := by
    simpa [D] using hsucc pred hpred_lt
  have hstepCast :
      ((lowerDeg crit + 1 : ℕ) : ℝ) ≤
        ((dim pred * D.dim *
            (paperCRSection47PowerBase (lowerDeg pred) D.dim - 1) + 1 : ℕ) : ℝ) := by
    rw [← hpred_succ]
    exact_mod_cast Nat.succ_le_succ hstepNat
  simpa [crit] using hstepCast.trans hstepEnvelope

/-- Uniform §4.7 critical-index lower-degree bound.

This is the uniform form of
`exists_powerLowerDeg_critical_polylog_bound` used by the constructor: the finite field-size
threshold is selected before the concrete CR reader sequence is available. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_powerLowerDeg_critical_polylog_bound
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBase (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        ((lowerDeg (paperCRSection47CriticalIndex hasymp.beta) + 1 : ℕ) : ℝ) ≤
          hasymp.criticalPolylogCoeff B *
            (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let pred : ℕ := crit - 1
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hden_pos : 0 < 1 - hasymp.beta := sub_pos.mpr hasymp.beta_lt_one
  have hratio_pos : 0 < hasymp.beta / (1 - hasymp.beta) :=
    div_pos hasymp.beta_pos hden_pos
  have hcrit_pos : 0 < crit := by
    simpa [crit, paperCRSection47CriticalIndex] using
      (Nat.ceil_pos.mpr hratio_pos)
  have hpred_lt : pred < crit := by
    exact Nat.sub_lt hcrit_pos (Nat.succ_pos 0)
  have hpred_succ : pred + 1 = crit := by
    dsimp [pred]
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt hcrit_pos)
  rcases
      hasymp.exists_uniform_powerLowerDeg_envelope_prefix pred hpred_lt
        (B := B) hB with
    ⟨qPrefix, hqPrefix⟩
  have hη_le :
      paperCRSection47EnvelopeExponent hasymp.beta pred ≤ 1 - hasymp.beta := by
    simpa [paperCRSection47EnvelopeExponent, pred, crit] using
      paperCRSection47CriticalIndex_pred_exponent_le_one_sub
        hasymp.beta_pos hasymp.beta_lt_one
  have hA_nonneg :
      0 ≤ paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
        hasymp.initialEnvelopeCoeff pred :=
    paperCRSection47EnvelopeCoeff_nonneg hasymp.dimLowerConst_pos
      hasymp.initialEnvelopeCoeff_pos.le pred
  rcases
      hasymp.exists_successorLowerDeg_succ_le_polylog_one_sub
        (A := paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
          hasymp.initialEnvelopeCoeff pred)
        (B := B)
        (η := paperCRSection47EnvelopeExponent hasymp.beta pred)
        hA_nonneg hB hη_le with
    ⟨qStep, hqStep⟩
  let q₀ : ℝ := max qPrefix qStep
  refine ⟨q₀, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsucc
  have hprev :
      ((lowerDeg pred + 1 : ℕ) : ℝ) ≤
        Real.exp
          (paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
              hasymp.initialEnvelopeCoeff pred *
            (Real.log (baseline.inputSize : ℝ)) ^
              paperCRSection47EnvelopeExponent hasymp.beta pred) :=
    hqPrefix ((le_max_left qPrefix qStep).trans hlarge)
      hzero
      (fun i hi => hdim i (hi.trans hpred_lt))
      (fun i hi => hsucc i (hi.trans hpred_lt))
      pred le_rfl
  have hstepEnvelope :
      (((dim pred * D.dim *
          (paperCRSection47PowerBase (lowerDeg pred) D.dim - 1) + 1 : ℕ) : ℝ)) ≤
        hasymp.criticalPolylogCoeff B *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
    simpa [PaperCRLemma33AsymptoticRegime.criticalPolylogCoeff, D, pred, crit] using
      hqStep ((le_max_right qPrefix qStep).trans hlarge)
        (s := lowerDeg pred) (d := dim pred) (hdim pred hpred_lt) hprev
  have hstepNat :
      lowerDeg (pred + 1) ≤
        dim pred * D.dim *
          (paperCRSection47PowerBase (lowerDeg pred) D.dim - 1) := by
    simpa [D] using hsucc pred hpred_lt
  have hstepCast :
      ((lowerDeg crit + 1 : ℕ) : ℝ) ≤
        ((dim pred * D.dim *
            (paperCRSection47PowerBase (lowerDeg pred) D.dim - 1) + 1 : ℕ) : ℝ) := by
    rw [← hpred_succ]
    exact_mod_cast Nat.succ_le_succ hstepNat
  simpa [crit] using hstepCast.trans hstepEnvelope

/-- With the paper's rounded base choice, all monomial exponents up to `s`
fit in `t` base-`b` digits: `s+1 ≤ b^t`.  This is the digit-expansion
obligation consumed by Proposition 4.19. -/
theorem paperCRSection47PowerBase_digits {s t : ℕ} (ht : 0 < t) :
    s + 1 ≤ paperCRSection47PowerBase s t ^ t := by
  let x : ℝ := ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    exact Real.rpow_nonneg (by positivity) _
  have hx_le :
      x ≤ (paperCRSection47PowerBase s t : ℝ) := by
    simpa [x] using paperCRSection47Root_le_powerBase s t
  have hpow_le :
      x ^ (t : ℝ) ≤ (paperCRSection47PowerBase s t : ℝ) ^ (t : ℝ) :=
    Real.rpow_le_rpow hx_nonneg hx_le (by positivity)
  have hleft :
      x ^ (t : ℝ) = ((s + 1 : ℕ) : ℝ) := by
    dsimp [x]
    simpa using
      (Real.rpow_inv_natCast_pow
        (x := ((s + 1 : ℕ) : ℝ)) (n := t) (by positivity)
        (Nat.ne_of_gt ht))
  have hcast :
      ((s + 1 : ℕ) : ℝ) ≤
        ((paperCRSection47PowerBase s t ^ t : ℕ) : ℝ) := by
    simpa [hleft, Real.rpow_natCast] using hpow_le
  exact_mod_cast hcast

/-- Minimality of the rounded §4.7 base from the real-root side. -/
theorem paperCRSection47PowerBase_le_of_root_le {s t B : ℕ}
    (hB : 2 ≤ B)
    (hroot :
      ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹) ≤ (B : ℝ)) :
    paperCRSection47PowerBase s t ≤ B := by
  have hceil :
      Nat.ceil (((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹)) ≤ B :=
    (Nat.ceil_le).2 hroot
  exact max_le hB hceil

/-- Minimality of the rounded §4.7 base in the exact natural-number digit
language: any base `B ≥ 2` with `s+1 ≤ B^t` bounds the constructor's base. -/
theorem paperCRSection47PowerBase_le_of_digits {s t B : ℕ}
    (ht : 0 < t) (hB : 2 ≤ B) (hdigits : s + 1 ≤ B ^ t) :
    paperCRSection47PowerBase s t ≤ B := by
  apply paperCRSection47PowerBase_le_of_root_le hB
  have hreal :
      ((s + 1 : ℕ) : ℝ) ≤ (B : ℝ) ^ t := by
    have hcast :
        ((s + 1 : ℕ) : ℝ) ≤ ((B ^ t : ℕ) : ℝ) := by
      exact_mod_cast hdigits
    simpa [Nat.cast_pow] using hcast
  have hroot_le :
      ((s + 1 : ℕ) : ℝ) ^ ((t : ℝ)⁻¹) ≤
        ((B : ℝ) ^ t) ^ ((t : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hreal (by positivity)
  have hright :
      ((B : ℝ) ^ t) ^ ((t : ℝ)⁻¹) = (B : ℝ) := by
    simpa using
      (Real.pow_rpow_inv_natCast
        (x := (B : ℝ)) (n := t) (by positivity) (Nat.ne_of_gt ht))
  simpa [hright] using hroot_le

/-- Once the active lower degree has reached `1`, the paper's rounded base
choice is exactly the minimum allowed base `2`. -/
theorem paperCRSection47PowerBase_one_eq_two {t : ℕ} (ht : 0 < t) :
    paperCRSection47PowerBase 1 t = 2 := by
  apply le_antisymm
  · apply paperCRSection47PowerBase_le_of_digits ht (by norm_num)
    simpa using (le_self_pow₀ (by norm_num : (1 : ℕ) ≤ 2) ht.ne')
  · exact paperCRSection47PowerBase_ge_two 1 t

/-- Once the chosen digit height already fits all active lower-degree
exponents in binary, the rounded §4.7 base has clipped to the paper's
minimum value `2`.  This is the formal late-phase version of the paper's
`b_i = 2` step. -/
theorem paperCRSection47PowerBase_eq_two_of_binary_digits {s t : ℕ}
    (ht : 0 < t) (hdigits : s + 1 ≤ 2 ^ t) :
    paperCRSection47PowerBase s t = 2 := by
  apply le_antisymm
  · exact paperCRSection47PowerBase_le_of_digits ht (by norm_num) hdigits
  · exact paperCRSection47PowerBase_ge_two s t

/-- The minimum positive width for base-`b` digits of exponents through `s`. -/
abbrev paperCRSection47DigitHeight (b s : ℕ) : ℕ :=
  Codes.Framing.positiveDigitHeight b s

theorem paperCRSection47DigitHeight_pos (b s : ℕ) :
    0 < paperCRSection47DigitHeight b s :=
  Codes.Framing.positiveDigitHeight_pos b s

theorem paperCRSection47DigitHeight_digits {b s : ℕ} (hb : 1 < b) :
    s + 1 ≤ b ^ paperCRSection47DigitHeight b s :=
  Codes.Framing.succ_le_pow_positiveDigitHeight hb

/-- The exact width charges at most one lower-degree window to the
upper-degree denominator of Proposition 4.19. -/
theorem paperCRSection47DigitHeight_pow_pred_le_succ {b s : ℕ} (hb : 1 < b) :
    b ^ (paperCRSection47DigitHeight b s - 1) ≤ s + 1 :=
  Codes.Framing.pow_pred_positiveDigitHeight_le_succ hb

theorem paperCRSection47DigitHeight_le_of_digits {b s D : ℕ}
    (hD : 1 ≤ D) (hdigits : s + 1 ≤ b ^ D) :
    paperCRSection47DigitHeight b s ≤ D :=
  Codes.Framing.positiveDigitHeight_le_of_digits hD hdigits

/-- The §4.6 paper base chosen from the product-check dimension budget.

The constructor first chooses the smallest base, up to the mandatory floor
`b ≥ 2`, whose `D`-digit expansion can encode the current lower degree.  The
exact Proposition 4.19 height is then computed from this base by
`paperCRSection47PowerDigitHeight`. -/
noncomputable def paperCRSection47PowerBaseForDim (s Ddim : ℕ) : ℕ :=
  paperCRSection47PowerBase s (paperCRSection47PowerHeight Ddim)

theorem paperCRSection47PowerBaseForDim_ge_two (s Ddim : ℕ) :
    2 ≤ paperCRSection47PowerBaseForDim s Ddim := by
  exact paperCRSection47PowerBase_ge_two s (paperCRSection47PowerHeight Ddim)

/-- If the dimension budget is positive, the §4.6 base chosen from that budget
is exactly the rounded-base expression with height `Ddim`. -/
theorem paperCRSection47PowerBaseForDim_eq_of_pos {s Ddim : ℕ}
    (hD : 0 < Ddim) :
    paperCRSection47PowerBaseForDim s Ddim =
      paperCRSection47PowerBase s Ddim := by
  simp [paperCRSection47PowerBaseForDim,
    paperCRSection47PowerHeight_eq_of_pos hD]

/-- The exact Proposition 4.19 height associated with the §4.6 base
choice. -/
noncomputable def paperCRSection47PowerDigitHeight (s Ddim : ℕ) : ℕ :=
  paperCRSection47DigitHeight (paperCRSection47PowerBaseForDim s Ddim) s

theorem paperCRSection47PowerDigitHeight_pos (s Ddim : ℕ) :
    0 < paperCRSection47PowerDigitHeight s Ddim := by
  exact paperCRSection47DigitHeight_pos _ _

/-- Exact §4.6 power-substitution successors have positive lower degree as
soon as the current active dimension is positive.

This supplies the positivity input used when extending the cumulative
lower-product through the two late §4.7 rounds. -/
theorem paperCRSection47_powerDigitSuccessor_pos
    {lowerDeg dim : ℕ → ℕ} {Ddim i : ℕ}
    (hdim : 0 < dim i)
    (hsucc :
      lowerDeg (i + 1) =
        dim i *
          paperCRSection47PowerDigitHeight (lowerDeg i) Ddim *
          (paperCRSection47PowerBaseForDim (lowerDeg i) Ddim - 1)) :
    1 ≤ lowerDeg (i + 1) := by
  have hheight : 0 < paperCRSection47PowerDigitHeight (lowerDeg i) Ddim :=
    paperCRSection47PowerDigitHeight_pos (lowerDeg i) Ddim
  have hbase : 0 < paperCRSection47PowerBaseForDim (lowerDeg i) Ddim - 1 := by
    have hb := paperCRSection47PowerBaseForDim_ge_two (lowerDeg i) Ddim
    omega
  rw [hsucc]
  exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hdim hheight) hbase)

/-- Positivity propagates along the exact §4.6 power-substitution recurrence.

This is the recurrence-level input needed for the two late §4.7
lower-product extensions: all active lower degrees already produced by the CR
schedule are positive, so replacing `(s_i+1)` by `2s_i` is legitimate. -/
theorem paperCRSection47_powerDigitLowerDeg_pos_of_recurrence
    {lowerDeg dim : ℕ → ℕ} {Ddim N : ℕ}
    (hzero : 1 ≤ lowerDeg 0)
    (hdim : ∀ i : ℕ, i < N → 0 < dim i)
    (hsucc :
      ∀ i : ℕ, i < N →
        lowerDeg (i + 1) =
          dim i *
            paperCRSection47PowerDigitHeight (lowerDeg i) Ddim *
            (paperCRSection47PowerBaseForDim (lowerDeg i) Ddim - 1)) :
    ∀ i : ℕ, i ≤ N → 1 ≤ lowerDeg i := by
  intro i hi
  induction i with
  | zero =>
      exact hzero
  | succ i ih =>
      have hiN : i < N := by omega
      exact
        paperCRSection47_powerDigitSuccessor_pos
          (lowerDeg := lowerDeg) (dim := dim) (Ddim := Ddim) (i := i)
          (hdim i hiN) (hsucc i hiN)

/-- The exact base/height pair satisfies Proposition 4.19's digit
obligation. -/
theorem paperCRSection47PowerDigitHeight_digits (s Ddim : ℕ) :
    s + 1 ≤
      paperCRSection47PowerBaseForDim s Ddim ^
        paperCRSection47PowerDigitHeight s Ddim := by
  exact paperCRSection47DigitHeight_digits
    (lt_of_lt_of_le (by norm_num : 1 < 2)
      (paperCRSection47PowerBaseForDim_ge_two s Ddim))

/-- The exact height never exceeds the product-check dimension budget
used to choose the base. -/
theorem paperCRSection47PowerDigitHeight_le_dim {s Ddim : ℕ}
    (hD : 0 < Ddim) :
    paperCRSection47PowerDigitHeight s Ddim ≤ Ddim := by
  let targetHeight : ℕ := paperCRSection47PowerHeight Ddim
  have htarget_pos : 0 < targetHeight := paperCRSection47PowerHeight_pos Ddim
  have htarget_eq : targetHeight = Ddim :=
    paperCRSection47PowerHeight_eq_of_pos hD
  have hdigits :
      s + 1 ≤ paperCRSection47PowerBase s targetHeight ^ targetHeight :=
    paperCRSection47PowerBase_digits htarget_pos
  have hdigits_dim :
      s + 1 ≤ paperCRSection47PowerBaseForDim s Ddim ^ Ddim := by
    simpa [paperCRSection47PowerBaseForDim, targetHeight, htarget_eq] using hdigits
  exact paperCRSection47DigitHeight_le_of_digits
    (Nat.succ_le_of_lt hD) hdigits_dim

/-- The upper-degree denominator for the exact height consumes at most
one current lower-degree factor. -/
theorem paperCRSection47PowerDigitHeight_pow_pred_le_succ (s Ddim : ℕ) :
    paperCRSection47PowerBaseForDim s Ddim ^
        (paperCRSection47PowerDigitHeight s Ddim - 1) ≤
      s + 1 := by
  exact paperCRSection47DigitHeight_pow_pred_le_succ
    (lt_of_lt_of_le (by norm_num : 1 < 2)
      (paperCRSection47PowerBaseForDim_ge_two s Ddim))

/-- Exact cumulative-loss comparison specialized to the §4.6 base/height choice.

The denominator recurrence in the recursive schedule uses
`b_j^(t_j-1)` with
`b_j = paperCRSection47PowerBaseForDim (s_j) D` and
`t_j = paperCRSection47PowerDigitHeight (s_j) D`.  The exact height lemma
gives `b_j^(t_j-1) ≤ s_j+1`, so the cumulative loss for round `i` is bounded
by the lower-degree prefix product. -/
theorem paperCRSection47_cumulative_powerDigit_loss_le_lower_product_of_recurrence
    {lowerDeg dim denom : ℕ → ℕ} {Ddim i : ℕ}
    (hsucc :
      lowerDeg (i + 1) =
        dim i * paperCRSection47PowerDigitHeight (lowerDeg i) Ddim *
          (paperCRSection47PowerBaseForDim (lowerDeg i) Ddim - 1))
    (hdenom :
      ∀ j : ℕ, j < i →
        denom j =
          paperCRSection47PowerBaseForDim (lowerDeg j) Ddim ^
            (paperCRSection47PowerDigitHeight (lowerDeg j) Ddim - 1)) :
    ((dim i * paperCRSection47PowerDigitHeight (lowerDeg i) Ddim *
          (paperCRSection47PowerBaseForDim (lowerDeg i) Ddim - 1)) *
        (lowerDeg i + 1)) *
        (∏ j ∈ Finset.range i, denom j) ≤
      lowerDeg (i + 1) *
        (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) := by
  let height : ℕ → ℕ :=
    fun j => paperCRSection47PowerDigitHeight (lowerDeg j) Ddim
  let base : ℕ → ℕ :=
    fun j => paperCRSection47PowerBaseForDim (lowerDeg j) Ddim
  have hsucc' :
      lowerDeg (i + 1) = dim i * height i * (base i - 1) := by
    simp [height, base, hsucc]
  have hdenom_le :
      ∀ j : ℕ, j < i → denom j ≤ lowerDeg j + 1 := by
    intro j hj
    rw [hdenom j hj]
    exact paperCRSection47PowerDigitHeight_pow_pred_le_succ
      (lowerDeg j) Ddim
  exact paperCRSection47_cumulative_powerDigit_loss_le_lower_product
    (lowerDeg := lowerDeg) (dim := dim) (height := height)
    (base := base) (denom := denom) (i := i) hsucc' hdenom_le

/-- The exact paper height gives a successor lower degree no larger than the
coarser `t = D` recurrence used in the (4.24) envelope
analysis. -/
theorem paperCRSection47PowerDigitHeight_successor_le_dim_successor
    {d s Ddim : ℕ} (hD : 0 < Ddim) :
    d * paperCRSection47PowerDigitHeight s Ddim *
        (paperCRSection47PowerBaseForDim s Ddim - 1) ≤
      d * Ddim * (paperCRSection47PowerBase s Ddim - 1) := by
  have hheight := paperCRSection47PowerDigitHeight_le_dim (s := s) hD
  rw [paperCRSection47PowerBaseForDim_eq_of_pos hD]
  exact Nat.mul_le_mul_right
    (paperCRSection47PowerBase s Ddim - 1)
    (Nat.mul_le_mul_left d hheight)

/-- Natural-sequence form of
`paperCRSection47PowerDigitHeight_successor_le_dim_successor`, used to apply
the §4.7 envelope lemmas to the exact recurrence. -/
theorem paperCRSection47PowerDigitHeight_succ_le_dim_successor
    {lowerDeg dim : ℕ → ℕ} {i Ddim : ℕ} (hD : 0 < Ddim)
    (hsucc :
      lowerDeg (i + 1) ≤
        dim i * paperCRSection47PowerDigitHeight (lowerDeg i) Ddim *
          (paperCRSection47PowerBaseForDim (lowerDeg i) Ddim - 1)) :
    lowerDeg (i + 1) ≤
      dim i * Ddim *
        (paperCRSection47PowerBase (lowerDeg i) Ddim - 1) :=
  hsucc.trans
    (paperCRSection47PowerDigitHeight_successor_le_dim_successor
      (d := dim i) (s := lowerDeg i) hD)

/-- The finite base-`2` height used in the late §4.7 recurrence phase.  The
paper says that once `b_i = 2`, the associated `t_i` is poly-log-logarithmic;
formally this is the positive binary ceiling height for exponents `0,...,s`. -/
def paperCRSection47BinaryHeight (s : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (s + 1))

theorem paperCRSection47BinaryHeight_pos (s : ℕ) :
    0 < paperCRSection47BinaryHeight s := by
  simp [paperCRSection47BinaryHeight]

/-- The final base-`2` height is monotone in the active lower degree. -/
theorem paperCRSection47BinaryHeight_mono {s t : ℕ} (hst : s ≤ t) :
    paperCRSection47BinaryHeight s ≤ paperCRSection47BinaryHeight t := by
  dsimp [paperCRSection47BinaryHeight]
  exact max_le_max le_rfl (Nat.clog_mono_right 2 (Nat.succ_le_succ hst))

theorem paperCRSection47BinaryHeight_digits (s : ℕ) :
    s + 1 ≤ 2 ^ paperCRSection47BinaryHeight s := by
  have hclog : s + 1 ≤ 2 ^ Nat.clog 2 (s + 1) :=
    Nat.le_pow_clog (by norm_num : 1 < 2) (s + 1)
  have hpow :
      2 ^ Nat.clog 2 (s + 1) ≤
        2 ^ paperCRSection47BinaryHeight s := by
    exact Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (Nat.le_max_right 1 (Nat.clog 2 (s + 1)))
  exact hclog.trans hpow

/-- The predecessor power for the final binary digit height is bounded by the
current lower-degree window.

This is the exact finite version of the §4.7 ratio paragraph in the final
base-`2` round: when `t` is the formal binary height of `s`, the upper-degree
division by `2^(t-1)` consumes at most one current lower-degree factor
`s+1`. -/
theorem paperCRSection47BinaryHeight_pow_pred_le_succ (s : ℕ) :
    2 ^ (paperCRSection47BinaryHeight s - 1) ≤ s + 1 := by
  by_cases hs : s = 0
  · subst s
    simp [paperCRSection47BinaryHeight]
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    have hn_gt_one : 1 < s + 1 := Nat.succ_lt_succ hs_pos
    have hclog_pos : 0 < Nat.clog 2 (s + 1) :=
      Nat.clog_pos (by norm_num : 1 < 2) hn_gt_one
    have hheight_eq :
        paperCRSection47BinaryHeight s = Nat.clog 2 (s + 1) := by
      dsimp [paperCRSection47BinaryHeight]
      exact max_eq_right (Nat.succ_le_of_lt hclog_pos)
    have hpred_lt :
        2 ^ (Nat.clog 2 (s + 1)).pred < s + 1 :=
      Nat.pow_pred_clog_lt_self 2 hn_gt_one
    have hpred_eq :
        paperCRSection47BinaryHeight s - 1 =
          (Nat.clog 2 (s + 1)).pred := by
      rw [hheight_eq]
      rfl
    rw [hpred_eq]
    exact Nat.le_of_lt hpred_lt

/-- If a domain budget `D` already has enough binary digits for the current
lower degree, the formal binary height is within that budget. -/
theorem paperCRSection47BinaryHeight_le_of_digits {s D : ℕ}
    (hD : 1 ≤ D) (hdigits : s + 1 ≤ 2 ^ D) :
    paperCRSection47BinaryHeight s ≤ D := by
  dsimp [paperCRSection47BinaryHeight]
  exact max_le hD (Nat.clog_le_of_le_pow hdigits)

/-- A crude but useful finite fallback: once the active lower-degree envelope is
positive, its binary height is no larger than the envelope itself.  The
§4.7 stopping proof uses a sharper polylog-log domination, but this bound is
often enough for intermediate recurrence bookkeeping. -/
theorem paperCRSection47BinaryHeight_le_self {s : ℕ} (hs : 1 ≤ s) :
    paperCRSection47BinaryHeight s ≤ s := by
  exact paperCRSection47BinaryHeight_le_of_digits hs
    (Nat.succ_le_iff.mpr s.lt_two_pow_self)

/-- Real-logarithmic upper bound on the formal late-phase binary digit height.

This translates the exact `Nat.clog` height into the analytic `log log n`
language used in §4.7.  Later stopping estimates can combine it with an
upper bound on `s+1` and monotonicity of `logb`. -/
theorem paperCRSection47BinaryHeight_cast_le_one_add_logb (s : ℕ) :
    ((paperCRSection47BinaryHeight s : ℕ) : ℝ) ≤
      1 + Real.logb 2 (((s + 1 : ℕ) : ℝ)) := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (((s + 1 : ℕ) : ℝ)) := by
    have hs : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hs
  have hceil :
      ((Nat.clog 2 (s + 1) : ℕ) : ℝ) ≤
        Real.logb 2 (((s + 1 : ℕ) : ℝ)) + 1 := by
    rw [← Real.natCeil_logb_natCast 2 (s + 1)]
    exact (Nat.ceil_lt_add_one hlog_nonneg).le
  have hone :
      ((1 : ℕ) : ℝ) ≤ 1 + Real.logb 2 (((s + 1 : ℕ) : ℝ)) := by
    norm_num [Nat.cast_add, Nat.cast_one] at hlog_nonneg ⊢
    linarith
  dsimp [paperCRSection47BinaryHeight]
  rw [Nat.cast_max]
  exact max_le hone (by linarith)

/-- Monotone form of the real-logarithmic binary-height bound.  This is the
finite step used in §4.7 after bounding the last active lower-degree by an
external polylogarithmic envelope. -/
theorem paperCRSection47BinaryHeight_cast_le_one_add_logb_of_le {s : ℕ} {U : ℝ}
    (hU : (((s + 1 : ℕ) : ℝ)) ≤ U) :
    ((paperCRSection47BinaryHeight s : ℕ) : ℝ) ≤ 1 + Real.logb 2 U := by
  have hx : 0 < (((s + 1 : ℕ) : ℝ)) := by
    positivity
  have hmono :
      Real.logb 2 (((s + 1 : ℕ) : ℝ)) ≤ Real.logb 2 U :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num : (1 : ℝ) < 2) hx hU
  have hheight := paperCRSection47BinaryHeight_cast_le_one_add_logb s
  linarith

/-- Polylogarithmic lower-degree envelopes give affine logarithmic bounds on
the formal binary height.

In §4.7 this is applied with `x = log n`: if the last predecessor lower degree
is `O((log n)^p)`, then the final base-`2` digit height is
`O(log log n)`, with explicit constants. -/
theorem paperCRSection47BinaryHeight_cast_le_affine_log_of_rpow_bound
    {s : ℕ} {A p x : ℝ} (hA : 0 < A) (hx : 1 ≤ x)
    (hs : (((s + 1 : ℕ) : ℝ)) ≤ A * x ^ p) :
    ((paperCRSection47BinaryHeight s : ℕ) : ℝ) ≤
      (p / Real.log 2) * Real.log x + (1 + |Real.logb 2 A|) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hheight :
      ((paperCRSection47BinaryHeight s : ℕ) : ℝ) ≤
        1 + Real.logb 2 (A * x ^ p) :=
    paperCRSection47BinaryHeight_cast_le_one_add_logb_of_le hs
  have hxpow_ne : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hxpos p).ne'
  have hlogb_prod :
      Real.logb 2 (A * x ^ p) =
        Real.logb 2 A + p * Real.logb 2 x := by
    rw [Real.logb_mul hA.ne' hxpow_ne,
      Real.logb_rpow_eq_mul_logb_of_pos hxpos]
  have hlogb_x : Real.logb 2 x = Real.log x / Real.log 2 := by
    rfl
  calc
    ((paperCRSection47BinaryHeight s : ℕ) : ℝ)
        ≤ 1 + Real.logb 2 (A * x ^ p) := hheight
    _ = (p / Real.log 2) * Real.log x + (1 + Real.logb 2 A) := by
      rw [hlogb_prod, hlogb_x]
      ring
    _ ≤ (p / Real.log 2) * Real.log x + (1 + |Real.logb 2 A|) := by
      linarith [le_abs_self (Real.logb 2 A)]

/-- Large-field binary-height bound from a polylogarithmic lower-degree
envelope.

This is the finite form of the §4.7 step saying that, once the active lower
degree before the final base-`2` round is polylogarithmic in `n`, the number
of binary digits needed for the power-substitution height is only
poly-log-logarithmic and therefore fits inside the product-check dimension
`Θ(log^{1-β} n)`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_binaryHeight_le_prodCheckDim_threshold_of_polylog_bound
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {s : ℕ} {A p : ℝ} (hA : 0 < A) (hp : 0 ≤ p)
    (hs : (((s + 1 : ℕ) : ℝ)) ≤
      A * (Real.log (baseline.inputSize : ℝ)) ^ p) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      paperCRSection47BinaryHeight s ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let heightCoeff : ℝ := p / Real.log 2
  let heightConst : ℝ := 1 + |Real.logb 2 A|
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hheightCoeff_nonneg : 0 ≤ heightCoeff := by
    dsimp [heightCoeff]
    exact div_nonneg hp hlog2_pos.le
  have hheightConst_nonneg : 0 ≤ heightConst := by
    dsimp [heightConst]
    positivity
  rcases hasymp.exists_affine_logLogInput_rpow_pow_le_prodCheckDim_threshold
      heightCoeff heightConst 1 1 hheightCoeff_nonneg hheightConst_nonneg
      (by norm_num : (0 : ℝ) ≤ 1) with
    ⟨qDim, hqDim⟩
  rcases hasymp.exists_exp_one_le_log_inputSize_threshold with
    ⟨qLog, hqLog⟩
  let q₀ : ℝ := max qDim qLog
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hx_ge_exp : Real.exp 1 ≤ x := by
    exact hqLog ((le_max_right qDim qLog).trans hlarge)
  have hx_ge_one : 1 ≤ x := by
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 := by
      exact
        (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1)).mp
          (by norm_num)
    exact hexp_one.trans hx_ge_exp
  have hheightReal :
      ((paperCRSection47BinaryHeight s : ℕ) : ℝ) ≤
        heightCoeff * Real.log x + heightConst := by
    simpa [x, heightCoeff, heightConst] using
      paperCRSection47BinaryHeight_cast_le_affine_log_of_rpow_bound
        (s := s) (A := A) (p := p) (x := x) hA hx_ge_one hs
  have hdimReal :
      (heightCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          heightConst) ^ (1 : ℕ) ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) :=
    hqDim ((le_max_left qDim qLog).trans hlarge)
  have hlinearDim :
      heightCoeff * Real.log x + heightConst ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) := by
    simpa [x] using hdimReal
  exact Nat.cast_le.mp (hheightReal.trans hlinearDim)

/-- Uniform form of the late-phase binary-height bound.

The large-field threshold depends only on the polylogarithmic envelope
constants `A,p`, not on the concrete lower degree `s`.  This is the form needed
after the recursive schedule proves a polylogarithmic bound for the critical
round. -/
theorem PaperCRLemma33AsymptoticRegime.exists_binaryHeight_le_prodCheckDim_threshold_of_polylog_bound_uniform
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A p : ℝ} (hA : 0 < A) (hp : 0 ≤ p) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {s : ℕ},
        (((s + 1 : ℕ) : ℝ)) ≤
          A * (Real.log (baseline.inputSize : ℝ)) ^ p →
        paperCRSection47BinaryHeight s ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let heightCoeff : ℝ := p / Real.log 2
  let heightConst : ℝ := 1 + |Real.logb 2 A|
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hheightCoeff_nonneg : 0 ≤ heightCoeff := by
    dsimp [heightCoeff]
    exact div_nonneg hp hlog2_pos.le
  have hheightConst_nonneg : 0 ≤ heightConst := by
    dsimp [heightConst]
    positivity
  rcases hasymp.exists_affine_logLogInput_rpow_pow_le_prodCheckDim_threshold
      heightCoeff heightConst 1 1 hheightCoeff_nonneg hheightConst_nonneg
      (by norm_num : (0 : ℝ) ≤ 1) with
    ⟨qDim, hqDim⟩
  rcases hasymp.exists_exp_one_le_log_inputSize_threshold with
    ⟨qLog, hqLog⟩
  let q₀ : ℝ := max qDim qLog
  refine ⟨q₀, ?_⟩
  intro hlarge s hs
  have hx_ge_exp : Real.exp 1 ≤ x := by
    exact hqLog ((le_max_right qDim qLog).trans hlarge)
  have hx_ge_one : 1 ≤ x := by
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 := by
      exact
        (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1)).mp
          (by norm_num)
    exact hexp_one.trans hx_ge_exp
  have hheightReal :
      ((paperCRSection47BinaryHeight s : ℕ) : ℝ) ≤
        heightCoeff * Real.log x + heightConst := by
    simpa [x, heightCoeff, heightConst] using
      paperCRSection47BinaryHeight_cast_le_affine_log_of_rpow_bound
        (s := s) (A := A) (p := p) (x := x) hA hx_ge_one hs
  have hdimReal :
      (heightCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          heightConst) ^ (1 : ℕ) ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) :=
    hqDim ((le_max_left qDim qLog).trans hlarge)
  have hlinearDim :
      heightCoeff * Real.log x + heightConst ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) := by
    simpa [x] using hdimReal
  exact Nat.cast_le.mp (hheightReal.trans hlinearDim)

/-- Positivity of the explicit critical-index polylogarithmic coefficient. -/
theorem PaperCRLemma33AsymptoticRegime.criticalPolylogCoeff_pos
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (B : ℝ) :
    0 < hasymp.criticalPolylogCoeff B := by
  dsimp [PaperCRLemma33AsymptoticRegime.criticalPolylogCoeff]
  have hmax_pos :
      0 < max (B * hasymp.dimUpperConst + 1) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact mul_pos hmax_pos (Real.exp_pos _)

/-- The §4.7 critical-index recurrence gives a binary height within the
product-check dimension budget.

This is the formal late-phase statement needed before the final stopping
binomial: after the recurrence has reached the critical index `i₀`, the exact
base-`2` digit height for that lower degree fits inside `D = Θ(log^{1-β} n)`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_criticalBinaryHeight_le_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (hzero :
      lowerDeg 0 =
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hdim : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B)
    (hsucc : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      paperCRSection47BinaryHeight
          (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rcases hasymp.exists_powerLowerDeg_critical_polylog_bound
      (B := B) hB hzero hdim hsucc with
    ⟨qCrit, hqCrit⟩
  rcases
      hasymp.exists_binaryHeight_le_prodCheckDim_threshold_of_polylog_bound_uniform
        (A := hasymp.criticalPolylogCoeff B) (p := 1 - hasymp.beta)
        (hasymp.criticalPolylogCoeff_pos B)
        (sub_nonneg.mpr hasymp.beta_lt_one.le) with
    ⟨qBin, hqBin⟩
  let q₀ : ℝ := max qCrit qBin
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hcrit :=
    hqCrit ((le_max_left qCrit qBin).trans hlarge)
  exact
    hqBin ((le_max_right qCrit qBin).trans hlarge)
      (s := lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) hcrit

/-- Uniform critical-index binary-height bound.

This is the uniform version of
`exists_criticalBinaryHeight_le_prodCheckDim` used by the constructor: the field-size threshold is
chosen before the concrete recursive reader sequence is constructed. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_criticalBinaryHeight_le_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBase (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        paperCRSection47BinaryHeight
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rcases hasymp.exists_uniform_powerLowerDeg_critical_polylog_bound
      (B := B) hB with
    ⟨qCrit, hqCrit⟩
  rcases
      hasymp.exists_binaryHeight_le_prodCheckDim_threshold_of_polylog_bound_uniform
        (A := hasymp.criticalPolylogCoeff B) (p := 1 - hasymp.beta)
        (hasymp.criticalPolylogCoeff_pos B)
        (sub_nonneg.mpr hasymp.beta_lt_one.le) with
    ⟨qBin, hqBin⟩
  let q₀ : ℝ := max qCrit qBin
  refine ⟨q₀, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsucc
  have hcrit :
      (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta) + 1 : ℕ) : ℝ)) ≤
        hasymp.criticalPolylogCoeff B *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) :=
    hqCrit ((le_max_left qCrit qBin).trans hlarge) hzero hdim hsucc
  exact
    hqBin ((le_max_right qCrit qBin).trans hlarge)
      (s := lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) hcrit

/-- The final §4.7 base-`2` power-substitution round has lower degree bounded
by a fixed active-dimension constant times the product-check dimension budget.

This is the arithmetic step immediately after the critical-index bound: once
`s_*(R_{i₀})` is polylogarithmic, its exact binary digit height fits inside
`D = Θ(log^{1-β} n)`.  Therefore the base-`2` successor
`s_*(R_{i₀+1}) = d_*(R_{i₀}) * t_{i₀}` is at most `B * D` whenever the active
dimension at the critical round is bounded by the fixed constant `B`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_finalBinaryRoundLowerDeg_le_const_mul_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ} {B : ℕ}
    (hzero :
      lowerDeg 0 =
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hdimPrefix :
      ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B)
    (hsuccPrefix : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (hdimCritical :
      dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B)
    (hsuccBinary :
      lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) ≤
        dim (paperCRSection47CriticalIndex hasymp.beta) *
          paperCRSection47BinaryHeight
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) *
          (2 - 1)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) ≤
        B *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rcases hasymp.exists_criticalBinaryHeight_le_prodCheckDim
      (B := (B : ℝ)) (by positivity) hzero
      (fun i hi => by exact_mod_cast hdimPrefix i hi)
      hsuccPrefix with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hheight := hq₀ hlarge
  have hbinary :
      lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) ≤
        dim (paperCRSection47CriticalIndex hasymp.beta) *
          paperCRSection47BinaryHeight
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) := by
    simpa using hsuccBinary
  exact hbinary.trans (Nat.mul_le_mul hdimCritical hheight)

/-- Real polylogarithmic envelope for the final base-`2` lower degree.

This is the scale conversion used in §4.7 after the final binary round:
the finite stopping proof first gives `s_{i₀+1} ≤ B * D`, and the asymptotic
regime converts the product-check dimension bound
`D = O(log^{1-β} n)` into the displayed polylogarithmic estimate. -/
theorem PaperCRLemma33AsymptoticRegime.finalBinaryRoundLowerDeg_cast_le_const_dimUpper
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg : ℕ → ℕ} {B : ℕ}
    (hfinal :
      lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) ≤
        B *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) :
    (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) : ℕ) : ℝ)) ≤
      (B : ℝ) * hasymp.dimUpperConst *
        (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hcast :
      (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) : ℕ) : ℝ)) ≤
        ((B * D.dim : ℕ) : ℝ) := by
    exact_mod_cast hfinal
  have hdim :
      ((B * D.dim : ℕ) : ℝ) ≤
        (B : ℝ) * hasymp.dimUpperConst *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
    calc
      ((B * D.dim : ℕ) : ℝ) = (B : ℝ) * (D.dim : ℝ) := by
        norm_num [Nat.cast_mul]
      _ ≤ (B : ℝ) *
          (hasymp.dimUpperConst *
            (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta)) := by
        exact mul_le_mul_of_nonneg_left (by simpa [D] using hasymp.dim_upper)
          (by positivity)
      _ =
        (B : ℝ) * hasymp.dimUpperConst *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
        ring
  exact hcast.trans hdim

/-- The final §4.7 base-`2` round has poly-log-logarithmic lower degree.

This is the sharper form of the previous bound and matches the paper's
paragraph "Parameters of `R^{i₀+1}`": the critical round has
`s_*(R_{i₀}) = O(log^{1-β} n)`, so the binary digit height used by the next
power-substitution round is `O(log log n)`, and the successor lower degree is
only a constant multiple of that height. -/
theorem PaperCRLemma33AsymptoticRegime.exists_finalBinaryRoundLowerDeg_succ_le_affine_logLog
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ} {B : ℕ}
    (hzero :
      lowerDeg 0 =
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hdimPrefix :
      ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B)
    (hsuccPrefix : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (hdimCritical :
      dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B)
    (hsuccBinary :
      lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) ≤
        dim (paperCRSection47CriticalIndex hasymp.beta) *
          paperCRSection47BinaryHeight
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) *
          (2 - 1)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ((lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) + 1 : ℕ) : ℝ) ≤
        (B : ℝ) *
            (((1 - hasymp.beta) / Real.log 2) *
                Real.log (Real.log (baseline.inputSize : ℝ)) +
              (1 + |Real.logb 2 (hasymp.criticalPolylogCoeff (B : ℝ))|)) +
          1 := by
  rcases hasymp.exists_powerLowerDeg_critical_polylog_bound
      (B := (B : ℝ)) (by positivity) hzero
      (fun i hi => by exact_mod_cast hdimPrefix i hi)
      hsuccPrefix with
    ⟨qCrit, hqCrit⟩
  rcases hasymp.exists_exp_one_le_log_inputSize_threshold with
    ⟨qLog, hqLog⟩
  let q₀ : ℝ := max qCrit qLog
  refine ⟨q₀, ?_⟩
  intro hlarge
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let A : ℝ := hasymp.criticalPolylogCoeff (B : ℝ)
  let H : ℕ := paperCRSection47BinaryHeight (lowerDeg crit)
  have hcritPoly :
      ((lowerDeg crit + 1 : ℕ) : ℝ) ≤
        A * x ^ (1 - hasymp.beta) := by
    simpa [crit, x, A] using
      hqCrit ((le_max_left qCrit qLog).trans hlarge)
  have hx_ge_exp : Real.exp 1 ≤ x := by
    simpa [x] using hqLog ((le_max_right qCrit qLog).trans hlarge)
  have hx_ge_one : 1 ≤ x := by
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 := by
      exact
        (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1)).mp
          (by norm_num)
    exact hexp_one.trans hx_ge_exp
  have hheightReal :
      (H : ℝ) ≤
        ((1 - hasymp.beta) / Real.log 2) * Real.log x +
          (1 + |Real.logb 2 A|) := by
    simpa [H, A] using
      paperCRSection47BinaryHeight_cast_le_affine_log_of_rpow_bound
        (s := lowerDeg crit) (A := A) (p := 1 - hasymp.beta) (x := x)
        (hasymp.criticalPolylogCoeff_pos (B : ℝ)) hx_ge_one hcritPoly
  have hbinaryNat :
      lowerDeg (crit + 1) ≤ dim crit * H := by
    simpa [crit, H] using hsuccBinary
  have hfinalCast :
      ((lowerDeg (crit + 1) + 1 : ℕ) : ℝ) ≤
        ((dim crit * H + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ hbinaryNat
  have hdimCriticalReal : (dim crit : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hdimCritical
  have hH_nonneg : 0 ≤ (H : ℝ) := by
    exact_mod_cast Nat.zero_le H
  have hB_nonneg : 0 ≤ (B : ℝ) := by
    exact_mod_cast Nat.zero_le B
  have hdimMul :
      (dim crit : ℝ) * (H : ℝ) + 1 ≤ (B : ℝ) * (H : ℝ) + 1 := by
    have hmul :
        (dim crit : ℝ) * (H : ℝ) ≤ (B : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_right hdimCriticalReal hH_nonneg
    nlinarith
  have hheightMul :
      (B : ℝ) * (H : ℝ) + 1 ≤
        (B : ℝ) *
            (((1 - hasymp.beta) / Real.log 2) * Real.log x +
              (1 + |Real.logb 2 A|)) +
          1 := by
    have hmul :
        (B : ℝ) * (H : ℝ) ≤
          (B : ℝ) *
            (((1 - hasymp.beta) / Real.log 2) * Real.log x +
              (1 + |Real.logb 2 A|)) :=
      mul_le_mul_of_nonneg_left hheightReal hB_nonneg
    nlinarith
  calc
    ((lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) + 1 : ℕ) : ℝ)
        = ((lowerDeg (crit + 1) + 1 : ℕ) : ℝ) := by
          simp [crit]
    _ ≤ ((dim crit * H + 1 : ℕ) : ℝ) := hfinalCast
    _ = (dim crit : ℝ) * (H : ℝ) + 1 := by
      norm_num [Nat.cast_add, Nat.cast_mul]
    _ ≤ (B : ℝ) * (H : ℝ) + 1 := hdimMul
    _ ≤
        (B : ℝ) *
            (((1 - hasymp.beta) / Real.log 2) *
                Real.log (Real.log (baseline.inputSize : ℝ)) +
              (1 + |Real.logb 2 (hasymp.criticalPolylogCoeff (B : ℝ))|)) +
          1 := by
        simpa [x, A] using hheightMul

/-- The rounded §4.7 base computed from the binary height is exactly `2`. -/
theorem paperCRSection47PowerBase_binaryHeight_eq_two (s : ℕ) :
    paperCRSection47PowerBase s (paperCRSection47BinaryHeight s) = 2 := by
  exact paperCRSection47PowerBase_eq_two_of_binary_digits
    (paperCRSection47BinaryHeight_pos s)
    (paperCRSection47BinaryHeight_digits s)

/-- If the dimension budget already fits the current binary digit expansion,
then the §4.6 base chosen from that budget clips to the paper's mandatory
minimum base `2`. -/
theorem paperCRSection47PowerBaseForDim_eq_two_of_binaryHeight_le_dim
    {s Ddim : ℕ} (hD : 0 < Ddim)
    (hbinary : paperCRSection47BinaryHeight s ≤ Ddim) :
    paperCRSection47PowerBaseForDim s Ddim = 2 := by
  dsimp [paperCRSection47PowerBaseForDim]
  rw [paperCRSection47PowerHeight_eq_of_pos hD]
  apply paperCRSection47PowerBase_eq_two_of_binary_digits hD
  have hpow :
      2 ^ paperCRSection47BinaryHeight s ≤ 2 ^ Ddim :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) hbinary
  exact (paperCRSection47BinaryHeight_digits s).trans hpow

/-- When the §4.6 base clips to `2`, the exact digit height is
the binary height used in the late §4.7 analysis. -/
theorem paperCRSection47PowerDigitHeight_eq_binary_of_baseForDim_eq_two
    {s Ddim : ℕ}
    (hbase : paperCRSection47PowerBaseForDim s Ddim = 2) :
    paperCRSection47PowerDigitHeight s Ddim =
      paperCRSection47BinaryHeight s := by
  simp [paperCRSection47PowerDigitHeight, paperCRSection47DigitHeight,
    Codes.Framing.positiveDigitHeight,
    paperCRSection47BinaryHeight, hbase]

/-- Late-phase specialization of the exact §4.6 height: if binary
digits already fit in the dimension budget, the base is `2` and the exact
height is precisely the binary height. -/
theorem paperCRSection47PowerDigitHeight_eq_binary_of_binaryHeight_le_dim
    {s Ddim : ℕ} (hD : 0 < Ddim)
    (hbinary : paperCRSection47BinaryHeight s ≤ Ddim) :
    paperCRSection47PowerDigitHeight s Ddim =
      paperCRSection47BinaryHeight s := by
  exact paperCRSection47PowerDigitHeight_eq_binary_of_baseForDim_eq_two
    (paperCRSection47PowerBaseForDim_eq_two_of_binaryHeight_le_dim hD hbinary)

/-- Paper §4.7's finite power-height schedule.

Before the critical index `i₀ = ceil(β/(1-β))`, the constructor uses the full
product-check dimension budget `D = Θ(log^{1-β} n)` as the
power-substitution digit height.  At the critical round itself, the base has
clipped to `2`, and the paper uses only the exact binary digit height of the
current lower degree. -/
def paperCRSection47ScheduledPowerHeight
    (β : ℝ) (Ddim i s : ℕ) : ℕ :=
  if i < paperCRSection47CriticalIndex β then
    paperCRSection47PowerHeight Ddim
  else
    paperCRSection47BinaryHeight s

theorem paperCRSection47ScheduledPowerHeight_of_lt_critical
    {β : ℝ} {Ddim i s : ℕ}
    (hi : i < paperCRSection47CriticalIndex β) :
    paperCRSection47ScheduledPowerHeight β Ddim i s =
      paperCRSection47PowerHeight Ddim := by
  simp [paperCRSection47ScheduledPowerHeight, hi]

/-- In the large-degree phase, the scheduled height is literally the
product-check dimension whenever that dimension is positive. -/
theorem paperCRSection47ScheduledPowerHeight_eq_dim_of_lt_critical
    {β : ℝ} {Ddim i s : ℕ} (hD : 0 < Ddim)
    (hi : i < paperCRSection47CriticalIndex β) :
    paperCRSection47ScheduledPowerHeight β Ddim i s = Ddim := by
  rw [paperCRSection47ScheduledPowerHeight_of_lt_critical hi]
  exact paperCRSection47PowerHeight_eq_of_pos hD

theorem paperCRSection47ScheduledPowerHeight_of_not_lt_critical
    {β : ℝ} {Ddim i s : ℕ}
    (hi : ¬ i < paperCRSection47CriticalIndex β) :
    paperCRSection47ScheduledPowerHeight β Ddim i s =
      paperCRSection47BinaryHeight s := by
  simp [paperCRSection47ScheduledPowerHeight, hi]

/-- At the critical round, the scheduled height is the exact binary height.
This is the formal version of §4.7's final base-`2` power-substitution
round. -/
theorem paperCRSection47ScheduledPowerHeight_critical
    (β : ℝ) (Ddim s : ℕ) :
    paperCRSection47ScheduledPowerHeight β Ddim
        (paperCRSection47CriticalIndex β) s =
      paperCRSection47BinaryHeight s := by
  apply paperCRSection47ScheduledPowerHeight_of_not_lt_critical
  exact Nat.lt_irrefl _

theorem paperCRSection47ScheduledPowerHeight_pos
    (β : ℝ) (Ddim i s : ℕ) :
    0 < paperCRSection47ScheduledPowerHeight β Ddim i s := by
  by_cases hi : i < paperCRSection47CriticalIndex β
  · rw [paperCRSection47ScheduledPowerHeight_of_lt_critical hi]
    exact paperCRSection47PowerHeight_pos Ddim
  · rw [paperCRSection47ScheduledPowerHeight_of_not_lt_critical hi]
    exact paperCRSection47BinaryHeight_pos s

/-- The scheduled height fits in the product-check dimension budget once the
late binary-height case is known to fit there.  This is the exact
`t_i ≤ log^{1-β} n` bookkeeping used in §4.7. -/
theorem paperCRSection47ScheduledPowerHeight_le_dim
    {β : ℝ} {Ddim i s : ℕ} (hD : 0 < Ddim)
    (hbinary : paperCRSection47BinaryHeight s ≤ Ddim) :
    paperCRSection47ScheduledPowerHeight β Ddim i s ≤ Ddim := by
  by_cases hi : i < paperCRSection47CriticalIndex β
  · rw [paperCRSection47ScheduledPowerHeight_eq_dim_of_lt_critical hD hi]
  · rw [paperCRSection47ScheduledPowerHeight_of_not_lt_critical hi]
    exact hbinary

/-- The scheduled base has the paper's mandatory lower bound. -/
theorem paperCRSection47ScheduledPowerBase_ge_two
    (β : ℝ) (Ddim i s : ℕ) :
    2 ≤
      paperCRSection47PowerBase s
        (paperCRSection47ScheduledPowerHeight β Ddim i s) := by
  exact paperCRSection47PowerBase_ge_two _ _

/-- The scheduled base and height satisfy Proposition 4.19's digit expansion
obligation. -/
theorem paperCRSection47ScheduledPowerBase_digits
    (β : ℝ) (Ddim i s : ℕ) :
    s + 1 ≤
      paperCRSection47PowerBase s
          (paperCRSection47ScheduledPowerHeight β Ddim i s) ^
        paperCRSection47ScheduledPowerHeight β Ddim i s := by
  exact paperCRSection47PowerBase_digits
    (paperCRSection47ScheduledPowerHeight_pos β Ddim i s)

/-- At the critical round, the scheduled base is exactly `2`. -/
theorem paperCRSection47ScheduledPowerBase_critical_eq_two
    (β : ℝ) (Ddim s : ℕ) :
    paperCRSection47PowerBase s
        (paperCRSection47ScheduledPowerHeight β Ddim
          (paperCRSection47CriticalIndex β) s) =
      2 := by
  rw [paperCRSection47ScheduledPowerHeight_critical]
  exact paperCRSection47PowerBase_binaryHeight_eq_two s

/-- At the critical §4.7 power round the exact upper-degree denominator is
bounded by the current lower-degree window plus one.

The schedule has clipped to base `2` and uses the exact binary height, so this
is the finite rounded statement behind the paper's final ratio-consumption
step. -/
theorem paperCRSection47ScheduledPowerBase_critical_pow_pred_le_succ
    (β : ℝ) (Ddim s : ℕ) :
    (paperCRSection47PowerBase s
        (paperCRSection47ScheduledPowerHeight β Ddim
          (paperCRSection47CriticalIndex β) s)) ^
        (paperCRSection47ScheduledPowerHeight β Ddim
          (paperCRSection47CriticalIndex β) s - 1) ≤
      s + 1 := by
  rw [paperCRSection47ScheduledPowerHeight_critical,
    paperCRSection47PowerBase_binaryHeight_eq_two]
  exact paperCRSection47BinaryHeight_pow_pred_le_succ s

/-- The paper §4.7 scheduled digit height fits inside the product-check
dimension throughout the stored power-substitution prefix.

For every `i < i₀` the schedule uses the full product-check dimension.  For
`i = i₀`, the recurrence envelope proves that the exact binary height of the
critical lower degree fits in that same dimension budget. -/
theorem PaperCRLemma33AsymptoticRegime.exists_scheduledPowerHeight_le_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (hzero :
      lowerDeg 0 =
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hdim : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B)
    (hsucc : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
        paperCRSection47ScheduledPowerHeight hasymp.beta
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
            i (lowerDeg i) ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  rcases hasymp.exists_criticalBinaryHeight_le_prodCheckDim
      (B := B) hB hzero hdim hsucc with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge i hi
  by_cases hlt : i < paperCRSection47CriticalIndex hasymp.beta
  · rw [paperCRSection47ScheduledPowerHeight_eq_dim_of_lt_critical
      (by simpa [D] using hasymp.prodCheckDim_pos) hlt]
  · have hi_eq : i = paperCRSection47CriticalIndex hasymp.beta := by
      omega
    subst i
    rw [paperCRSection47ScheduledPowerHeight_critical]
    simpa [D] using hq₀ hlarge

/-- Uniform scheduled-height budget theorem.

This is the uniform form of
`exists_scheduledPowerHeight_le_prodCheckDim` used by the constructor: choose a single large-field
threshold before the concrete recursive reader sequence exists, and then every
sequence satisfying the §4.7 prefix recurrence has
`t_i ≤ D` through the stored power-substitution prefix. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_scheduledPowerHeight_le_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBase (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        ∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
          paperCRSection47ScheduledPowerHeight hasymp.beta
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
              i (lowerDeg i) ≤
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  rcases hasymp.exists_uniform_criticalBinaryHeight_le_prodCheckDim
      (B := B) hB with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsucc i hi
  by_cases hlt : i < paperCRSection47CriticalIndex hasymp.beta
  · rw [paperCRSection47ScheduledPowerHeight_eq_dim_of_lt_critical
      (by simpa [D] using hasymp.prodCheckDim_pos) hlt]
  · have hi_eq : i = paperCRSection47CriticalIndex hasymp.beta := by
      omega
    subst i
    rw [paperCRSection47ScheduledPowerHeight_critical]
    exact hq₀ hlarge hzero hdim hsucc

/-- Uniform finite-index scheduled-height budget theorem, matching the
`Fin powerRoundCount` fields of the recursive schedule datum. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_finScheduledPowerHeight_le_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℝ} (hB : 0 ≤ B)
    (powerRoundCount : ℕ)
    (hcount :
      powerRoundCount = paperCRSection47PowerRoundCount hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBase (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        ∀ i : Fin powerRoundCount,
          paperCRSection47ScheduledPowerHeight hasymp.beta
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
              i.1 (lowerDeg i.1) ≤
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rcases hasymp.exists_uniform_scheduledPowerHeight_le_prodCheckDim
      (B := B) hB with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsucc i
  exact hq₀ hlarge hzero hdim hsucc i.1
    (paperCRSection47PowerRoundIndex_le_critical_of_count_eq hcount i)

/-- Finite-index form of
`exists_scheduledPowerHeight_le_prodCheckDim`, matching the
`Fin powerRoundCount` fields of the concrete recursive schedule datum. -/
theorem PaperCRLemma33AsymptoticRegime.exists_finScheduledPowerHeight_le_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (hzero :
      lowerDeg 0 =
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hdim : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B)
    (hsucc : ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (powerRoundCount : ℕ)
    (hcount :
      powerRoundCount = paperCRSection47PowerRoundCount hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ i : Fin powerRoundCount,
        paperCRSection47ScheduledPowerHeight hasymp.beta
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
            i.1 (lowerDeg i.1) ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rcases hasymp.exists_scheduledPowerHeight_le_prodCheckDim
      (B := B) hB hzero hdim hsucc with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge i
  exact hq₀ hlarge i.1
    (paperCRSection47PowerRoundIndex_le_critical_of_count_eq hcount i)

/-- Convert a recurrence written with the scheduled §4.7 heights into the
large-degree prefix recurrence expected by Equation (4.24).

For every index strictly before the critical index, the scheduled height is
the full product-check dimension, so the generic scheduled successor inequality
specializes to the prefix recurrence of Equation (4.24). -/
theorem PaperCRLemma33AsymptoticRegime.scheduledSuccessor_prefix
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ}
    (hsucc : ∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          paperCRSection47ScheduledPowerHeight hasymp.beta
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
            i (lowerDeg i) *
          (paperCRSection47PowerBase (lowerDeg i)
            (paperCRSection47ScheduledPowerHeight hasymp.beta
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
              i (lowerDeg i)) - 1)) :
    ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  intro i hi
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hheight :
      paperCRSection47ScheduledPowerHeight hasymp.beta D.dim i (lowerDeg i) =
        D.dim :=
    paperCRSection47ScheduledPowerHeight_eq_dim_of_lt_critical
      (by simpa [D] using hasymp.prodCheckDim_pos) hi
  have h := hsucc i hi.le
  rw [hheight] at h
  simpa [D] using h

/-- Convert the exact §4.6 power-substitution recurrence into the
large-degree prefix recurrence expected by Equation (4.24).

The exact digit height is always at most the dimension budget used to choose the base,
so every exact successor is bounded by the coarse `t = D` successor used in the
envelope induction. -/
theorem PaperCRLemma33AsymptoticRegime.powerDigitSuccessor_prefix
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ}
    (hsucc : ∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          paperCRSection47PowerDigitHeight (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBaseForDim (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) :
    ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBase (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  intro i hi
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  exact
    paperCRSection47PowerDigitHeight_succ_le_dim_successor
      (lowerDeg := lowerDeg) (dim := dim) (i := i) (Ddim := D.dim)
      (by simpa [D] using hasymp.prodCheckDim_pos)
      (by simpa [D] using hsucc i hi.le)

/-- Critical-round specialization of a scheduled §4.7 successor recurrence.

At the critical index the scheduled height is the exact binary height and the
scheduled base is `2`, matching the paper's final base-`2`
power-substitution round. -/
theorem PaperCRLemma33AsymptoticRegime.scheduledSuccessor_critical_binary
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ}
    (hsucc : ∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          paperCRSection47ScheduledPowerHeight hasymp.beta
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
            i (lowerDeg i) *
          (paperCRSection47PowerBase (lowerDeg i)
            (paperCRSection47ScheduledPowerHeight hasymp.beta
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
              i (lowerDeg i)) - 1)) :
      lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) ≤
        dim (paperCRSection47CriticalIndex hasymp.beta) *
          paperCRSection47BinaryHeight
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) *
          (2 - 1) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hheight :
      paperCRSection47ScheduledPowerHeight hasymp.beta D.dim
          (paperCRSection47CriticalIndex hasymp.beta)
          (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) =
        paperCRSection47BinaryHeight
          (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) :=
    paperCRSection47ScheduledPowerHeight_critical _ _ _
  have hbaseBinary :
      paperCRSection47PowerBase
          (lowerDeg (paperCRSection47CriticalIndex hasymp.beta))
          (paperCRSection47BinaryHeight
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta))) =
        2 :=
    paperCRSection47PowerBase_binaryHeight_eq_two
      (lowerDeg (paperCRSection47CriticalIndex hasymp.beta))
  have h := hsucc (paperCRSection47CriticalIndex hasymp.beta) le_rfl
  rw [hheight, hbaseBinary] at h
  simpa [D] using h

/-- Critical-round specialization of the exact §4.6 recurrence.

Once the critical lower degree is small enough that its binary height fits in
the product-check dimension budget, the §4.6 base chosen from that budget is
`2` and the exact Proposition 4.19 height is the binary height.  This recovers
the final base-`2` step used in the stopping proof without assuming the
coarse critical-index schedule. -/
theorem PaperCRLemma33AsymptoticRegime.powerDigitSuccessor_critical_binary
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ}
    (hbinary :
      paperCRSection47BinaryHeight
          (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim)
    (hsucc : ∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
      lowerDeg (i + 1) ≤
        dim i *
          paperCRSection47PowerDigitHeight (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (paperCRSection47PowerBaseForDim (lowerDeg i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) :
      lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) ≤
        dim (paperCRSection47CriticalIndex hasymp.beta) *
          paperCRSection47BinaryHeight
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) *
          (2 - 1) := by
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hD_pos : 0 < D.dim := by
    simpa [D] using hasymp.prodCheckDim_pos
  have hheight :
      paperCRSection47PowerDigitHeight (lowerDeg crit) D.dim =
        paperCRSection47BinaryHeight (lowerDeg crit) := by
    exact
      paperCRSection47PowerDigitHeight_eq_binary_of_binaryHeight_le_dim
        hD_pos (by simpa [D, crit] using hbinary)
  have hbase :
      paperCRSection47PowerBaseForDim (lowerDeg crit) D.dim = 2 := by
    exact
      paperCRSection47PowerBaseForDim_eq_two_of_binaryHeight_le_dim
        hD_pos (by simpa [D, crit] using hbinary)
  have h := hsucc crit le_rfl
  rw [hheight, hbase] at h
  simpa [D, crit] using h

/-- Uniform critical-round base-`2` step for the exact §4.6
power-digit recurrence.

This is the uniform version, used by the constructor, of the late §4.7 observation that once
the recurrence has reached the critical index, the exact §4.6 base chosen from
the product-check dimension budget clips to `2`, and the exact digit height is
the binary height.  The theorem is stated for the
`PowerBaseForDim`/`PowerDigitHeight` recurrence used by the formal
power-substitution constructor, not the coarser scheduled recurrence. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_criticalPowerBaseForDim_eq_two
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        paperCRSection47PowerBaseForDim
              (lowerDeg (paperCRSection47CriticalIndex hasymp.beta))
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim = 2 ∧
          paperCRSection47PowerDigitHeight
              (lowerDeg (paperCRSection47CriticalIndex hasymp.beta))
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim =
            paperCRSection47BinaryHeight
              (lowerDeg (paperCRSection47CriticalIndex hasymp.beta)) := by
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  rcases hasymp.exists_uniform_criticalBinaryHeight_le_prodCheckDim
      (B := B) hB with
    ⟨qBin, hqBin⟩
  refine ⟨qBin, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsuccPower
  have hsuccPrefix :
      ∀ i : ℕ, i < crit →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    intro i hi
    exact
      paperCRSection47PowerDigitHeight_succ_le_dim_successor
        (lowerDeg := lowerDeg) (dim := dim) (i := i) (Ddim := D.dim)
        (by simpa [D] using hasymp.prodCheckDim_pos)
        (by simpa [D, crit] using hsuccPower i hi)
  have hbinary :
      paperCRSection47BinaryHeight (lowerDeg crit) ≤ D.dim := by
    simpa [D, crit] using
      hqBin hlarge hzero
        (by simpa [crit] using hdim)
        (by simpa [D, crit] using hsuccPrefix)
  constructor
  · exact
      paperCRSection47PowerBaseForDim_eq_two_of_binaryHeight_le_dim
        (by simpa [D] using hasymp.prodCheckDim_pos) hbinary
  · exact
      paperCRSection47PowerDigitHeight_eq_binary_of_binaryHeight_le_dim
        (by simpa [D] using hasymp.prodCheckDim_pos) hbinary

/-- Final-power-round form of the critical base-`2` step.

When the rounded §4.7 schedule has
`powerRoundCount = i₀ + 1`, its last power-substitution transition has index
`powerRoundCount - 1 = i₀`.  This restates the critical-index
base/height theorem in the exact shape used by the recursive constructor:
the last §4.6 base chosen from the product-check dimension is `2`, and the
exact digit height is the binary height of the current lower-degree
window. -/
theorem PaperCRLemma33AsymptoticRegime.exists_finalPowerRound_powerBaseForDim_eq_two
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (powerRoundCount : ℕ)
    (hcount : powerRoundCount = paperCRSection47PowerRoundCount hasymp.beta)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        paperCRSection47PowerBaseForDim
              (lowerDeg (powerRoundCount - 1))
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim = 2 ∧
          paperCRSection47PowerDigitHeight
              (lowerDeg (powerRoundCount - 1))
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim =
            paperCRSection47BinaryHeight (lowerDeg (powerRoundCount - 1)) := by
  rcases hasymp.exists_uniform_criticalPowerBaseForDim_eq_two
      (B := B) hB with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsucc
  have hlast :
      powerRoundCount - 1 = paperCRSection47CriticalIndex hasymp.beta :=
    paperCRSection47PowerRoundCount_pred_eq_critical_of_count_eq hcount
  simpa [hlast] using hq₀ hlarge hzero hdim hsucc

/-- Final-power-round lower-degree envelope.

This is the paper's §4.7 statement
`s_*(R^{i₀}) = O(log^{1-β} n)` rewritten at the formal schedule index
`powerRoundCount - 1`.  The hypotheses use the exact
`PowerBaseForDim`/`PowerDigitHeight` successor recurrence; the proof lowers it
to the coarse `t = D` recurrence only internally, exactly as in the
critical-index envelope. -/
theorem PaperCRLemma33AsymptoticRegime.exists_finalPowerRound_lowerDeg_polylog_bound
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (powerRoundCount : ℕ)
    (hcount : powerRoundCount = paperCRSection47PowerRoundCount hasymp.beta)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        (((lowerDeg (powerRoundCount - 1) + 1 : ℕ) : ℝ)) ≤
          hasymp.criticalPolylogCoeff B *
            (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  rcases hasymp.exists_uniform_powerLowerDeg_critical_polylog_bound
      (B := B) hB with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsuccPower
  have hlast :
      powerRoundCount - 1 = paperCRSection47CriticalIndex hasymp.beta :=
    paperCRSection47PowerRoundCount_pred_eq_critical_of_count_eq hcount
  have hsuccPrefix :
      ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    intro i hi
    exact
      paperCRSection47PowerDigitHeight_succ_le_dim_successor
        (lowerDeg := lowerDeg) (dim := dim) (i := i) (Ddim := D.dim)
        (by simpa [D] using hasymp.prodCheckDim_pos)
        (by simpa [D] using hsuccPower i hi)
  simpa [hlast, D] using hq₀ hlarge hzero hdim hsuccPrefix

/-- Final-power-round package for the exact §4.6 base choice.

At the last power-substitution transition
`powerRoundCount - 1 = i₀`, the current lower degree is already
polylogarithmic, its binary digit height fits in the product-check dimension,
and therefore the exact §4.6 base/height pair specializes to the paper's
base-`2` round.  This is the form, used by the constructor, of §4.7's two late
paragraphs before the final stopping-binomial estimate. -/
theorem PaperCRLemma33AsymptoticRegime.exists_finalPowerRound_lateData
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (powerRoundCount : ℕ)
    (hcount : powerRoundCount = paperCRSection47PowerRoundCount hasymp.beta)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        paperCRSection47BinaryHeight (lowerDeg (powerRoundCount - 1)) ≤
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ∧
          paperCRSection47PowerBaseForDim (lowerDeg (powerRoundCount - 1))
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim = 2 ∧
          paperCRSection47PowerDigitHeight (lowerDeg (powerRoundCount - 1))
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim =
            paperCRSection47BinaryHeight (lowerDeg (powerRoundCount - 1)) ∧
          (((lowerDeg (powerRoundCount - 1) + 1 : ℕ) : ℝ)) ≤
            hasymp.criticalPolylogCoeff B *
              (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  rcases hasymp.exists_uniform_criticalBinaryHeight_le_prodCheckDim
      (B := B) hB with
    ⟨qBin, hqBin⟩
  rcases hasymp.exists_finalPowerRound_lowerDeg_polylog_bound
      powerRoundCount hcount (B := B) hB with
    ⟨qLower, hqLower⟩
  let q₀ : ℝ := max qBin qLower
  refine ⟨q₀, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsuccPower
  have hlast :
      powerRoundCount - 1 = paperCRSection47CriticalIndex hasymp.beta :=
    paperCRSection47PowerRoundCount_pred_eq_critical_of_count_eq hcount
  have hsuccPrefix :
      ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    intro i hi
    exact
      paperCRSection47PowerDigitHeight_succ_le_dim_successor
        (lowerDeg := lowerDeg) (dim := dim) (i := i) (Ddim := D.dim)
        (by simpa [D] using hasymp.prodCheckDim_pos)
        (by simpa [D] using hsuccPower i hi)
  have hbinary :
      paperCRSection47BinaryHeight (lowerDeg (powerRoundCount - 1)) ≤ D.dim := by
    simpa [hlast, D] using
      hqBin ((le_max_left qBin qLower).trans hlarge) hzero hdim hsuccPrefix
  have hbase :
      paperCRSection47PowerBaseForDim (lowerDeg (powerRoundCount - 1)) D.dim = 2 :=
    paperCRSection47PowerBaseForDim_eq_two_of_binaryHeight_le_dim
      (by simpa [D] using hasymp.prodCheckDim_pos) hbinary
  have hheight :
      paperCRSection47PowerDigitHeight (lowerDeg (powerRoundCount - 1)) D.dim =
        paperCRSection47BinaryHeight (lowerDeg (powerRoundCount - 1)) :=
    paperCRSection47PowerDigitHeight_eq_binary_of_binaryHeight_le_dim
      (by simpa [D] using hasymp.prodCheckDim_pos) hbinary
  have hlower :
      (((lowerDeg (powerRoundCount - 1) + 1 : ℕ) : ℝ)) ≤
        hasymp.criticalPolylogCoeff B *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) :=
    hqLower ((le_max_right qBin qLower).trans hlarge) hzero hdim hsuccPower
  exact ⟨by simpa [D] using hbinary,
    by simpa [D] using hbase,
    by simpa [D] using hheight,
    hlower⟩

/-- Uniform §4.7 stopping theorem for scheduled lower-degree recurrences.

This is the uniform version of the paper's stopping paragraph.  A
single large-field threshold is chosen from `B` and the asymptotic regime
before the concrete CR reader sequence exists; every later sequence satisfying
the scheduled recurrence and the fixed active-dimension bounds has the final
linearization binomial inside the product-check dimension budget. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_finalStoppingBinomial_threshold_of_scheduledSequences
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℕ} (hB : 1 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B) →
        dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B →
        dim (paperCRSection47CriticalIndex hasymp.beta + 1) ≤ B →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              paperCRSection47ScheduledPowerHeight hasymp.beta
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
                i (lowerDeg i) *
              (paperCRSection47PowerBase (lowerDeg i)
                (paperCRSection47ScheduledPowerHeight hasymp.beta
                  (prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
                  i (lowerDeg i)) - 1)) →
        Extensions.linDim
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1))
            (dim (paperCRSection47CriticalIndex hasymp.beta + 1)) ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hB_real : 0 ≤ (B : ℝ) := by positivity
  rcases
      hasymp.exists_uniform_powerLowerDeg_critical_polylog_bound
        (B := (B : ℝ)) hB_real with
    ⟨qCrit, hqCrit⟩
  let A : ℝ := hasymp.criticalPolylogCoeff (B : ℝ)
  let p : ℝ := 1 - hasymp.beta
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let heightCoeff : ℝ := p / Real.log 2
  let heightConst : ℝ := 1 + |Real.logb 2 A|
  let stopCoeff : ℝ := (B : ℝ) * heightCoeff
  let stopConst : ℝ := (B : ℝ) * heightConst + (B : ℝ)
  have hlog2_pos : 0 < Real.log 2 :=
    Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hp_nonneg : 0 ≤ p := by
    dsimp [p]
    linarith [hasymp.beta_lt_one]
  have hheightCoeff_nonneg : 0 ≤ heightCoeff := by
    dsimp [heightCoeff]
    exact div_nonneg hp_nonneg hlog2_pos.le
  have hheightConst_nonneg : 0 ≤ heightConst := by
    dsimp [heightConst]
    positivity
  have hstopCoeff_nonneg : 0 ≤ stopCoeff := by
    dsimp [stopCoeff]
    positivity
  have hstopConst_nonneg : 0 ≤ stopConst := by
    dsimp [stopConst]
    positivity
  rcases hasymp.exists_affine_logLogInput_rpow_pow_le_prodCheckDim_threshold
      stopCoeff stopConst 1 B hstopCoeff_nonneg hstopConst_nonneg
      (by norm_num : (0 : ℝ) ≤ 1) with
    ⟨qStop, hqStop⟩
  let qHeight : ℝ :=
    Real.exp (hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta)
  refine ⟨max qCrit (max qStop qHeight), ?_⟩
  intro hlarge lowerDeg dim hzero hdimPrefix hcritDim hfinalDim hsuccScheduled
  have hlargeCrit : qCrit ≤ (Fintype.card F : ℝ) :=
    (le_max_left qCrit (max qStop qHeight)).trans hlarge
  have hlargeStop : qStop ≤ (Fintype.card F : ℝ) :=
    ((le_max_left qStop qHeight).trans
      (le_max_right qCrit (max qStop qHeight))).trans hlarge
  have hlargeHeight : qHeight ≤ (Fintype.card F : ℝ) :=
    ((le_max_right qStop qHeight).trans
      (le_max_right qCrit (max qStop qHeight))).trans hlarge
  have hdimPrefixReal :
      ∀ i : ℕ, i < crit → ((dim i : ℕ) : ℝ) ≤ (B : ℝ) := by
    intro i hi
    exact_mod_cast hdimPrefix i (by simpa [crit] using hi)
  have hsuccPrefix :
      ∀ i : ℕ, i < crit →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    simpa [D, crit] using
      hasymp.scheduledSuccessor_prefix
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hsuccScheduled)
  have hcritPoly :
      (((lowerDeg crit + 1 : ℕ) : ℝ)) ≤
        A * (Real.log (baseline.inputSize : ℝ)) ^ p := by
    simpa [A, p, crit] using
      hqCrit hlargeCrit hzero (by simpa [crit] using hdimPrefixReal)
        (by simpa [D, crit] using hsuccPrefix)
  have hqHeight_pos : 0 < qHeight := by
    dsimp [qHeight]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog :=
      Real.log_le_log hqHeight_pos hlargeHeight
    simpa [qHeight] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hexp_pow_le_xpow :
      (Real.exp 1) ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hx_ge_exp : Real.exp 1 ≤ x := by
    exact
      (Real.rpow_le_rpow_iff (by positivity : 0 ≤ Real.exp 1)
        hasymp.log_inputSize_pos.le hasymp.beta_pos).mp hexp_pow_le_xpow
  have hx_ge_one : 1 ≤ x := by
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 := by
      exact
        (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1)).mp
          (by norm_num)
    exact hexp_one.trans hx_ge_exp
  let H : ℕ := paperCRSection47BinaryHeight (lowerDeg crit)
  have hheightReal :
      ((H : ℕ) : ℝ) ≤ heightCoeff * Real.log x + heightConst := by
    simpa [H, A, p, x, heightCoeff, heightConst] using
      paperCRSection47BinaryHeight_cast_le_affine_log_of_rpow_bound
        (s := lowerDeg crit) (A := A) (p := p) (x := x)
        (hasymp.criticalPolylogCoeff_pos (B : ℝ)) hx_ge_one hcritPoly
  have hcritBinary :
      lowerDeg (crit + 1) ≤ dim crit *
          paperCRSection47BinaryHeight (lowerDeg crit) := by
    have h :=
      hasymp.scheduledSuccessor_critical_binary
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hsuccScheduled)
    simpa [crit, Nat.mul_assoc] using h
  have hfinalLower :
      lowerDeg (crit + 1) ≤ B * H := by
    have hdimMul :
        dim crit * paperCRSection47BinaryHeight (lowerDeg crit) ≤
          B * paperCRSection47BinaryHeight (lowerDeg crit) :=
      Nat.mul_le_mul_right _ (by simpa [crit] using hcritDim)
    simpa [H] using hcritBinary.trans hdimMul
  have hdimReal :
      (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst) ^ B ≤
        (D.dim : ℝ) :=
    by simpa [D] using hqStop hlargeStop
  have hbaseReal :
      (((B * H + B : ℕ) : ℝ)) ≤
        stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst := by
    have hmul :
        ((B : ℝ) * (H : ℝ)) ≤
          (B : ℝ) * (heightCoeff * Real.log x + heightConst) := by
      exact mul_le_mul_of_nonneg_left hheightReal (by positivity)
    calc
      (((B * H + B : ℕ) : ℝ)) = (B : ℝ) * (H : ℝ) + (B : ℝ) := by
        norm_num [Nat.cast_add, Nat.cast_mul]
      _ ≤ (B : ℝ) * (heightCoeff * Real.log x + heightConst) + (B : ℝ) := by
        exact add_le_add hmul le_rfl
      _ = stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst := by
        simp [x, stopCoeff, stopConst, heightCoeff, heightConst, mul_add]
        ring
  have hnatBase_ge_one : (1 : ℝ) ≤ (((B * H + B : ℕ) : ℝ)) := by
    have hnat : 1 ≤ B * H + B := by
      omega
    exact_mod_cast hnat
  have hstopBase_ge_one :
      (1 : ℝ) ≤
        stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst :=
    hnatBase_ge_one.trans hbaseReal
  have hpowReal :
      (((B * H + B) ^ dim (crit + 1) : ℕ) : ℝ) ≤ (D.dim : ℝ) := by
    have hpow_base :
        (((B * H + B : ℕ) : ℝ)) ^ dim (crit + 1) ≤
          (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^ dim (crit + 1) :=
      pow_le_pow_left₀ (zero_le_one.trans hnatBase_ge_one) hbaseReal _
    have hpow_exp :
        (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^ dim (crit + 1) ≤
          (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^ B :=
      pow_le_pow_right₀ hstopBase_ge_one (by simpa [crit] using hfinalDim)
    simpa [Nat.cast_pow] using hpow_base.trans (hpow_exp.trans hdimReal)
  have hpowNat :
      (B * H + B) ^ dim (crit + 1) ≤ D.dim := by
    have hpowRealCast :
        (((B * H + B) ^ dim (crit + 1) : ℕ) : ℝ) ≤ (D.dim : ℝ) := hpowReal
    exact Nat.cast_le.mp hpowRealCast
  have hadd :
      lowerDeg (crit + 1) + dim (crit + 1) ≤ B * H + B :=
    Nat.add_le_add hfinalLower (by simpa [crit] using hfinalDim)
  exact (Extensions.linDim_le_pow_of_add_le hadd).trans (by simpa [D, H, crit] using hpowNat)

/-- Uniform §4.7 stopping theorem for the exact power-substitution
recurrence.

The constructor chooses the §4.6 base from the current lower degree and
the product-check dimension budget, then uses the exact Proposition 4.19 digit
height for that base.  The scheduled stopping theorem is still a
valid envelope: before the critical index the exact height is bounded by the
full dimension budget, and at the critical index the separately proved
binary-height threshold makes the exact base/height specialize to the final
base-`2` step. -/
theorem PaperCRLemma33AsymptoticRegime.exists_uniform_finalStoppingBinomial_threshold_of_powerDigitSequences
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℕ} (hB : 1 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B) →
        dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B →
        dim (paperCRSection47CriticalIndex hasymp.beta + 1) ≤ B →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) ≤
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        Extensions.linDim
            (lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1))
            (dim (paperCRSection47CriticalIndex hasymp.beta + 1)) ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  rcases
      hasymp.exists_uniform_finalStoppingBinomial_threshold_of_scheduledSequences
        (B := B) hB with
    ⟨qStop, hqStop⟩
  rcases
      hasymp.exists_uniform_criticalBinaryHeight_le_prodCheckDim
        (B := (B : ℝ)) (by positivity) with
    ⟨qBin, hqBin⟩
  refine ⟨max qStop qBin, ?_⟩
  intro hlarge lowerDeg dim hzero hdimPrefix hcritDim hfinalDim hsuccPower
  have hlargeStop : qStop ≤ (Fintype.card F : ℝ) :=
    (le_max_left qStop qBin).trans hlarge
  have hlargeBin : qBin ≤ (Fintype.card F : ℝ) :=
    (le_max_right qStop qBin).trans hlarge
  have hdimPrefixReal :
      ∀ i : ℕ, i < crit → ((dim i : ℕ) : ℝ) ≤ (B : ℝ) := by
    intro i hi
    exact_mod_cast hdimPrefix i (by simpa [crit] using hi)
  have hsuccPrefix :
      ∀ i : ℕ, i < crit →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    simpa [D, crit] using
      hasymp.powerDigitSuccessor_prefix
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hsuccPower)
  have hbinary :
      paperCRSection47BinaryHeight (lowerDeg crit) ≤ D.dim := by
    simpa [D, crit] using
      hqBin hlargeBin hzero (by simpa [crit] using hdimPrefixReal)
        (by simpa [D, crit] using hsuccPrefix)
  have hsuccScheduled :
      ∀ i : ℕ, i ≤ crit →
        lowerDeg (i + 1) ≤
          dim i *
            paperCRSection47ScheduledPowerHeight hasymp.beta D.dim i (lowerDeg i) *
            (paperCRSection47PowerBase (lowerDeg i)
              (paperCRSection47ScheduledPowerHeight hasymp.beta D.dim i
                (lowerDeg i)) - 1) := by
    intro i hi
    by_cases hlt : i < crit
    · have h :=
        paperCRSection47PowerDigitHeight_succ_le_dim_successor
          (lowerDeg := lowerDeg) (dim := dim) (i := i) (Ddim := D.dim)
          (by simpa [D] using hasymp.prodCheckDim_pos)
          (by simpa [D] using hsuccPower i hi)
      have hheight :
          paperCRSection47ScheduledPowerHeight hasymp.beta D.dim i (lowerDeg i) =
            D.dim := by
        exact
          paperCRSection47ScheduledPowerHeight_eq_dim_of_lt_critical
            (by simpa [D] using hasymp.prodCheckDim_pos)
            (by simpa [crit] using hlt)
      rw [hheight]
      exact h
    · have hi_eq : i = crit := by omega
      subst i
      have h :=
        hasymp.powerDigitSuccessor_critical_binary
          (lowerDeg := lowerDeg) (dim := dim)
          (by simpa [D, crit] using hbinary)
          (by simpa [D, crit] using hsuccPower)
      rw [paperCRSection47ScheduledPowerHeight_critical]
      rw [paperCRSection47PowerBase_binaryHeight_eq_two]
      simpa [crit, Nat.mul_assoc] using h
  exact
    hqStop hlargeStop hzero hdimPrefix
      (by simpa [crit] using hcritDim)
      (by simpa [crit] using hfinalDim)
      (by simpa [D, crit] using hsuccScheduled)

/-- Uniform §4.7 stopping theorem for a scheduled lower-degree recurrence.

This is the paper's stopping paragraph stripped of reader syntax.  If a
natural-indexed sequence starts at the product-check lower degree, follows the
scheduled §4.7 power-substitution recurrence through the critical index, and
has active dimensions bounded by a fixed constant `B`, then above a finite
field-size threshold the final base-`2` round has
`binom(s_*(R_{i₀+1}) + d_*(R_{i₀+1}), d_*(R_{i₀+1}))` inside the
product-check dimension budget. -/
theorem PaperCRLemma33AsymptoticRegime.exists_finalStoppingBinomial_threshold_of_scheduledSequences
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {lowerDeg dim : ℕ → ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hzero :
      lowerDeg 0 =
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (hdimPrefix :
      ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B)
    (hcritDim : dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B)
    (hfinalDim : dim (paperCRSection47CriticalIndex hasymp.beta + 1) ≤ B)
    (hsuccScheduled :
      ∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
        lowerDeg (i + 1) ≤
          dim i *
            paperCRSection47ScheduledPowerHeight hasymp.beta
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
              i (lowerDeg i) *
            (paperCRSection47PowerBase (lowerDeg i)
              (paperCRSection47ScheduledPowerHeight hasymp.beta
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
                i (lowerDeg i)) - 1)) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      Extensions.linDim
          (lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1))
          (dim (paperCRSection47CriticalIndex hasymp.beta + 1)) ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hB_real : 0 ≤ (B : ℝ) := by positivity
  have hdimPrefixReal :
      ∀ i : ℕ, i < crit → ((dim i : ℕ) : ℝ) ≤ (B : ℝ) := by
    intro i hi
    exact_mod_cast hdimPrefix i (by simpa [crit] using hi)
  have hsuccPrefix :
      ∀ i : ℕ, i < crit →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    simpa [D, crit] using
      hasymp.scheduledSuccessor_prefix
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hsuccScheduled)
  rcases
      hasymp.exists_powerLowerDeg_critical_polylog_bound
        (lowerDeg := lowerDeg) (dim := dim)
        (B := (B : ℝ)) hB_real
        (by simpa [D] using hzero)
        (by simpa [crit] using hdimPrefixReal)
        (by simpa [D, crit] using hsuccPrefix) with
    ⟨qCrit, hqCrit⟩
  let A : ℝ := hasymp.criticalPolylogCoeff (B : ℝ)
  let p : ℝ := 1 - hasymp.beta
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let heightCoeff : ℝ := p / Real.log 2
  let heightConst : ℝ := 1 + |Real.logb 2 A|
  let stopCoeff : ℝ := (B : ℝ) * heightCoeff
  let stopConst : ℝ := (B : ℝ) * heightConst + (B : ℝ)
  have hlog2_pos : 0 < Real.log 2 :=
    Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hp_nonneg : 0 ≤ p := by
    dsimp [p]
    linarith [hasymp.beta_lt_one]
  have hheightCoeff_nonneg : 0 ≤ heightCoeff := by
    dsimp [heightCoeff]
    exact div_nonneg hp_nonneg hlog2_pos.le
  have hheightConst_nonneg : 0 ≤ heightConst := by
    dsimp [heightConst]
    positivity
  have hstopCoeff_nonneg : 0 ≤ stopCoeff := by
    dsimp [stopCoeff]
    positivity
  have hstopConst_nonneg : 0 ≤ stopConst := by
    dsimp [stopConst]
    positivity
  rcases hasymp.exists_affine_logLogInput_rpow_pow_le_prodCheckDim_threshold
      stopCoeff stopConst 1 B hstopCoeff_nonneg hstopConst_nonneg
      (by norm_num : (0 : ℝ) ≤ 1) with
    ⟨qStop, hqStop⟩
  let qHeight : ℝ :=
    Real.exp (hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta)
  refine ⟨max qCrit (max qStop qHeight), ?_⟩
  intro hlarge
  have hlargeCrit : qCrit ≤ (Fintype.card F : ℝ) :=
    (le_max_left qCrit (max qStop qHeight)).trans hlarge
  have hlargeStop : qStop ≤ (Fintype.card F : ℝ) :=
    ((le_max_left qStop qHeight).trans
      (le_max_right qCrit (max qStop qHeight))).trans hlarge
  have hlargeHeight : qHeight ≤ (Fintype.card F : ℝ) :=
    ((le_max_right qStop qHeight).trans
      (le_max_right qCrit (max qStop qHeight))).trans hlarge
  have hcritPoly :
      (((lowerDeg crit + 1 : ℕ) : ℝ)) ≤
        A * (Real.log (baseline.inputSize : ℝ)) ^ p := by
    simpa [A, p, crit] using hqCrit hlargeCrit
  have hqHeight_pos : 0 < qHeight := by
    dsimp [qHeight]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog :=
      Real.log_le_log hqHeight_pos hlargeHeight
    simpa [qHeight] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hexp_pow_le_xpow :
      (Real.exp 1) ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hx_ge_exp : Real.exp 1 ≤ x := by
    exact
      (Real.rpow_le_rpow_iff (by positivity : 0 ≤ Real.exp 1)
        hasymp.log_inputSize_pos.le hasymp.beta_pos).mp hexp_pow_le_xpow
  have hx_ge_one : 1 ≤ x := by
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 := by
      exact
        (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1)).mp
          (by norm_num)
    exact hexp_one.trans hx_ge_exp
  let H : ℕ := paperCRSection47BinaryHeight (lowerDeg crit)
  have hheightReal :
      ((H : ℕ) : ℝ) ≤ heightCoeff * Real.log x + heightConst := by
    simpa [H, A, p, x, heightCoeff, heightConst] using
      paperCRSection47BinaryHeight_cast_le_affine_log_of_rpow_bound
        (s := lowerDeg crit) (A := A) (p := p) (x := x)
        (hasymp.criticalPolylogCoeff_pos (B : ℝ)) hx_ge_one hcritPoly
  have hcritBinary :
      lowerDeg (crit + 1) ≤ dim crit *
          paperCRSection47BinaryHeight (lowerDeg crit) := by
    have h :=
      hasymp.scheduledSuccessor_critical_binary
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hsuccScheduled)
    simpa [crit, Nat.mul_assoc] using h
  have hfinalLower :
      lowerDeg (crit + 1) ≤ B * H := by
    have hdimMul :
        dim crit * paperCRSection47BinaryHeight (lowerDeg crit) ≤
          B * paperCRSection47BinaryHeight (lowerDeg crit) :=
      Nat.mul_le_mul_right _ (by simpa [crit] using hcritDim)
    simpa [H] using hcritBinary.trans hdimMul
  have hdimReal :
      (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst) ^ B ≤
        (D.dim : ℝ) :=
    by simpa [D] using hqStop hlargeStop
  have hbaseReal :
      (((B * H + B : ℕ) : ℝ)) ≤
        stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst := by
    have hmul :
        ((B : ℝ) * (H : ℝ)) ≤
          (B : ℝ) * (heightCoeff * Real.log x + heightConst) := by
      exact mul_le_mul_of_nonneg_left hheightReal (by positivity)
    calc
      (((B * H + B : ℕ) : ℝ)) = (B : ℝ) * (H : ℝ) + (B : ℝ) := by
        norm_num [Nat.cast_add, Nat.cast_mul]
      _ ≤ (B : ℝ) * (heightCoeff * Real.log x + heightConst) + (B : ℝ) := by
        exact add_le_add hmul le_rfl
      _ = stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst := by
        simp [x, stopCoeff, stopConst, heightCoeff, heightConst, mul_add]
        ring
  have hnatBase_ge_one : (1 : ℝ) ≤ (((B * H + B : ℕ) : ℝ)) := by
    have hnat : 1 ≤ B * H + B := by
      omega
    exact_mod_cast hnat
  have hstopBase_ge_one :
      (1 : ℝ) ≤
        stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst :=
    hnatBase_ge_one.trans hbaseReal
  have hpowReal :
      (((B * H + B) ^ dim (crit + 1) : ℕ) : ℝ) ≤ (D.dim : ℝ) := by
    have hpow_base :
        (((B * H + B : ℕ) : ℝ)) ^ dim (crit + 1) ≤
          (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^ dim (crit + 1) :=
      pow_le_pow_left₀ (zero_le_one.trans hnatBase_ge_one) hbaseReal _
    have hpow_exp :
        (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^ dim (crit + 1) ≤
          (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^ B :=
      pow_le_pow_right₀ hstopBase_ge_one (by simpa [crit] using hfinalDim)
    simpa [Nat.cast_pow] using hpow_base.trans (hpow_exp.trans hdimReal)
  have hpowNat :
      (B * H + B) ^ dim (crit + 1) ≤ D.dim := by
    have hpowRealCast :
        (((B * H + B) ^ dim (crit + 1) : ℕ) : ℝ) ≤ (D.dim : ℝ) := hpowReal
    exact Nat.cast_le.mp hpowRealCast
  have hadd :
      lowerDeg (crit + 1) + dim (crit + 1) ≤ B * H + B :=
    Nat.add_le_add hfinalLower (by simpa [crit] using hfinalDim)
  exact (Extensions.linDim_le_pow_of_add_le hadd).trans (by simpa [D, H, crit] using hpowNat)

theorem paperCRSection47PowerBase_pow_ge_two {s t : ℕ} (ht : 0 < t) :
    2 ≤ paperCRSection47PowerBase s t ^ t := by
  exact
    (paperCRSection47PowerBase_ge_two s t).trans
      (le_self_pow₀ (by
        have htwo := paperCRSection47PowerBase_ge_two s t
        omega) ht.ne')

/-- A natural-number form of the §4.7 degree-gap check.  Later recurrence
proofs may prove the multiplied inequality; this packages it into the exact
`hgap` input expected by the power-substitution extension. -/
theorem paperCRSection47Gap_of_mul_le
    {d t b r : ℕ} (hb : 2 ≤ b)
    (h : d * t * (b - 1) * b ^ (t - 1) ≤ r) :
    d * t * (b - 1) ≤ r / b ^ (t - 1) := by
  have hb_pos : 0 < b := by omega
  have hden : 0 < b ^ (t - 1) := Nat.pow_pos (n := t - 1) hb_pos
  exact (Nat.le_div_iff_mul_le hden).2 (by simpa [mul_assoc] using h)

/-- A ratio-consumption form of the §4.7 degree-gap check.

The paper bounds the transition loss by `O(t_i b_i)`.  This lemma isolates
the exact finite arithmetic behind that step: once the current active
upper-degree dominates `d_i t_i b_i^{t_i}`, Proposition 4.19's gap condition
`d_i t_i (b_i-1) ≤ r_i / b_i^{t_i-1}` follows. -/
theorem paperCRSection47Gap_of_base_pow_mul_le
    {d t b r : ℕ} (ht : 0 < t) (hb : 2 ≤ b)
    (h : d * t * b ^ t ≤ r) :
    d * t * (b - 1) ≤ r / b ^ (t - 1) := by
  apply paperCRSection47Gap_of_mul_le hb
  have hfactor : (b - 1) * b ^ (t - 1) ≤ b ^ t := by
    calc
      (b - 1) * b ^ (t - 1) ≤ b * b ^ (t - 1) :=
        Nat.mul_le_mul_right (b ^ (t - 1)) (Nat.sub_le b 1)
      _ = b ^ (t - 1) * b := by rw [Nat.mul_comm]
      _ = b ^ t := by
        have ht_eq : t - 1 + 1 = t := by
          omega
        rw [← pow_succ, ht_eq]
  calc
    d * t * (b - 1) * b ^ (t - 1)
        = d * t * ((b - 1) * b ^ (t - 1)) := by ring
    _ ≤ d * t * b ^ t := by
      exact Nat.mul_le_mul_left (d * t) hfactor
    _ ≤ r := h

/-- Proposition 4.19 gap check with the formal rounded §4.7 base.

The paper suppresses the `ceil` and `max 2` in `b = (s+1)^(1/t)`.  The
proved rounding estimate `b^t ≤ 3^t(s+1)` gives this exact finite replacement:
if the upper degree dominates `d*t*3^t*(s+1)`, then the rounded base
satisfies the power-substitution gap input. -/
theorem paperCRSection47Gap_of_three_pow_succ_mul_le
    {d t s r : ℕ} (ht : 0 < t)
    (h : d * t * (3 ^ t * (s + 1)) ≤ r) :
    d * t * (paperCRSection47PowerBase s t - 1) ≤
      r / paperCRSection47PowerBase s t ^ (t - 1) := by
  apply paperCRSection47Gap_of_base_pow_mul_le
    ht (paperCRSection47PowerBase_ge_two s t)
  have hbase :
      paperCRSection47PowerBase s t ^ t ≤ 3 ^ t * (s + 1) :=
    paperCRSection47PowerBase_pow_le_three_pow_mul_succ ht
  exact (Nat.mul_le_mul_left (d * t) hbase).trans h

/-- Converse form of `paperCRSection47Gap_of_mul_le`, useful when a later
round wants the multiplied recurrence inequality back. -/
theorem paperCRSection47Mul_le_of_gap
    {d t b r : ℕ} (hb : 2 ≤ b)
    (h : d * t * (b - 1) ≤ r / b ^ (t - 1)) :
    d * t * (b - 1) * b ^ (t - 1) ≤ r := by
  have hb_pos : 0 < b := by omega
  have hden : 0 < b ^ (t - 1) := Nat.pow_pos (n := t - 1) hb_pos
  exact (Nat.le_div_iff_mul_le hden).1 h

/-- Cumulative-denominator form of the §4.7 Proposition 4.19 gap check.

The paper says that each transition consumes the lower/upper gap by a factor
`O(t_i b_i)`.  Formally, after previous upper degrees have been divided by
the denominators `denom 0, ..., denom (i-1)`, it suffices to prove the current
multiplied degree loss together with those previous denominators is bounded by
the initial upper-degree window. -/
theorem paperCRSection47Gap_of_cumulative_mul_le_initial
    {upper denom : ℕ → ℕ} {N U d t b i : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j)
    (hdenom_pos : ∀ j : ℕ, j < N → 0 < denom j)
    (hi : i < N) (hb : 2 ≤ b)
    (h :
      (d * t * (b - 1) * b ^ (t - 1)) *
          (∏ j ∈ Finset.range i, denom j) ≤ U) :
    d * t * (b - 1) ≤ upper i / b ^ (t - 1) := by
  apply paperCRSection47Gap_of_mul_le hb
  exact
    nat_sequence_le_of_mul_denoms_le_initial hzero hsucc hdenom_pos
      i (by omega) (d * t * (b - 1) * b ^ (t - 1)) h

/-- Ratio-loss form of the cumulative §4.7 degree-gap check.

The paper bounds the lower/upper-degree ratio consumption by replacing the
upper-degree denominator `b_i^(t_i-1)` with a round-specific loss
factor.  This lemma isolates the exact finite arithmetic: if that denominator
is at most `loss`, and the cumulative previous denominators times
`d_i t_i (b_i-1) loss` fit under the initial upper-degree window, then the
Proposition 4.19 degree-gap hypothesis follows for round `i`. -/
theorem paperCRSection47Gap_of_cumulative_loss_le_initial
    {upper denom : ℕ → ℕ} {N U d t b loss i : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j)
    (hdenom_pos : ∀ j : ℕ, j < N → 0 < denom j)
    (hi : i < N) (hb : 2 ≤ b)
    (hpow : b ^ (t - 1) ≤ loss)
    (h :
      (d * t * (b - 1) * loss) *
          (∏ j ∈ Finset.range i, denom j) ≤ U) :
    d * t * (b - 1) ≤ upper i / b ^ (t - 1) := by
  apply paperCRSection47Gap_of_cumulative_mul_le_initial
    hzero hsucc hdenom_pos hi hb
  have hfactor :
      d * t * (b - 1) * b ^ (t - 1) ≤
        d * t * (b - 1) * loss := by
    exact Nat.mul_le_mul_left (d * t * (b - 1)) hpow
  exact (Nat.mul_le_mul_right _ hfactor).trans h

/-- Cumulative gap check with the exact Proposition 4.19 digit height.

This is the finite version of the paper's lower/upper-ratio paragraph:
when `t` is the exact number of base-`b` digits needed for the current lower
degree, the upper-degree denominator `b^(t-1)` is bounded by `s+1`.  Therefore
the current round consumes the previous gap by the natural factor
`d * t * (b-1) * (s+1)`, matching the paper's `O(t_i b_i)` calculation and
avoiding the `3^D` ceiling loss of the coarse `t = D` schedule. -/
theorem paperCRSection47Gap_of_cumulative_digitHeight_loss_le_initial
    {upper denom : ℕ → ℕ} {N U d b s i : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j)
    (hdenom_pos : ∀ j : ℕ, j < N → 0 < denom j)
    (hi : i < N) (hb : 2 ≤ b)
    (h :
      (d * paperCRSection47DigitHeight b s * (b - 1) * (s + 1)) *
          (∏ j ∈ Finset.range i, denom j) ≤ U) :
    d * paperCRSection47DigitHeight b s * (b - 1) ≤
      upper i / b ^ (paperCRSection47DigitHeight b s - 1) := by
  apply paperCRSection47Gap_of_cumulative_loss_le_initial
    hzero hsucc hdenom_pos hi hb
  · exact paperCRSection47DigitHeight_pow_pred_le_succ
      (lt_of_lt_of_le (by norm_num : 1 < 2) hb)
  · exact h

/-- Cumulative gap check for the §4.6 base chosen from the product-check
dimension budget, using the exact Proposition 4.19 height associated with that
base. -/
theorem paperCRSection47Gap_of_cumulative_powerDigitHeight_loss_le_initial
    {upper denom : ℕ → ℕ} {N U d s Ddim i : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j)
    (hdenom_pos : ∀ j : ℕ, j < N → 0 < denom j)
    (hi : i < N)
    (h :
      (d * paperCRSection47PowerDigitHeight s Ddim *
            (paperCRSection47PowerBaseForDim s Ddim - 1) * (s + 1)) *
          (∏ j ∈ Finset.range i, denom j) ≤ U) :
    d * paperCRSection47PowerDigitHeight s Ddim *
        (paperCRSection47PowerBaseForDim s Ddim - 1) ≤
      upper i /
        paperCRSection47PowerBaseForDim s Ddim ^
          (paperCRSection47PowerDigitHeight s Ddim - 1) := by
  exact
    paperCRSection47Gap_of_cumulative_digitHeight_loss_le_initial
      hzero hsucc hdenom_pos hi
      (paperCRSection47PowerBaseForDim_ge_two s Ddim)
      h

/-- Cumulative rounded-base gap check for the §4.7 recurrence.

This is the finite version of the paper's rounded
calculation.  Previous rounds may already have divided the active upper degree
by their denominators; if the original upper-degree window covers the current
rounded loss `d_i t_i 3^{t_i}(s_i+1)` times those previous denominators, then
the exact Proposition 4.19 gap for the formal base
`max 2 ceil((s_i+1)^(1/t_i))` follows. -/
theorem paperCRSection47Gap_of_cumulative_three_pow_succ_le_initial
    {upper denom : ℕ → ℕ} {N U d t s i : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j)
    (hdenom_pos : ∀ j : ℕ, j < N → 0 < denom j)
    (hi : i < N) (ht : 0 < t)
    (h :
      (d * t * (3 ^ t * (s + 1))) *
          (∏ j ∈ Finset.range i, denom j) ≤ U) :
    d * t * (paperCRSection47PowerBase s t - 1) ≤
      upper i / paperCRSection47PowerBase s t ^ (t - 1) := by
  apply paperCRSection47Gap_of_cumulative_mul_le_initial
    hzero hsucc hdenom_pos hi (paperCRSection47PowerBase_ge_two s t)
  have hbase :
      paperCRSection47PowerBase s t ^ t ≤ 3 ^ t * (s + 1) :=
    paperCRSection47PowerBase_pow_le_three_pow_mul_succ ht
  have hfactor :
      d * t * (paperCRSection47PowerBase s t - 1) *
          paperCRSection47PowerBase s t ^ (t - 1) ≤
        d * t * (3 ^ t * (s + 1)) := by
    let b : ℕ := paperCRSection47PowerBase s t
    have hb_sub :
        (b - 1) * b ^ (t - 1) ≤ b ^ t := by
      calc
        (b - 1) * b ^ (t - 1) ≤ b * b ^ (t - 1) :=
          Nat.mul_le_mul_right (b ^ (t - 1)) (Nat.sub_le b 1)
        _ = b ^ (t - 1) * b := by rw [Nat.mul_comm]
        _ = b ^ t := by
          have ht_eq : t - 1 + 1 = t := by omega
          rw [← pow_succ, ht_eq]
    calc
      d * t * (paperCRSection47PowerBase s t - 1) *
          paperCRSection47PowerBase s t ^ (t - 1)
          = d * t *
              ((b - 1) * b ^ (t - 1)) := by
            simp [b, mul_assoc]
      _ ≤ d * t * b ^ t := Nat.mul_le_mul_left (d * t) hb_sub
      _ ≤ d * t * (3 ^ t * (s + 1)) := by
        simpa [b] using Nat.mul_le_mul_left (d * t) hbase
  exact (Nat.mul_le_mul_right _ hfactor).trans h

/-- Uniform §4.7 gap checks from the asymptotic degree margin.

Once the concrete cumulative transition loss for every stored power round is
bounded by a polylogarithmic factor times a sub-`β` exponential factor times
the initial lower-degree window, the paper's initial lower/upper separation
implies all Proposition 4.19 `powerGap` inequalities.  To apply it, the recursive
constructor proves the displayed cumulative-loss envelope for the scheduled `b_i,t_i`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_gaps_of_polylog_subexp_cumulative_losses
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {N : ℕ} {A B p η : ℝ} (hη : η < hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {upper denom dim height base : ℕ → ℕ},
        upper 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        (∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j) →
        (∀ j : ℕ, j < N → 0 < denom j) →
        (∀ i : ℕ, i < N → 2 ≤ base i) →
        (∀ i : ℕ, i < N →
          (((dim i * height i * (base i - 1) * base i ^ (height i - 1)) *
              (∏ j ∈ Finset.range i, denom j) : ℕ) : ℝ) ≤
            A * (Real.log (baseline.inputSize : ℝ)) ^ p *
              Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ)) →
        ∀ i : ℕ, i < N →
          dim i * height i * (base i - 1) ≤
            upper i / base i ^ (height i - 1) := by
  rcases hasymp.exists_nat_le_upperDeg_threshold_of_polylog_subexp
      (A := A) (B := B) (p := p) (η := η) hη with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge upper denom dim height base hzero hsucc hdenom_pos hbase hloss i hi
  let M : ℕ :=
    (dim i * height i * (base i - 1) * base i ^ (height i - 1)) *
      (∏ j ∈ Finset.range i, denom j)
  have hM :
      M ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
    exact hq₀ hlarge M (by simpa [M] using hloss i hi)
  exact
    paperCRSection47Gap_of_cumulative_mul_le_initial
      hzero hsucc hdenom_pos hi (hbase i hi) (by simpa [M] using hM)

/-- Uniform §4.7 ratio-loss gap checks.

This is the companion, matching the paper's ratio paragraph, of
`exists_gaps_of_polylog_subexp_cumulative_losses`.  Instead of requiring the
raw denominator `b_i^(t_i-1)` in the cumulative loss, it accepts a
round-specific bound `loss_i` for that denominator.  This is the finite form
needed to formalize the ratio paragraph
`s_*(R_{i+1})/r_*(R_{i+1}) = O((s_*(R_i)/r_*(R_i)) t_i b_i)` with the
ceilings and the final binary round made explicit. -/
theorem PaperCRLemma33AsymptoticRegime.exists_gaps_of_polylog_subexp_cumulative_ratio_losses
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {N : ℕ} {A B p η : ℝ} (hη : η < hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {upper denom dim height base loss : ℕ → ℕ},
        upper 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        (∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j) →
        (∀ j : ℕ, j < N → 0 < denom j) →
        (∀ i : ℕ, i < N → 2 ≤ base i) →
        (∀ i : ℕ, i < N → base i ^ (height i - 1) ≤ loss i) →
        (∀ i : ℕ, i < N →
          (((dim i * height i * (base i - 1) * loss i) *
              (∏ j ∈ Finset.range i, denom j) : ℕ) : ℝ) ≤
            A * (Real.log (baseline.inputSize : ℝ)) ^ p *
              Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ)) →
        ∀ i : ℕ, i < N →
          dim i * height i * (base i - 1) ≤
            upper i / base i ^ (height i - 1) := by
  rcases hasymp.exists_nat_le_upperDeg_threshold_of_polylog_subexp
      (A := A) (B := B) (p := p) (η := η) hη with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge upper denom dim height base loss hzero hsucc hdenom_pos hbase hpow hloss i hi
  let M : ℕ :=
    (dim i * height i * (base i - 1) * loss i) *
      (∏ j ∈ Finset.range i, denom j)
  have hM :
      M ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
    exact hq₀ hlarge M (by simpa [M] using hloss i hi)
  exact
    paperCRSection47Gap_of_cumulative_loss_le_initial
      hzero hsucc hdenom_pos hi (hbase i hi) (hpow i hi)
      (by simpa [M] using hM)

/-- Uniform §4.7 exact power-digit gap checks.

This is the specialization of the ratio-loss theorem for the
§4.6 base choice.  With the exact Proposition 4.19 digit height,
`b_i^(t_i-1) ≤ s_i+1`, so the cumulative lower/upper-degree loss is the
natural paper factor
`d_i * t_i * (b_i-1) * (s_i+1)` times the previous upper-degree denominators.
Above the finite threshold extracted from the Lemma 3.3 asymptotic regime, that
loss implies every per-round Proposition 4.19 `powerGap` inequality. -/
theorem PaperCRLemma33AsymptoticRegime.exists_gaps_of_polylog_subexp_cumulative_powerDigit_losses
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {N : ℕ} {A B p η : ℝ} (hη : η < hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {upper denom dim lowerDeg : ℕ → ℕ},
        upper 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        (∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j) →
        (∀ j : ℕ, j < N → 0 < denom j) →
        (∀ i : ℕ, i < N →
          (((dim i *
                  paperCRSection47PowerDigitHeight (lowerDeg i)
                    ((prodCheckDomain F baseline.Ψ.d
                      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
                  (paperCRSection47PowerBaseForDim (lowerDeg i)
                    ((prodCheckDomain F baseline.Ψ.d
                      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1) *
                (lowerDeg i + 1)) *
              (∏ j ∈ Finset.range i, denom j) : ℕ) : ℝ) ≤
            A * (Real.log (baseline.inputSize : ℝ)) ^ p *
              Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ)) →
        ∀ i : ℕ, i < N →
          dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1) ≤
            upper i /
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
                (paperCRSection47PowerDigitHeight (lowerDeg i)
                  ((prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  rcases hasymp.exists_gaps_of_polylog_subexp_cumulative_ratio_losses
      (N := N) (A := A) (B := B) (p := p) (η := η) hη with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge upper denom dim lowerDeg hzero hsucc hdenom_pos hloss i hi
  let height : ℕ → ℕ :=
    fun i => paperCRSection47PowerDigitHeight (lowerDeg i) D.dim
  let base : ℕ → ℕ :=
    fun i => paperCRSection47PowerBaseForDim (lowerDeg i) D.dim
  let loss : ℕ → ℕ := fun i => lowerDeg i + 1
  have hbase : ∀ i : ℕ, i < N → 2 ≤ base i := by
    intro i _
    simp [base, paperCRSection47PowerBaseForDim_ge_two]
  have hpow : ∀ i : ℕ, i < N → base i ^ (height i - 1) ≤ loss i := by
    intro i _
    simp [height, base, loss,
      paperCRSection47PowerDigitHeight_pow_pred_le_succ]
  have hloss' :
      ∀ i : ℕ, i < N →
        (((dim i * height i * (base i - 1) * loss i) *
            (∏ j ∈ Finset.range i, denom j) : ℕ) : ℝ) ≤
          A * (Real.log (baseline.inputSize : ℝ)) ^ p *
            Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
            (D.lowerDeg : ℝ) := by
    intro i hi
    simpa [height, base, loss, D, mul_assoc] using hloss i hi
  have hgap :
      dim i * height i * (base i - 1) ≤
        upper i / base i ^ (height i - 1) :=
    hq₀ hlarge hzero hsucc hdenom_pos hbase hpow hloss' i hi
  simpa [height, base, D] using hgap

/-- Uniform §4.7 gap checks from the exact lower-product envelope.

This is the finite theorem used after the paper's ratio computation has been
made explicit.  If the recursive lower-degree sequence satisfies the exact
§4.6 power-substitution recurrence, and if the product of the already-produced
lower-degree windows is bounded by a polylogarithmic times sub-`β`
factor times the initial product-check lower degree, then every stored
Proposition 4.19 `powerGap` check follows.

To apply it, the recursive constructor proves the paper's finite-product envelope: after
factoring out `s_0`, all later lower-degree factors have exponent at most `β-(1-β)` (or are
polylogarithmic), so their constant-length product is still sub-`β`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_gaps_of_polylog_subexp_lowerProductEnvelope
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {N : ℕ} {A B p η : ℝ} (hη : η < hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {upper denom dim lowerDeg : ℕ → ℕ},
        upper 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        (∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j) →
        (∀ j : ℕ, j < N →
          denom j =
            paperCRSection47PowerBaseForDim (lowerDeg j)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
              (paperCRSection47PowerDigitHeight (lowerDeg j)
                  ((prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) →
        (∀ i : ℕ, i < N →
          lowerDeg (i + 1) =
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) →
        (∀ i : ℕ, i < N →
          (((lowerDeg (i + 1) *
                (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
            A * (Real.log (baseline.inputSize : ℝ)) ^ p *
              Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ)) →
        ∀ i : ℕ, i < N →
          dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1) ≤
            upper i /
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
                (paperCRSection47PowerDigitHeight (lowerDeg i)
                  ((prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  rcases hasymp.exists_gaps_of_polylog_subexp_cumulative_powerDigit_losses
      (N := N) (A := A) (B := B) (p := p) (η := η) hη with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge upper denom dim lowerDeg hzero hupper hdenom hlower hproduct
    i hi
  have hdenom_pos :
      ∀ j : ℕ, j < N → 0 < denom j := by
    intro j hj
    rw [hdenom j hj]
    exact Nat.pow_pos
      (lt_of_lt_of_le (by norm_num : 0 < 2)
        (paperCRSection47PowerBaseForDim_ge_two (lowerDeg j) D.dim))
  have hloss :
      ∀ i : ℕ, i < N →
        (((dim i *
                paperCRSection47PowerDigitHeight (lowerDeg i) D.dim *
                (paperCRSection47PowerBaseForDim (lowerDeg i) D.dim - 1) *
              (lowerDeg i + 1)) *
            (∏ j ∈ Finset.range i, denom j) : ℕ) : ℝ) ≤
          A * (Real.log (baseline.inputSize : ℝ)) ^ p *
            Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
            (D.lowerDeg : ℝ) := by
    intro i hi
    have hfinite :
        ((dim i *
                paperCRSection47PowerDigitHeight (lowerDeg i) D.dim *
                (paperCRSection47PowerBaseForDim (lowerDeg i) D.dim - 1)) *
              (lowerDeg i + 1)) *
            (∏ j ∈ Finset.range i, denom j) ≤
          lowerDeg (i + 1) *
            (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) := by
      exact
        paperCRSection47_cumulative_powerDigit_loss_le_lower_product_of_recurrence
          (lowerDeg := lowerDeg) (dim := dim) (denom := denom)
          (Ddim := D.dim) (i := i)
          (by simpa [D] using hlower i hi)
          (fun j hj => by simpa [D] using hdenom j (hj.trans hi))
    have hcast :
        (((dim i *
                paperCRSection47PowerDigitHeight (lowerDeg i) D.dim *
                (paperCRSection47PowerBaseForDim (lowerDeg i) D.dim - 1) *
              (lowerDeg i + 1)) *
            (∏ j ∈ Finset.range i, denom j) : ℕ) : ℝ) ≤
          ((lowerDeg (i + 1) *
              (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hfinite
    exact hcast.trans (by simpa [D] using hproduct i hi)
  simpa [D] using
    hq₀ hlarge hzero hupper hdenom_pos hloss i hi

/-- Uniform §4.7 rounded-base gap checks.

This is the finite form of the informal substitution
`b_i^{t_i} = Θ(s_i+1)` in the lower/upper gap paragraph.  The formal rounded
base only satisfies `b_i^{t_i} ≤ 3^{t_i}(s_i+1)`, so the recurrence constructor
must prove the displayed cumulative natural loss with that extra `3^{t_i}`
factor.  Once it does, the exact Proposition 4.19 `powerGap` inequality follows
for every stored power-substitution round. -/
theorem PaperCRLemma33AsymptoticRegime.exists_gaps_of_polylog_subexp_cumulative_three_pow_succ
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {N : ℕ} {A B p η : ℝ} (hη : η < hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {upper denom dim height lowerDeg : ℕ → ℕ},
        upper 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        (∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j) →
        (∀ j : ℕ, j < N → 0 < denom j) →
        (∀ i : ℕ, i < N → 0 < height i) →
        (∀ i : ℕ, i < N →
          (((dim i * height i * (3 ^ height i * (lowerDeg i + 1))) *
              (∏ j ∈ Finset.range i, denom j) : ℕ) : ℝ) ≤
            A * (Real.log (baseline.inputSize : ℝ)) ^ p *
              Real.exp (B * (Real.log (baseline.inputSize : ℝ)) ^ η) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ)) →
        ∀ i : ℕ, i < N →
          dim i * height i *
              (paperCRSection47PowerBase (lowerDeg i) (height i) - 1) ≤
            upper i /
              paperCRSection47PowerBase (lowerDeg i) (height i) ^
                (height i - 1) := by
  rcases hasymp.exists_nat_le_upperDeg_threshold_of_polylog_subexp
      (A := A) (B := B) (p := p) (η := η) hη with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge upper denom dim height lowerDeg hzero hsucc hdenom_pos
    hheight_pos hloss i hi
  let M : ℕ :=
    (dim i * height i * (3 ^ height i * (lowerDeg i + 1))) *
      (∏ j ∈ Finset.range i, denom j)
  have hM :
      M ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
    exact hq₀ hlarge M (by simpa [M] using hloss i hi)
  exact
    paperCRSection47Gap_of_cumulative_three_pow_succ_le_initial
      hzero hsucc hdenom_pos hi (hheight_pos i hi)
      (by simpa [M] using hM)

/-- The product-check lower degree is nonzero under the field-size condition
used by Claim 3.4. -/
theorem prodCheckDomain_lowerDeg_ge_one
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    1 ≤ (prodCheckDomain F d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg := by
  dsimp [prodCheckDomain]
  have hx_one :
      (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) := by
    linarith
  have hceil :
      (1 : ℝ) ≤
        (⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ : ℝ) :=
    hx_one.trans (Nat.le_ceil _)
  exact_mod_cast hceil

/-- Late §4.7 lower-product bounds from the paper's asymptotic regime.

This theorem supplies the two cumulative-product estimates after the
positive-prefix Equation (4.24) phase.  Given the prefix product through
`i₀-1`, the asymptotic regime proves:

* the critical lower degree `s_*(R_{i₀})` is `O(log^{1-β} n)`;
* the final base-`2` successor `s_*(R_{i₀+1})` is at most a constant times
  the product-check dimension, hence also `O(log^{1-β} n)`.

The finite critical-index product lemma then gives the pre-critical and final
cumulative lower-product envelopes used by the Proposition 4.19 gap
checks. -/
theorem PaperCRLemma33AsymptoticRegime.exists_critical_late_lower_products_from_prefix
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℕ} (hB : 1 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ} {P : ℝ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B) →
        dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta → 0 < dim i) →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) =
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta - 1) *
            (∏ j ∈ Finset.range (paperCRSection47CriticalIndex hasymp.beta - 1),
              (lowerDeg j + 1)) : ℕ) : ℝ)) ≤ P →
        (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta) *
            (∏ j ∈ Finset.range (paperCRSection47CriticalIndex hasymp.beta),
              (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
            2 *
              (hasymp.criticalPolylogCoeff (B : ℝ) *
                (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta)) *
              P ∧
          (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) *
            (∏ j ∈ Finset.range (paperCRSection47CriticalIndex hasymp.beta + 1),
              (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
            4 *
              ((B : ℝ) * hasymp.dimUpperConst *
                (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta)) *
              (hasymp.criticalPolylogCoeff (B : ℝ) *
                (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta)) *
              P := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  rcases hasymp.exists_uniform_powerLowerDeg_critical_polylog_bound
      (B := (B : ℝ)) (by positivity) with
    ⟨qCrit, hqCrit⟩
  rcases hasymp.exists_uniform_criticalBinaryHeight_le_prodCheckDim
      (B := (B : ℝ)) (by positivity) with
    ⟨qBin, hqBin⟩
  refine ⟨max qCrit qBin, ?_⟩
  intro hlarge lowerDeg dim P hzero hdimPrefix hdimCrit hdimPos hsucc hprefix
  have hlargeCrit : qCrit ≤ (Fintype.card F : ℝ) :=
    (le_max_left qCrit qBin).trans hlarge
  have hlargeBin : qBin ≤ (Fintype.card F : ℝ) :=
    (le_max_right qCrit qBin).trans hlarge
  have hcrit_pos : 0 < crit := by
    simpa [crit] using
      paperCRSection47CriticalIndex_pos hasymp.beta_pos hasymp.beta_lt_one
  have hsuccLe :
      ∀ i : ℕ, i ≤ crit →
        lowerDeg (i + 1) ≤
          dim i *
            paperCRSection47PowerDigitHeight (lowerDeg i) D.dim *
            (paperCRSection47PowerBaseForDim (lowerDeg i) D.dim - 1) := by
    intro i hi
    exact le_of_eq (by simpa [D, crit] using hsucc i (by simpa [crit] using hi))
  have hsuccPrefix :
      ∀ i : ℕ, i < crit →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    simpa [D, crit] using
      hasymp.powerDigitSuccessor_prefix
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hsuccLe)
  have hdimPrefixReal :
      ∀ i : ℕ, i < crit → ((dim i : ℕ) : ℝ) ≤ (B : ℝ) := by
    intro i hi
    exact_mod_cast hdimPrefix i (by simpa [crit] using hi)
  have hcritPlus :
      (((lowerDeg crit + 1 : ℕ) : ℝ)) ≤
        hasymp.criticalPolylogCoeff (B : ℝ) *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
    simpa [D, crit] using
      hqCrit hlargeCrit hzero hdimPrefixReal
        (by simpa [D, crit] using hsuccPrefix)
  have hcritBound :
      (((lowerDeg crit : ℕ) : ℝ)) ≤
        hasymp.criticalPolylogCoeff (B : ℝ) *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
    have hle : ((lowerDeg crit : ℕ) : ℝ) ≤ ((lowerDeg crit + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (lowerDeg crit)
    exact hle.trans hcritPlus
  have hbinary :
      paperCRSection47BinaryHeight (lowerDeg crit) ≤ D.dim := by
    simpa [D, crit] using
      hqBin hlargeBin hzero hdimPrefixReal
        (by simpa [D, crit] using hsuccPrefix)
  have hsuccBinary :
      lowerDeg (crit + 1) ≤
        dim crit * paperCRSection47BinaryHeight (lowerDeg crit) * (2 - 1) := by
    simpa [D, crit] using
      hasymp.powerDigitSuccessor_critical_binary
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hbinary)
        (by simpa [D, crit] using hsuccLe)
  have hfinalNat :
      lowerDeg (crit + 1) ≤ B * D.dim := by
    have hbinary' :
        lowerDeg (crit + 1) ≤
          dim crit * paperCRSection47BinaryHeight (lowerDeg crit) := by
      simpa using hsuccBinary
    exact hbinary'.trans
      (Nat.mul_le_mul
        (by simpa [crit] using hdimCrit)
        hbinary)
  have hfinalBound :
      (((lowerDeg (crit + 1) : ℕ) : ℝ)) ≤
        (B : ℝ) * hasymp.dimUpperConst *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta) := by
    simpa [D, crit] using
      hasymp.finalBinaryRoundLowerDeg_cast_le_const_dimUpper
        (lowerDeg := lowerDeg) (B := B) (by simpa [D, crit] using hfinalNat)
  have hzero_pos : 1 ≤ lowerDeg 0 := by
    rw [hzero]
    exact prodCheckDomain_lowerDeg_ge_one F baseline.Ψ.d hcard
  have hpos :
      ∀ i : ℕ, i ≤ crit + 1 → 1 ≤ lowerDeg i := by
    exact
      paperCRSection47_powerDigitLowerDeg_pos_of_recurrence
        (lowerDeg := lowerDeg) (dim := dim) (Ddim := D.dim)
        (N := crit + 1) hzero_pos
        (fun i hi => hdimPos i (by omega))
        (fun i hi => by simpa [D, crit] using hsucc i (by omega))
  exact
    paperCRSection47_critical_late_lower_products_cast_le
      (lowerDeg := lowerDeg) (crit := crit)
      (A :=
        hasymp.criticalPolylogCoeff (B : ℝ) *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta))
      (B :=
        (B : ℝ) * hasymp.dimUpperConst *
          (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta))
      (P := P)
      hcrit_pos
      (hpos (crit - 1) (by omega))
      (hpos crit (by omega))
      (by simpa [crit] using hcritBound)
      (by simpa [crit] using hfinalBound)
      (by simpa [crit] using hprefix)

/-- Positive-prefix lower-product envelope for the §4.7 gap calculation.

This is the exact finite product form of Equation (4.24) before the critical
index.  The per-round lower-degree envelopes are multiplied,
so the exponent is the explicit finite sum of the positive-prefix exponents;
the initial product-check lower degree is charged only once. -/
theorem PaperCRLemma33AsymptoticRegime.exists_positivePrefix_lowerProduct_envelope_sum
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (N : ℕ) (hN : N < paperCRSection47CriticalIndex hasymp.beta)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < N → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < N →
          lowerDeg (i + 1) ≤
            dim i *
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBase (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        ∀ i : ℕ, i < N →
          (((lowerDeg (i + 1) *
                (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
            2 *
              Real.exp
                (∑ j ∈ (Finset.range (i + 2)).erase 0,
                  paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
                      hasymp.initialEnvelopeCoeff j *
                    (Real.log (baseline.inputSize : ℝ)) ^
                      paperCRSection47EnvelopeExponent hasymp.beta j) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let E : ℕ → ℝ := fun j =>
    paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
        hasymp.initialEnvelopeCoeff j *
      (Real.log (baseline.inputSize : ℝ)) ^
        paperCRSection47EnvelopeExponent hasymp.beta j
  rcases hasymp.exists_uniform_powerLowerDeg_envelope_prefix
      N hN (B := B) hB with
    ⟨qPrefix, hqPrefix⟩
  refine ⟨qPrefix, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsucc i hi
  have hprefix :
      ∀ j : ℕ, j ≤ N →
        ((lowerDeg j + 1 : ℕ) : ℝ) ≤ Real.exp (E j) := by
    intro j hj
    simpa [D, E] using
      hqPrefix hlarge hzero hdim hsucc j hj
  have htail :
      ∀ j ∈ (Finset.range (i + 2)).erase 0,
        (((lowerDeg j + 1 : ℕ) : ℝ)) ≤ Real.exp (E j) := by
    intro j hj
    have hj_info : j ≠ 0 ∧ j < i + 2 := by
      simpa using hj
    exact hprefix j (by omega)
  have hinitial :
      1 ≤ D.lowerDeg := by
    simpa [D] using prodCheckDomain_lowerDeg_ge_one F baseline.Ψ.d hcard
  have hprod :=
    paperCRSection47_lower_product_cast_le_two_initial_mul_exp_tail_sum
      (lowerDeg := lowerDeg) (E := E) (initial := D.lowerDeg) i
      (by simpa [D] using hzero) hinitial htail
  simpa [D, E] using hprod

/-- Positive-prefix lower-product envelope in the final sub-`β` form.

This combines Equation (4.24)'s per-round envelopes with the finite absorption
of every noninitial exponent into the common tail exponent
`β - (1-β)/2`.  It is the exact positive-prefix piece of §4.7's claim that
the cumulative lower/upper-degree loss is sub-`β` after the initial lower
degree is factored out. -/
theorem PaperCRLemma33AsymptoticRegime.exists_positivePrefix_lowerProduct_subbeta
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (N : ℕ) (hN : N < paperCRSection47CriticalIndex hasymp.beta)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < N → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < N →
          lowerDeg (i + 1) ≤
            dim i *
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBase (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        ∀ i : ℕ, i < N →
          (((lowerDeg (i + 1) *
                (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
            2 *
              Real.exp
                ((N + 1 : ℝ) *
                  (Real.log (baseline.inputSize : ℝ)) ^
                    paperCRSection47TailEnvelopeExponent hasymp.beta) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let E : ℕ → ℝ := fun j =>
    paperCRSection47EnvelopeCoeff hasymp.dimLowerConst
        hasymp.initialEnvelopeCoeff j *
      (Real.log (baseline.inputSize : ℝ)) ^
        paperCRSection47EnvelopeExponent hasymp.beta j
  rcases hasymp.exists_uniform_powerLowerDeg_envelope_prefix
      N hN (B := B) hB with
    ⟨qPrefix, hqPrefix⟩
  rcases hasymp.exists_envelopeCoeff_rpow_le_tail_rpow_upto N with
    ⟨qAbsorb, hqAbsorb⟩
  refine ⟨max qPrefix qAbsorb, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsucc i hi
  have hlargePrefix : qPrefix ≤ (Fintype.card F : ℝ) :=
    (le_max_left qPrefix qAbsorb).trans hlarge
  have hlargeAbsorb : qAbsorb ≤ (Fintype.card F : ℝ) :=
    (le_max_right qPrefix qAbsorb).trans hlarge
  have hprefix :
      ∀ j : ℕ, j ≤ N →
        ((lowerDeg j + 1 : ℕ) : ℝ) ≤ Real.exp (E j) := by
    intro j hj
    simpa [D, E] using
      hqPrefix hlargePrefix hzero hdim hsucc j hj
  have htail :
      ∀ j ∈ (Finset.range (i + 2)).erase 0,
        (((lowerDeg j + 1 : ℕ) : ℝ)) ≤ Real.exp (E j) := by
    intro j hj
    have hj_info : j ≠ 0 ∧ j < i + 2 := by
      simpa using hj
    exact hprefix j (by omega)
  have hE :
      ∀ j ∈ (Finset.range (i + 2)).erase 0,
        E j ≤
          (Real.log (baseline.inputSize : ℝ)) ^
            paperCRSection47TailEnvelopeExponent hasymp.beta := by
    intro j hj
    have hj_info : j ≠ 0 ∧ j < i + 2 := by
      simpa using hj
    have hj_pos : 0 < j := by omega
    have hj_le : j ≤ N := by omega
    simpa [E] using hqAbsorb hlargeAbsorb j hj_pos hj_le
  have hinitial :
      1 ≤ D.lowerDeg := by
    simpa [D] using prodCheckDomain_lowerDeg_ge_one F baseline.Ψ.d hcard
  have htailExp_nonneg :
      0 ≤
        (Real.log (baseline.inputSize : ℝ)) ^
          paperCRSection47TailEnvelopeExponent hasymp.beta :=
    Real.rpow_nonneg hasymp.log_inputSize_pos.le _
  have hprod :=
    paperCRSection47_lower_product_cast_le_two_initial_mul_exp_uniform_tail_upto
      (lowerDeg := lowerDeg) (E := E) (initial := D.lowerDeg)
      (B :=
        (Real.log (baseline.inputSize : ℝ)) ^
          paperCRSection47TailEnvelopeExponent hasymp.beta)
      (N := N) (i := i) hi htailExp_nonneg
      (by simpa [D] using hzero) hinitial htail hE
  simpa [D, E] using hprod

/-- Critical-prefix lower-product envelope for the two late §4.7 rounds.

The positive-prefix theorem applies only to prefixes `N < i₀`.  The late
polylogarithmic and final binary rounds consume the product ending at
`i₀ - 1`; this lemma treats that index, including the rounded edge
case `i₀ = 1` where the prefix is just the initial product-check lower
degree. -/
theorem PaperCRLemma33AsymptoticRegime.exists_criticalPrefix_lowerProduct_subbeta
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta - 1 →
          (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta - 1 →
          lowerDeg (i + 1) ≤
            dim i *
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBase (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta - 1) *
              (∏ j ∈ Finset.range (paperCRSection47CriticalIndex hasymp.beta - 1),
                (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
          2 *
            Real.exp
              ((paperCRSection47CriticalIndex hasymp.beta : ℝ) *
                (Real.log (baseline.inputSize : ℝ)) ^
                  paperCRSection47TailEnvelopeExponent hasymp.beta) *
            ((prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let N : ℕ := crit - 1
  have hcrit_pos : 0 < crit := by
    simpa [crit] using
      paperCRSection47CriticalIndex_pos hasymp.beta_pos hasymp.beta_lt_one
  have hN_lt : N < crit := by
    dsimp [N]
    exact Nat.sub_lt hcrit_pos (by norm_num)
  rcases hasymp.exists_positivePrefix_lowerProduct_subbeta
      N hN_lt (B := B) hB with
    ⟨qPrefix, hqPrefix⟩
  refine ⟨qPrefix, ?_⟩
  intro hlarge lowerDeg dim hzero hdim hsucc
  by_cases hN_zero : N = 0
  · let x : ℝ := Real.log (baseline.inputSize : ℝ)
    let η : ℝ := paperCRSection47TailEnvelopeExponent hasymp.beta
    have hfactor :
        1 ≤ 2 * Real.exp ((crit : ℝ) * x ^ η) := by
      have hx_pos : 0 < x := by
        simpa [x] using hasymp.log_inputSize_pos
      have hxpow_pos : 0 < x ^ η := Real.rpow_pos_of_pos hx_pos _
      have harg_pos : 0 < (crit : ℝ) * x ^ η := by
        exact mul_pos (by exact_mod_cast hcrit_pos) hxpow_pos
      have hexp_gt_one : 1 < Real.exp ((crit : ℝ) * x ^ η) := by
        have h := Real.exp_lt_exp.mpr harg_pos
        simpa using h
      nlinarith
    have hD_nonneg : 0 ≤ (D.lowerDeg : ℝ) := by positivity
    calc
      (((lowerDeg N *
          (∏ j ∈ Finset.range N, (lowerDeg j + 1)) : ℕ) : ℝ))
          = (D.lowerDeg : ℝ) := by
            simp [N, hN_zero, D, hzero]
      _ = 1 * (D.lowerDeg : ℝ) := by ring
      _ ≤ (2 * Real.exp ((crit : ℝ) * x ^ η)) * (D.lowerDeg : ℝ) := by
            exact mul_le_mul_of_nonneg_right hfactor hD_nonneg
      _ =
          2 * Real.exp ((crit : ℝ) * x ^ η) * (D.lowerDeg : ℝ) := by
            ring
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_zero
    have hidx : N - 1 + 1 = N := by
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt hN_pos)
    have hN_succ : N + 1 = crit := by
      dsimp [N]
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt hcrit_pos)
    have hpre :
        (((lowerDeg ((N - 1) + 1) *
              (∏ j ∈ Finset.range ((N - 1) + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
          2 *
            Real.exp
              ((N + 1 : ℝ) *
                (Real.log (baseline.inputSize : ℝ)) ^
                  paperCRSection47TailEnvelopeExponent hasymp.beta) *
            (D.lowerDeg : ℝ) := by
      simpa [D, N, crit] using
        hqPrefix hlarge hzero
          (by
            intro i hi
            exact hdim i (by simpa [N, crit] using hi))
          (by
            intro i hi
            exact hsucc i (by simpa [D, N, crit] using hi))
          (N - 1) (Nat.sub_lt hN_pos (by norm_num))
    have hN_succ_real : ((N : ℝ) + 1) = (crit : ℝ) := by
      exact_mod_cast hN_succ
    simpa [D, N, crit, hidx, hN_succ_real] using hpre

/-- Late §4.7 lower-product envelopes after the positive-prefix boundary.

This combines the exact `i₀-1` prefix product with the two exceptional late
transitions from §4.7.  The first conclusion is the cumulative loss through
the polylogarithmic critical round `R_{i₀}`; the second is the cumulative loss
through the final base-`2` round `R_{i₀+1}`. -/
theorem PaperCRLemma33AsymptoticRegime.exists_critical_late_lower_products_subbeta
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℕ} (hB : 1 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B) →
        dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta → 0 < dim i) →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) =
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta) *
            (∏ j ∈ Finset.range (paperCRSection47CriticalIndex hasymp.beta),
              (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
            4 *
              (hasymp.criticalPolylogCoeff (B : ℝ) *
                (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta)) *
              Real.exp
                ((paperCRSection47CriticalIndex hasymp.beta : ℝ) *
                  (Real.log (baseline.inputSize : ℝ)) ^
                    paperCRSection47TailEnvelopeExponent hasymp.beta) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) ∧
          (((lowerDeg (paperCRSection47CriticalIndex hasymp.beta + 1) *
            (∏ j ∈ Finset.range (paperCRSection47CriticalIndex hasymp.beta + 1),
              (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
            8 *
              ((B : ℝ) * hasymp.dimUpperConst *
                (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta)) *
              (hasymp.criticalPolylogCoeff (B : ℝ) *
                (Real.log (baseline.inputSize : ℝ)) ^ (1 - hasymp.beta)) *
              Real.exp
                ((paperCRSection47CriticalIndex hasymp.beta : ℝ) *
                  (Real.log (baseline.inputSize : ℝ)) ^
                    paperCRSection47TailEnvelopeExponent hasymp.beta) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let η : ℝ := paperCRSection47TailEnvelopeExponent hasymp.beta
  let Acrit : ℝ := hasymp.criticalPolylogCoeff (B : ℝ) * x ^ (1 - hasymp.beta)
  let Afinal : ℝ := (B : ℝ) * hasymp.dimUpperConst * x ^ (1 - hasymp.beta)
  let P : ℝ := 2 * Real.exp ((crit : ℝ) * x ^ η) * (D.lowerDeg : ℝ)
  rcases hasymp.exists_criticalPrefix_lowerProduct_subbeta
      (B := (B : ℝ)) (by positivity) with
    ⟨qPrefix, hqPrefix⟩
  rcases hasymp.exists_critical_late_lower_products_from_prefix
      (B := B) hB with
    ⟨qLate, hqLate⟩
  refine ⟨max qPrefix qLate, ?_⟩
  intro hlarge lowerDeg dim hzero hdimPrefix hcritDim hdimPos hsucc
  have hlargePrefix : qPrefix ≤ (Fintype.card F : ℝ) :=
    (le_max_left qPrefix qLate).trans hlarge
  have hlargeLate : qLate ≤ (Fintype.card F : ℝ) :=
    (le_max_right qPrefix qLate).trans hlarge
  have hsuccLe :
      ∀ i : ℕ, i ≤ crit →
        lowerDeg (i + 1) ≤
          dim i *
            paperCRSection47PowerDigitHeight (lowerDeg i) D.dim *
            (paperCRSection47PowerBaseForDim (lowerDeg i) D.dim - 1) := by
    intro i hi
    exact le_of_eq (by simpa [D, crit] using hsucc i (by simpa [crit] using hi))
  have hsuccPrefix :
      ∀ i : ℕ, i < crit →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    simpa [D, crit] using
      hasymp.powerDigitSuccessor_prefix
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hsuccLe)
  have hdimPrefixRealPred :
      ∀ i : ℕ, i < crit - 1 → ((dim i : ℕ) : ℝ) ≤ (B : ℝ) := by
    intro i hi
    exact_mod_cast hdimPrefix i (by omega)
  have hprefix :
      (((lowerDeg (crit - 1) *
          (∏ j ∈ Finset.range (crit - 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤ P := by
    simpa [D, crit, x, η, P] using
      hqPrefix hlargePrefix hzero hdimPrefixRealPred
        (by
          intro i hi
          exact hsuccPrefix i (by omega))
  have hlate :=
    hqLate hlargeLate hzero hdimPrefix hcritDim hdimPos hsucc hprefix
  constructor
  · calc
      (((lowerDeg crit *
          (∏ j ∈ Finset.range crit, (lowerDeg j + 1)) : ℕ) : ℝ))
          ≤ 2 * Acrit * P := by
            simpa [Acrit, crit, x] using hlate.1
      _ =
          4 * Acrit * Real.exp ((crit : ℝ) * x ^ η) *
            (D.lowerDeg : ℝ) := by
            simp [P]
            ring
  · calc
      (((lowerDeg (crit + 1) *
          (∏ j ∈ Finset.range (crit + 1), (lowerDeg j + 1)) : ℕ) : ℝ))
          ≤ 4 * Afinal * Acrit * P := by
            simpa [Afinal, Acrit, crit, x] using hlate.2
      _ =
          8 * Afinal * Acrit * Real.exp ((crit : ℝ) * x ^ η) *
            (D.lowerDeg : ℝ) := by
            simp [P]
            ring

/-- Finite coefficient absorbing the positive-prefix and two late §4.7
lower-product losses into one common polylogarithmic envelope. -/
def PaperCRLemma33AsymptoticRegime.section47AllRoundProductCoeff
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (B : ℝ) : ℝ :=
  max 2
    (max (4 * hasymp.criticalPolylogCoeff B)
      (8 * B * hasymp.dimUpperConst * hasymp.criticalPolylogCoeff B))

/-- All-round §4.7 lower-product envelope.

This is the finite product estimate used for the
lower/upper-degree gap checks.  For rounds `i < i₀-1` it is exactly the
positive-prefix Equation (4.24) estimate; for `i = i₀-1` and `i = i₀` it uses
the two late polylogarithmic bounds.  The common exponent
`2 * (1-β)` absorbs the one or two late `log^(1-β)` factors. -/
theorem PaperCRLemma33AsymptoticRegime.exists_allPowerRound_lowerProduct_subbeta
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℕ} (hB : 1 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {lowerDeg dim : ℕ → ℕ},
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B) →
        dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta → 0 < dim i) →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) =
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) →
        ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta + 1 →
          (((lowerDeg (i + 1) *
              (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
            hasymp.section47AllRoundProductCoeff (B : ℝ) *
              (Real.log (baseline.inputSize : ℝ)) ^ (2 * (1 - hasymp.beta)) *
              Real.exp
                ((paperCRSection47CriticalIndex hasymp.beta : ℝ) *
                  (Real.log (baseline.inputSize : ℝ)) ^
                    paperCRSection47TailEnvelopeExponent hasymp.beta) *
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg : ℝ) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let η : ℝ := paperCRSection47TailEnvelopeExponent hasymp.beta
  let a : ℝ := 1 - hasymp.beta
  let p : ℝ := 2 * a
  let coeff : ℝ := hasymp.section47AllRoundProductCoeff (B : ℝ)
  have hcrit_pos : 0 < crit := by
    simpa [crit] using
      paperCRSection47CriticalIndex_pos hasymp.beta_pos hasymp.beta_lt_one
  have hcrit_pred_lt : crit - 1 < crit := by
    exact Nat.sub_lt hcrit_pos (by norm_num)
  rcases hasymp.exists_positivePrefix_lowerProduct_subbeta
      (crit - 1) hcrit_pred_lt (B := (B : ℝ)) (by positivity) with
    ⟨qPositive, hqPositive⟩
  rcases hasymp.exists_critical_late_lower_products_subbeta
      (B := B) hB with
    ⟨qLate, hqLate⟩
  rcases hasymp.exists_log_inputSize_ge_threshold 1 with
    ⟨qLog, hqLog⟩
  refine ⟨max qPositive (max qLate qLog), ?_⟩
  intro hlarge lowerDeg dim hzero hdimPrefix hcritDim hdimPos hsucc i hi
  have hlargePositive : qPositive ≤ (Fintype.card F : ℝ) :=
    (le_max_left qPositive (max qLate qLog)).trans hlarge
  have hlargeLate : qLate ≤ (Fintype.card F : ℝ) :=
    ((le_max_left qLate qLog).trans
      (le_max_right qPositive (max qLate qLog))).trans hlarge
  have hlargeLog : qLog ≤ (Fintype.card F : ℝ) :=
    ((le_max_right qLate qLog).trans
      (le_max_right qPositive (max qLate qLog))).trans hlarge
  have hx_ge_one : 1 ≤ x := by
    simpa [x] using (hqLog hlargeLog).2
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hx_nonneg : 0 ≤ x := hx_pos.le
  have ha_pos : 0 < a := by
    dsimp [a]
    linarith [hasymp.beta_lt_one]
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have hp_nonneg : 0 ≤ p := by
    dsimp [p]
    positivity
  have hxpow_p_ge_one : 1 ≤ x ^ p := Real.one_le_rpow hx_ge_one hp_nonneg
  have hxpow_a_nonneg : 0 ≤ x ^ a := Real.rpow_nonneg hx_nonneg _
  have hxpow_p_nonneg : 0 ≤ x ^ p := Real.rpow_nonneg hx_nonneg _
  have hcoeff_ge_two : 2 ≤ coeff := by
    dsimp [coeff, PaperCRLemma33AsymptoticRegime.section47AllRoundProductCoeff]
    exact le_max_left _ _
  have hcoeff_nonneg : 0 ≤ coeff :=
    (by norm_num : (0 : ℝ) ≤ 2).trans hcoeff_ge_two
  have hcritCoeff_nonneg :
      0 ≤ hasymp.criticalPolylogCoeff (B : ℝ) :=
    le_of_lt (hasymp.criticalPolylogCoeff_pos (B : ℝ))
  have hcoeff_ge_crit :
      4 * hasymp.criticalPolylogCoeff (B : ℝ) ≤ coeff := by
    dsimp [coeff, PaperCRLemma33AsymptoticRegime.section47AllRoundProductCoeff]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hcoeff_ge_final :
      8 * (B : ℝ) * hasymp.dimUpperConst *
          hasymp.criticalPolylogCoeff (B : ℝ) ≤ coeff := by
    dsimp [coeff, PaperCRLemma33AsymptoticRegime.section47AllRoundProductCoeff]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hcommon_two :
      2 ≤ coeff * x ^ p := by
    calc
      2 = 2 * 1 := by ring
      _ ≤ coeff * x ^ p := by
        exact mul_le_mul hcoeff_ge_two hxpow_p_ge_one
          (by norm_num : 0 ≤ (1 : ℝ))
          hcoeff_nonneg
  have hxpow_a_le_p : x ^ a ≤ x ^ p := by
    exact Real.rpow_le_rpow_of_exponent_le hx_ge_one (by dsimp [p]; linarith)
  have hcommon_crit :
      4 * (hasymp.criticalPolylogCoeff (B : ℝ) * x ^ a) ≤
        coeff * x ^ p := by
    calc
      4 * (hasymp.criticalPolylogCoeff (B : ℝ) * x ^ a)
          = (4 * hasymp.criticalPolylogCoeff (B : ℝ)) * x ^ a := by
            ring
      _ ≤ coeff * x ^ p := by
            exact mul_le_mul hcoeff_ge_crit hxpow_a_le_p hxpow_a_nonneg
              hcoeff_nonneg
  have hxpow_add : x ^ a * x ^ a = x ^ p := by
    rw [← Real.rpow_add hx_pos]
    dsimp [p]
    ring_nf
  have hcommon_final :
      8 * ((B : ℝ) * hasymp.dimUpperConst * x ^ a) *
          (hasymp.criticalPolylogCoeff (B : ℝ) * x ^ a) ≤
        coeff * x ^ p := by
    calc
      8 * ((B : ℝ) * hasymp.dimUpperConst * x ^ a) *
          (hasymp.criticalPolylogCoeff (B : ℝ) * x ^ a)
          = (8 * (B : ℝ) * hasymp.dimUpperConst *
              hasymp.criticalPolylogCoeff (B : ℝ)) * (x ^ a * x ^ a) := by
            ring
      _ = (8 * (B : ℝ) * hasymp.dimUpperConst *
              hasymp.criticalPolylogCoeff (B : ℝ)) * x ^ p := by
            rw [hxpow_add]
      _ ≤ coeff * x ^ p := by
            exact mul_le_mul_of_nonneg_right hcoeff_ge_final hxpow_p_nonneg
  have hsuccLe :
      ∀ i : ℕ, i ≤ crit →
        lowerDeg (i + 1) ≤
          dim i *
            paperCRSection47PowerDigitHeight (lowerDeg i) D.dim *
            (paperCRSection47PowerBaseForDim (lowerDeg i) D.dim - 1) := by
    intro i hi
    exact le_of_eq (by simpa [D, crit] using hsucc i (by simpa [crit] using hi))
  have hsuccPrefix :
      ∀ i : ℕ, i < crit →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    simpa [D, crit] using
      hasymp.powerDigitSuccessor_prefix
        (lowerDeg := lowerDeg) (dim := dim)
        (by simpa [D, crit] using hsuccLe)
  have hlate :=
    hqLate hlargeLate hzero hdimPrefix hcritDim hdimPos hsucc
  by_cases hearly : i < crit - 1
  · have hdimPrefixReal :
        ∀ j : ℕ, j < crit - 1 → ((dim j : ℕ) : ℝ) ≤ (B : ℝ) := by
      intro j hj
      exact_mod_cast hdimPrefix j (by omega)
    have hprod :
        (((lowerDeg (i + 1) *
              (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
          2 * Real.exp ((crit : ℝ) * x ^ η) * (D.lowerDeg : ℝ) := by
      have hcrit_pred_succ : crit - 1 + 1 = crit := by omega
      have hcrit_pred_succ_real : ((crit - 1 : ℕ) : ℝ) + 1 = (crit : ℝ) := by
        exact_mod_cast hcrit_pred_succ
      simpa [D, crit, x, η, hcrit_pred_succ_real] using
        hqPositive hlargePositive hzero hdimPrefixReal
          (by
            intro j hj
            exact hsuccPrefix j (by omega))
          i hearly
    calc
      (((lowerDeg (i + 1) *
            (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ))
          ≤ 2 * Real.exp ((crit : ℝ) * x ^ η) * (D.lowerDeg : ℝ) := hprod
      _ ≤ (coeff * x ^ p) * Real.exp ((crit : ℝ) * x ^ η) *
            (D.lowerDeg : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcommon_two (Real.exp_pos _).le)
              (by positivity)
      _ =
          coeff * x ^ p * Real.exp ((crit : ℝ) * x ^ η) *
            (D.lowerDeg : ℝ) := by
            ring
  · have hcase : i = crit - 1 ∨ i = crit := by omega
    cases hcase with
    | inl hidx =>
        calc
          (((lowerDeg (i + 1) *
              (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ))
              ≤
                4 *
                  (hasymp.criticalPolylogCoeff (B : ℝ) * x ^ a) *
                  Real.exp ((crit : ℝ) * x ^ η) *
                  (D.lowerDeg : ℝ) := by
                have hi_succ : i + 1 = crit := by omega
                simpa [D, crit, x, η, a, hi_succ] using hlate.1
          _ ≤ (coeff * x ^ p) * Real.exp ((crit : ℝ) * x ^ η) *
                (D.lowerDeg : ℝ) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcommon_crit (Real.exp_pos _).le)
                  (by positivity)
          _ =
              coeff * x ^ p * Real.exp ((crit : ℝ) * x ^ η) *
                (D.lowerDeg : ℝ) := by
                ring
    | inr hidx =>
        calc
          (((lowerDeg (i + 1) *
              (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ))
              ≤
                8 *
                  ((B : ℝ) * hasymp.dimUpperConst * x ^ a) *
                  (hasymp.criticalPolylogCoeff (B : ℝ) * x ^ a) *
                  Real.exp ((crit : ℝ) * x ^ η) *
                  (D.lowerDeg : ℝ) := by
                have hi_succ : i + 1 = crit + 1 := by omega
                simpa [D, crit, x, η, a, hi_succ] using hlate.2
          _ ≤ (coeff * x ^ p) * Real.exp ((crit : ℝ) * x ^ η) *
                (D.lowerDeg : ℝ) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcommon_final (Real.exp_pos _).le)
                  (by positivity)
          _ =
              coeff * x ^ p * Real.exp ((crit : ℝ) * x ^ η) *
                (D.lowerDeg : ℝ) := by
                ring

/-- All-round §4.7 Proposition 4.19 degree-gap theorem.

This is the form, used by the constructor, of the paper's ratio paragraph for the
whole power-substitution prefix `0, ..., i₀`.  The all-round lower-product
envelope supplies the cumulative consumed lower-degree loss, and the
asymptotic initial lower/upper separation absorbs it into the product-check
upper-degree window. -/
theorem PaperCRLemma33AsymptoticRegime.exists_allPowerRound_powerGaps_of_powerDigitRecurrence
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {B : ℕ} (hB : 1 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {upper denom dim lowerDeg : ℕ → ℕ},
        upper 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        (∀ j : ℕ, j < paperCRSection47CriticalIndex hasymp.beta + 1 →
          upper (j + 1) = upper j / denom j) →
        (∀ j : ℕ, j < paperCRSection47CriticalIndex hasymp.beta + 1 →
          denom j =
            paperCRSection47PowerBaseForDim (lowerDeg j)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
              (paperCRSection47PowerDigitHeight (lowerDeg j)
                  ((prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) →
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta → dim i ≤ B) →
        dim (paperCRSection47CriticalIndex hasymp.beta) ≤ B →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta → 0 < dim i) →
        (∀ i : ℕ, i ≤ paperCRSection47CriticalIndex hasymp.beta →
          lowerDeg (i + 1) =
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) →
        ∀ i : ℕ, i < paperCRSection47CriticalIndex hasymp.beta + 1 →
          dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1) ≤
            upper i /
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
                (paperCRSection47PowerDigitHeight (lowerDeg i)
                  ((prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let crit : ℕ := paperCRSection47CriticalIndex hasymp.beta
  let η : ℝ := paperCRSection47TailEnvelopeExponent hasymp.beta
  let p : ℝ := 2 * (1 - hasymp.beta)
  let coeff : ℝ := hasymp.section47AllRoundProductCoeff (B : ℝ)
  rcases hasymp.exists_allPowerRound_lowerProduct_subbeta
      (B := B) hB with
    ⟨qProduct, hqProduct⟩
  rcases hasymp.exists_gaps_of_polylog_subexp_lowerProductEnvelope
      (N := crit + 1) (A := coeff) (B := (crit : ℝ))
      (p := p) (η := η)
      (by
        simpa [η] using
          paperCRSection47TailEnvelopeExponent_lt_beta hasymp.beta_lt_one) with
    ⟨qGap, hqGap⟩
  refine ⟨max qProduct qGap, ?_⟩
  intro hlarge upper denom dim lowerDeg hupper_zero hupper_succ hdenom
    hlower_zero hdimPrefix hcritDim hdimPos hlower_succ i hi
  have hlargeProduct : qProduct ≤ (Fintype.card F : ℝ) :=
    (le_max_left qProduct qGap).trans hlarge
  have hlargeGap : qGap ≤ (Fintype.card F : ℝ) :=
    (le_max_right qProduct qGap).trans hlarge
  have hlower_succ_N :
      ∀ i : ℕ, i < crit + 1 →
        lowerDeg (i + 1) =
          dim i *
            paperCRSection47PowerDigitHeight (lowerDeg i) D.dim *
            (paperCRSection47PowerBaseForDim (lowerDeg i) D.dim - 1) := by
    intro i hi
    exact hlower_succ i (by omega)
  have hproduct :
      ∀ i : ℕ, i < crit + 1 →
        (((lowerDeg (i + 1) *
              (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
          coeff * (Real.log (baseline.inputSize : ℝ)) ^ p *
            Real.exp ((crit : ℝ) *
              (Real.log (baseline.inputSize : ℝ)) ^ η) *
            (D.lowerDeg : ℝ) := by
    intro i hi
    simpa [D, crit, coeff, p, η] using
      hqProduct hlargeProduct hlower_zero hdimPrefix hcritDim hdimPos
        hlower_succ i (by simpa [crit] using hi)
  simpa [D, crit, coeff, p, η] using
    hqGap hlargeGap hupper_zero
      (by simpa [crit] using hupper_succ)
      (by simpa [D, crit] using hdenom)
      (by simpa [D, crit] using hlower_succ_N)
      hproduct i (by simpa [crit] using hi)

/-- Closed active-dimension sequence used by the §4.7 constructor.

The base value is the active dimension of the SubSp reader produced by the SP
constructor.  After one power-substitution/composition transition, the active
dimension is the number of coordinates touched by the previous constant-size
local reader.  This is the numeric sequence that the bounded recursive reader
construction will maintain as an invariant. -/
def paperCRSection47ConstructorDimSeq
    (baseline : GapQSBaseline F) : ℕ → ℕ
  | 0 => (productCheckQueryArity baseline.queryArity - 1) + 3
  | i + 1 => ((i + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2

@[simp] theorem paperCRSection47ConstructorDimSeq_zero
    (baseline : GapQSBaseline F) :
    paperCRSection47ConstructorDimSeq baseline 0 =
      (productCheckQueryArity baseline.queryArity - 1) + 3 := by
  rfl

@[simp] theorem paperCRSection47ConstructorDimSeq_succ
    (baseline : GapQSBaseline F) (i : ℕ) :
    paperCRSection47ConstructorDimSeq baseline (i + 1) =
      ((i + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2 := by
  rfl

theorem paperCRSection47ConstructorDimSeq_pos
    (baseline : GapQSBaseline F) (i : ℕ) :
    0 < paperCRSection47ConstructorDimSeq baseline i := by
  cases i with
  | zero =>
      simp [paperCRSection47ConstructorDimSeq]
  | succ i =>
      simp [paperCRSection47ConstructorDimSeq]

/-- The closed active-dimension sequence is bounded by the fixed tuple budget
for every stored round index. -/
theorem paperCRSection47ConstructorDimSeq_le_tupleBudget
    (baseline : GapQSBaseline F) {N i : ℕ} (hi : i ≤ N) :
    paperCRSection47ConstructorDimSeq baseline i ≤
      ((N + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2 := by
  cases i with
  | zero =>
      simp [paperCRSection47ConstructorDimSeq]
      omega
  | succ i =>
      simp [paperCRSection47ConstructorDimSeq]
      omega

/-- Numeric lower-degree recurrence for the paper's §4.7 power-substitution
prefix, parameterized by the active-dimension sequence. -/
def paperCRSection47NumericLowerDegSeq
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (dimSeq : ℕ → ℕ) : ℕ → ℕ
  | 0 =>
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg
  | i + 1 =>
      dimSeq i *
        paperCRSection47PowerDigitHeight
          (paperCRSection47NumericLowerDegSeq baseline hcard dimSeq i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
        (paperCRSection47PowerBaseForDim
          (paperCRSection47NumericLowerDegSeq baseline hcard dimSeq i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)

/-- Numeric upper-degree recurrence for the paper's §4.7 power-substitution
prefix. -/
def paperCRSection47NumericUpperDegSeq
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (dimSeq : ℕ → ℕ) : ℕ → ℕ
  | 0 =>
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg
  | i + 1 =>
      paperCRSection47NumericUpperDegSeq baseline hcard dimSeq i /
        paperCRSection47PowerBaseForDim
            (paperCRSection47NumericLowerDegSeq baseline hcard dimSeq i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
          (paperCRSection47PowerDigitHeight
            (paperCRSection47NumericLowerDegSeq baseline hcard dimSeq i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)

/-- The concrete lower-degree sequence used by the §4.7 reader constructor. -/
def paperCRSection47ConstructorLowerDegSeq
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) : ℕ → ℕ :=
  paperCRSection47NumericLowerDegSeq baseline hcard
    (paperCRSection47ConstructorDimSeq baseline)

/-- The concrete upper-degree sequence used by the §4.7 reader constructor. -/
def paperCRSection47ConstructorUpperDegSeq
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) : ℕ → ℕ :=
  paperCRSection47NumericUpperDegSeq baseline hcard
    (paperCRSection47ConstructorDimSeq baseline)

@[simp] theorem paperCRSection47ConstructorLowerDegSeq_zero
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    paperCRSection47ConstructorLowerDegSeq baseline hcard 0 =
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg := by
  rfl

@[simp] theorem paperCRSection47ConstructorUpperDegSeq_zero
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    paperCRSection47ConstructorUpperDegSeq baseline hcard 0 =
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  rfl

@[simp] theorem paperCRSection47ConstructorLowerDegSeq_succ
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (i : ℕ) :
    paperCRSection47ConstructorLowerDegSeq baseline hcard (i + 1) =
      paperCRSection47ConstructorDimSeq baseline i *
        paperCRSection47PowerDigitHeight
          (paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
        (paperCRSection47PowerBaseForDim
          (paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  rfl

@[simp] theorem paperCRSection47ConstructorUpperDegSeq_succ
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (i : ℕ) :
    paperCRSection47ConstructorUpperDegSeq baseline hcard (i + 1) =
      paperCRSection47ConstructorUpperDegSeq baseline hcard i /
        paperCRSection47PowerBaseForDim
            (paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
          (paperCRSection47PowerDigitHeight
            (paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  rfl

/-- The concrete §4.7 upper-degree sequence never exceeds the initial
product-check upper-degree window.

This is the monotone part of the paper's ratio computation: each
power-substitution step replaces `r_*` by `r_*/b_i^(t_i-1)`. -/
theorem paperCRSection47ConstructorUpperDegSeq_le_prodCheckUpper
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    ∀ i : ℕ,
      paperCRSection47ConstructorUpperDegSeq baseline hcard i ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  intro i
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let denom : ℕ → ℕ := fun j =>
    paperCRSection47PowerBaseForDim
        (paperCRSection47ConstructorLowerDegSeq baseline hcard j) D.dim ^
      (paperCRSection47PowerDigitHeight
        (paperCRSection47ConstructorLowerDegSeq baseline hcard j) D.dim - 1)
  exact
    nat_sequence_le_initial_of_div_succ
      (upper := paperCRSection47ConstructorUpperDegSeq baseline hcard)
      (denom := denom) (N := i) (U := D.upperDeg)
      (by simp [D])
      (by
        intro j hj
        simp [denom, D])
      i le_rfl

/-- The concrete §4.7 active-dimension recurrence is always at least three.

This is the nondegeneracy side of the inner SubSp reader call: the SP base
round has dimension `k-1+3`, and every later composition tuple has the
closed constant-local-reader dimension from §4.7. -/
theorem paperCRSection47ConstructorDimSeq_ge_three
    (baseline : GapQSBaseline F) (i : ℕ) :
    3 ≤ paperCRSection47ConstructorDimSeq baseline i := by
  cases i with
  | zero =>
      simp [paperCRSection47ConstructorDimSeq]
  | succ i =>
      simp [paperCRSection47ConstructorDimSeq]
      omega

/-- The §4.6 digit height chosen from the product-check dimension budget stays
inside that budget. -/
theorem paperCRSection47ConstructorPowerHeight_le_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hD :
      0 <
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim)
    (i : ℕ) :
    paperCRSection47PowerDigitHeight
        (paperCRSection47ConstructorLowerDegSeq baseline hcard i)
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  exact paperCRSection47PowerDigitHeight_le_dim hD

/-- Every concrete §4.7 power-composition call has inner SubSp dimension at
least three. -/
theorem paperCRSection47ConstructorPowerInnerDim_ge_three
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (i : ℕ) :
    3 ≤
      paperCRSection47ConstructorDimSeq baseline i *
        paperCRSection47PowerDigitHeight
          (paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  have hdim : 3 ≤ paperCRSection47ConstructorDimSeq baseline i :=
    paperCRSection47ConstructorDimSeq_ge_three baseline i
  have hheight :
      1 ≤
        paperCRSection47PowerDigitHeight
          (paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim :=
    paperCRSection47PowerDigitHeight_pos _ _
  exact hdim.trans
    (Nat.le_mul_of_pos_right
      (paperCRSection47ConstructorDimSeq baseline i) hheight)

/-- The concrete §4.7 power-composition inner dimension fits the fixed tuple
budget used for all Lemma 4.2 threshold calls in the finite recursive
schedule. -/
theorem paperCRSection47ConstructorPowerInnerDim_le_tupleBudget_mul_prodCheckDim
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hD :
      0 <
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim)
    {N i : ℕ} (hi : i ≤ N) :
    paperCRSection47ConstructorDimSeq baseline i *
        paperCRSection47PowerDigitHeight
          (paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ≤
      (((N + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2) *
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  exact Nat.mul_le_mul
    (paperCRSection47ConstructorDimSeq_le_tupleBudget baseline hi)
    (paperCRSection47ConstructorPowerHeight_le_prodCheckDim hD i)

/-- All-round §4.7 Proposition 4.19 gap theorem for the numeric recurrence.

This applies to the paper's numeric recurrence, not to an already-built
reader schedule.  It is the exact arithmetic needed by the bounded recursive
reader construction: if the reader prefix maintains these numeric lower,
upper, and active-dimension values, then every power-substitution step has the
degree gap required by Proposition 4.19. -/
theorem PaperCRLemma33AsymptoticRegime.exists_constructorPowerRound_powerGaps
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (powerRoundCount : ℕ)
    (hcount : powerRoundCount = paperCRSection47PowerRoundCount hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ i : Fin powerRoundCount,
        paperCRSection47ConstructorDimSeq baseline i.1 *
            paperCRSection47PowerDigitHeight
              (paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
            (paperCRSection47PowerBaseForDim
              (paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
          paperCRSection47ConstructorUpperDegSeq baseline hcard i.1 /
            paperCRSection47PowerBaseForDim
              (paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
              (paperCRSection47PowerDigitHeight
                (paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
                (prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let B : ℕ := ((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2
  let dimSeq : ℕ → ℕ := paperCRSection47ConstructorDimSeq baseline
  let lowerSeq : ℕ → ℕ := paperCRSection47ConstructorLowerDegSeq baseline hcard
  let upperSeq : ℕ → ℕ := paperCRSection47ConstructorUpperDegSeq baseline hcard
  rcases hasymp.exists_allPowerRound_powerGaps_of_powerDigitRecurrence
      (B := B) (by dsimp [B]; omega) with
    ⟨qGap, hqGap⟩
  refine ⟨qGap, ?_⟩
  intro hlarge i
  have hiCrit :
      i.1 < paperCRSection47CriticalIndex hasymp.beta + 1 := by
    have hiN : i.1 < powerRoundCount := i.2
    have hcountNat :
        powerRoundCount = paperCRSection47CriticalIndex hasymp.beta + 1 := by
      simpa [paperCRSection47PowerRoundCount] using hcount
    omega
  have hdimPrefix :
      ∀ j : ℕ, j < paperCRSection47CriticalIndex hasymp.beta →
        dimSeq j ≤ B := by
    intro j hj
    exact
      paperCRSection47ConstructorDimSeq_le_tupleBudget baseline
        (N := powerRoundCount) (i := j) (by
          rw [hcount]
          dsimp [paperCRSection47PowerRoundCount]
          omega)
  have hcritDim :
      dimSeq (paperCRSection47CriticalIndex hasymp.beta) ≤ B := by
    exact
      paperCRSection47ConstructorDimSeq_le_tupleBudget baseline
        (N := powerRoundCount)
        (i := paperCRSection47CriticalIndex hasymp.beta) (by
          rw [hcount]
          dsimp [paperCRSection47PowerRoundCount]
          omega)
  have hdimPos :
      ∀ j : ℕ, j ≤ paperCRSection47CriticalIndex hasymp.beta →
        0 < dimSeq j := by
    intro j hj
    exact paperCRSection47ConstructorDimSeq_pos baseline j
  have hgap :=
    hqGap hlarge
      (upper := upperSeq)
      (denom := fun j =>
        paperCRSection47PowerBaseForDim (lowerSeq j) D.dim ^
          (paperCRSection47PowerDigitHeight (lowerSeq j) D.dim - 1))
      (dim := dimSeq) (lowerDeg := lowerSeq)
      (by
        dsimp [upperSeq, paperCRSection47ConstructorUpperDegSeq,
          paperCRSection47NumericUpperDegSeq, D])
      (by
        intro j hj
        dsimp [upperSeq, lowerSeq, paperCRSection47ConstructorUpperDegSeq,
          paperCRSection47ConstructorLowerDegSeq,
          paperCRSection47NumericUpperDegSeq, D])
      (by
        intro j hj
        rfl)
      (by
        dsimp [lowerSeq, paperCRSection47ConstructorLowerDegSeq,
          paperCRSection47NumericLowerDegSeq, D])
      (by
        simpa [dimSeq, B] using hdimPrefix)
      (by
        simpa [dimSeq, B] using hcritDim)
      (by
        simpa [dimSeq] using hdimPos)
      (by
        intro j hj
        dsimp [lowerSeq, dimSeq, paperCRSection47ConstructorLowerDegSeq,
          paperCRSection47NumericLowerDegSeq, D])
      i hiCrit
  simpa [D, dimSeq, lowerSeq, upperSeq] using hgap

/-- Positive-prefix §4.7 power-gap theorem for the exact §4.6 recurrence.

This is the form, used by the constructor, of the paper's lower/upper ratio
calculation before the critical index.  The exact digit-height recurrence
first feeds Equation (4.24)'s lower-product envelope; after the initial
lower-degree factor is pulled out, the remaining constant-length product is
sub-`β`, so the asymptotic initial separation implies every Proposition 4.19
`powerGap` obligation in the positive prefix. -/
theorem PaperCRLemma33AsymptoticRegime.exists_positivePrefix_powerGaps_of_powerDigitRecurrence
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (N : ℕ) (hN : N < paperCRSection47CriticalIndex hasymp.beta)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {upper denom dim lowerDeg : ℕ → ℕ},
        upper 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        (∀ j : ℕ, j < N → upper (j + 1) = upper j / denom j) →
        (∀ j : ℕ, j < N →
          denom j =
            paperCRSection47PowerBaseForDim (lowerDeg j)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
              (paperCRSection47PowerDigitHeight (lowerDeg j)
                  ((prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) →
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ i : ℕ, i < N → (dim i : ℝ) ≤ B) →
        (∀ i : ℕ, i < N →
          lowerDeg (i + 1) =
            dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) →
        ∀ i : ℕ, i < N →
          dim i *
              paperCRSection47PowerDigitHeight (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1) ≤
            upper i /
              (paperCRSection47PowerBaseForDim (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
                (paperCRSection47PowerDigitHeight (lowerDeg i)
                  ((prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) := by
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let η : ℝ := paperCRSection47TailEnvelopeExponent hasymp.beta
  let Bexp : ℝ := (N + 1 : ℝ)
  rcases hasymp.exists_positivePrefix_lowerProduct_subbeta
      N hN (B := B) hB with
    ⟨qProduct, hqProduct⟩
  rcases hasymp.exists_gaps_of_polylog_subexp_lowerProductEnvelope
      (N := N) (A := 2) (B := Bexp) (p := 0) (η := η)
      (by
        simpa [η] using
          paperCRSection47TailEnvelopeExponent_lt_beta hasymp.beta_lt_one) with
    ⟨qGap, hqGap⟩
  refine ⟨max qProduct qGap, ?_⟩
  intro hlarge upper denom dim lowerDeg hupper_zero hupper_succ hdenom
    hlower_zero hdim hlower_succ i hi
  have hlargeProduct : qProduct ≤ (Fintype.card F : ℝ) :=
    (le_max_left qProduct qGap).trans hlarge
  have hlargeGap : qGap ≤ (Fintype.card F : ℝ) :=
    (le_max_right qProduct qGap).trans hlarge
  have hlower_prefix :
      ∀ i : ℕ, i < N →
        lowerDeg (i + 1) ≤
          dim i * D.dim *
            (paperCRSection47PowerBase (lowerDeg i) D.dim - 1) := by
    intro i hi
    exact
      paperCRSection47PowerDigitHeight_succ_le_dim_successor
        (lowerDeg := lowerDeg) (dim := dim) (i := i) (Ddim := D.dim)
        (by simpa [D] using hasymp.prodCheckDim_pos)
        (by simpa [D] using le_of_eq (hlower_succ i hi))
  have hproduct_subbeta :
      ∀ i : ℕ, i < N →
        (((lowerDeg (i + 1) *
              (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
          2 *
            Real.exp
              ((N + 1 : ℝ) *
                (Real.log (baseline.inputSize : ℝ)) ^ η) *
            (D.lowerDeg : ℝ) := by
    intro i hi
    simpa [D, η] using
      hqProduct hlargeProduct hlower_zero hdim hlower_prefix i hi
  have hproduct_gap :
      ∀ i : ℕ, i < N →
        (((lowerDeg (i + 1) *
              (∏ j ∈ Finset.range (i + 1), (lowerDeg j + 1)) : ℕ) : ℝ)) ≤
          2 * (Real.log (baseline.inputSize : ℝ)) ^ (0 : ℝ) *
            Real.exp (Bexp * (Real.log (baseline.inputSize : ℝ)) ^ η) *
            (D.lowerDeg : ℝ) := by
    intro i hi
    simpa [Bexp, D, mul_assoc] using hproduct_subbeta i hi
  simpa [D, η, Bexp] using
    hqGap hlargeGap hupper_zero hupper_succ hdenom hlower_succ
      hproduct_gap i hi

/-- Current-round form of the positive-prefix §4.7 gap theorem.

The recursive CR constructor needs the Proposition 4.19 gap for round `i`
before it can build `R_{i+1}`.  This theorem restates the
positive-prefix product-envelope theorem in that induction-friendly form: if
the exact §4.6 lower/upper recurrences are known through the current round and
`i+1` is still before the critical index, then the current `powerGap`
obligation follows above the same kind of finite large-field threshold. -/
theorem PaperCRLemma33AsymptoticRegime.exists_positivePrefix_powerGap_at_of_powerDigitRecurrence
    {baseline : GapQSBaseline F}
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (i : ℕ) (hi : i + 1 < paperCRSection47CriticalIndex hasymp.beta)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {upper denom dim lowerDeg : ℕ → ℕ},
        upper 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg →
        (∀ j : ℕ, j ≤ i → upper (j + 1) = upper j / denom j) →
        (∀ j : ℕ, j ≤ i →
          denom j =
            paperCRSection47PowerBaseForDim (lowerDeg j)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
              (paperCRSection47PowerDigitHeight (lowerDeg j)
                  ((prodCheckDomain F baseline.Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) →
        lowerDeg 0 =
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        (∀ j : ℕ, j ≤ i → (dim j : ℝ) ≤ B) →
        (∀ j : ℕ, j ≤ i →
          lowerDeg (j + 1) =
            dim j *
              paperCRSection47PowerDigitHeight (lowerDeg j)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
              (paperCRSection47PowerBaseForDim (lowerDeg j)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) →
        dim i *
            paperCRSection47PowerDigitHeight (lowerDeg i)
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) *
            (paperCRSection47PowerBaseForDim (lowerDeg i)
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1) ≤
          upper i /
            (paperCRSection47PowerBaseForDim (lowerDeg i)
              ((prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
              (paperCRSection47PowerDigitHeight (lowerDeg i)
                ((prodCheckDomain F baseline.Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) - 1)) := by
  rcases
      hasymp.exists_positivePrefix_powerGaps_of_powerDigitRecurrence
        (N := i + 1) hi (B := B) hB with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge upper denom dim lowerDeg hupper_zero hupper_succ hdenom
    hlower_zero hdim hlower_succ
  exact
    hq₀ hlarge hupper_zero
      (fun j hj => hupper_succ j (by omega))
      (fun j hj => hdenom j (by omega))
      hlower_zero
      (fun j hj => hdim j (by omega))
      (fun j hj => hlower_succ j (by omega))
      i (by omega)

/-- The active SubSp domain used by the first §4.5 composition round has
positive lower degree, so the paper linearization extension is applicable. -/
theorem firstCompositionSpDomain_lowerDeg_ge_one
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    1 ≤ (SubspaceVsPoint.spDomain F
      ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
      D.lowerDeg D.upperDeg D.lower_le_upper).lowerDeg := by
  intro hwin D
  simpa [D, hwin] using
    prodCheckDomain_lowerDeg_ge_one F baseline.Ψ.d hcard

/-- The paper linearization extension applied after the first concrete
SubSp-composition round.  This names the active domain used by
the next §4.6 power-substitution round. -/
noncomputable def firstCompositionLinearizationExtension
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    Domain.PaperExtension F :=
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  Extensions.paperLinearizationExtension
    (SubspaceVsPoint.spDomain F
      ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
      D.lowerDeg D.upperDeg D.lower_le_upper)
    (firstCompositionSpDomain_lowerDeg_ge_one baseline hcard)

/-- The active domain after the first concrete SubSp-composition round and
linearization. -/
noncomputable def firstCompositionLinearizedActiveDomain
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    Domain F :=
  (firstCompositionLinearizationExtension baseline hcard).dom_out

/-- After the first concrete composition round is linearized, the active
domain has lower degree exactly one. -/
@[simp] theorem firstCompositionLinearizedActiveDomain_lowerDeg
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    (firstCompositionLinearizedActiveDomain baseline hcard).lowerDeg = 1 := by
  rfl

/-- After the first concrete composition round is linearized, the active
domain has upper degree exactly one. -/
@[simp] theorem firstCompositionLinearizedActiveDomain_upperDeg
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    (firstCompositionLinearizedActiveDomain baseline hcard).upperDeg = 1 := by
  rfl

/-- The first linearized active-domain lower-degree digit obligation is just
`2 ≤ b^t`.  This is the first concrete instance of the §4.6 digit schedule. -/
theorem firstCompositionLinearizedActiveDomain_digits_iff
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {b t : ℕ} :
    (firstCompositionLinearizedActiveDomain baseline hcard).lowerDeg + 1 ≤ b ^ t ↔
      2 ≤ b ^ t := by
  simp

/-- The dimension of the first linearized active domain is the exact
Proposition 4.20 binomial dimension for monomials of total degree at most the
product-check lower degree on the post-composition chart. -/
@[simp] theorem firstCompositionLinearizedActiveDomain_dim
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    (firstCompositionLinearizedActiveDomain baseline hcard).dim =
      Extensions.linDim D.lowerDeg
        ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3) := by
  intro hwin D
  let S := SubspaceVsPoint.spDomain F
    ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
    D.lowerDeg D.upperDeg D.lower_le_upper
  have hS := firstCompositionSpDomain_lowerDeg_ge_one baseline hcard
  exact Extensions.paperLinearizationExtension_dom_out_dim S hS

/-- The exact Lemma 4.2 SP-base numeric inputs extracted from the paper's
Claim 3.4/CR regime and the product-check degree window.

The first two inequalities are the Raz--Safra/MR threshold and raw-chart loss
recorded in the fixed SP thresholds; the final square-gap input
`r/|F| ≤ ρ²/4` is the proved §5 product-check degree-window estimate
`prodCheckDomain_spBaseFieldGap_eighth`. -/
theorem spBaseInputs_of_thresholds
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {C c : ℝ}
    (hregime : PaperSPThresholds baseline hcard C c) :
    C * RazSafra.rs97ErrorScalePlus (F := F)
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg
        c <
        claim34ReaderRho F ∧
      1 / (Fintype.card F : ℝ) ≤
        (claim34ReaderRho F) ^ ((1 : ℝ) / 3) ∧
      (((prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤
        (claim34ReaderRho F) ^ (2 : ℕ) / 4 := by
  refine ⟨hregime.threshold, ?_, ?_⟩
  · have hqpos : 0 < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hhalf :
        1 / (Fintype.card F : ℝ) ≤ 2 / (Fintype.card F : ℝ) := by
      exact div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hqpos.le
    exact hhalf.trans hregime.rawLoss
  · simpa [claim34ReaderRho] using
      prodCheckDomain_spBaseFieldGap_eighth F baseline.Ψ.d hcard

/-- Specialization to the original CR regime interface. -/
theorem paperCRThresholdRegime_spBaseInputs
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    C * RazSafra.rs97ErrorScalePlus (F := F)
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg
        c <
        claim34ReaderRho F ∧
      1 / (Fintype.card F : ℝ) ≤
        (claim34ReaderRho F) ^ ((1 : ℝ) / 3) ∧
      (((prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤
        (claim34ReaderRho F) ^ (2 : ℕ) / 4 :=
  spBaseInputs_of_thresholds (F := F) baseline hcard (hregime.toSPThresholds hconstants)

/-- The product-check domain is exactly the full-cube SP domain with the same
dimension and degree window. This identifies §5.6's
product-check domain notation and §4.2's SP-reader domain notation. -/
theorem prodCheckDomain_eq_spDomain
    (d : ℕ)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊) :
    prodCheckDomain F d hwin =
      SubspaceVsPoint.spDomain F (d + d)
        ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊
        ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊
        hwin := by
  rfl

/-- In the first §4.5 CR composition round, the inner SP reader evaluates the
`k` active-read points touched by the outer local reader inside a
`k + 2`-dimensional active domain. The local SP API writes the same dimension
as `(k - 1) + 3` because its concrete sampler is parameterized by
codimension-one subspaces plus three free coordinates. -/
theorem productCheckFirstCompositionActiveDim_eq (n : ℕ) :
    ((productCheckQueryArity n - 1) + 3) = productCheckQueryArity n + 2 := by
  have hk := productCheckQueryArity_pos n
  omega

/-- The §4.1 SP base reader family used as `R₀` by the product-check
specialization of the CR constructor. It targets the canonical tuple
`prodCheckFinQueryPoint baseline.Ψ e` for each product-check equation `e`. -/
noncomputable abbrev prodCheckSPBaseReaderFamily
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :=
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
    (F := F)
    (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
    (d := D.dim)
    (k := productCheckQueryArity baseline.queryArity)
    (s := D.lowerDeg)
    (r := D.upperDeg)
    (productCheckQueryArity_pos baseline.queryArity)
    D.lower_le_upper
    (fun e i x => prodCheckFinQueryPoint (hwin := hwin) baseline.Ψ e i x)

/-- The concrete SP-reader base round `R₀` for the product-check domain and
the canonical product-check tuple. This is the §4.7 statement that the CR
constructor starts by applying the SP constructor to the current domain and
query tuple, specialized to the §5.6 product-check domain. -/
theorem spBaseActiveSound_of_thresholds
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {C c : ℝ}
    (hregime : PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
      ((SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (F := F)
        (d := D.dim)
        (k := productCheckQueryArity baseline.queryArity)
        (s := D.lowerDeg)
        (r := D.upperDeg)
        (productCheckQueryArity_pos baseline.queryArity)
        D.lower_le_upper
        (fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)).toData e).ActiveSound
          (claim34ReaderRho F)
          (C * (claim34ReaderRho F) ^ ((1 : ℝ) / 3) +
            SubspaceVsPoint.Claims.claim413PlaneSlack F) := by
  classical
  intro hwin D
  have hdim : 3 ≤ D.dim := by
    simpa [D, hwin] using hregime.spBaseDim
  have hq : 1 < (Fintype.card F : ℝ) :=
    prodCheck_fieldCard_gt_one_of_card_eighth_gt_two F hcard
  have hqpos : 0 < (Fintype.card F : ℝ) := by
    linarith
  have hρpos : 0 < claim34ReaderRho F := by
    unfold claim34ReaderRho
    exact Real.rpow_pos_of_pos hqpos _
  have hρle : claim34ReaderRho F ≤ 1 := by
    unfold claim34ReaderRho
    exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (by norm_num)
  rcases spBaseInputs_of_thresholds
      baseline hcard hregime with
    ⟨hthreshold, hrawLoss, hfield⟩
  have hthreshold' :
      C * RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c <
        claim34ReaderRho F := by
    simpa [D, hwin] using hthreshold
  have hfield' :
      ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤
        (claim34ReaderRho F) ^ (2 : ℕ) / 4 := by
    simpa [D, hwin] using hfield
  exact
    SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_activeSound_of_dim_ge_three
      hconstants hdim
      (productCheckQueryArity_pos baseline.queryArity)
      D.lower_le_upper
      (fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
      (claim34ReaderRho F) hρpos hρle hqpos hthreshold' hrawLoss hfield'

/-- Specialization to the original CR regime interface. -/
theorem paperCRThresholdRegime_spBaseActiveSound
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
      ((SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (F := F)
        (d := D.dim)
        (k := productCheckQueryArity baseline.queryArity)
        (s := D.lowerDeg)
        (r := D.upperDeg)
        (productCheckQueryArity_pos baseline.queryArity)
        D.lower_le_upper
        (fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)).toData e).ActiveSound
          (claim34ReaderRho F)
          (C * (claim34ReaderRho F) ^ ((1 : ℝ) / 3) +
            SubspaceVsPoint.Claims.claim413PlaneSlack F) :=
  spBaseActiveSound_of_thresholds (F := F) baseline hcard (hregime.toSPThresholds hconstants) hconstants

/-- The product-check SP base round in the exact CR error-rate normalization.

Lemma 4.2 gives the base SP reader error
`C * ρ^(1/3) + claim413PlaneSlack F`.  For the paper's product-check choice
`ρ = |F|^{-1/8}`, the Claim 4.13 coupling slack is absorbed by the
large-field regime as `claim413PlaneSlack F ≤ 7 * ρ^(1/3)`, so the concrete
base round is `(ρ, (C + 7) * ρ^crExponent 0)`-sound. This is the
base case of the CR induction in §4.6/§4.7. -/
theorem spBaseCRErrorRateSound_of_thresholds
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {C c : ℝ}
    (hregime : PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
      ((SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (F := F)
        (d := D.dim)
        (k := productCheckQueryArity baseline.queryArity)
        (s := D.lowerDeg)
        (r := D.upperDeg)
        (productCheckQueryArity_pos baseline.queryArity)
        D.lower_le_upper
        (fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)).toData e).ActiveSound
          (claim34ReaderRho F)
          ((C + 7) * (claim34ReaderRho F) ^ crExponent 0) := by
  classical
  intro hwin D
  have hsound :=
    spBaseActiveSound_of_thresholds baseline hcard hregime hconstants
  rcases spBaseInputs_of_thresholds
      baseline hcard hregime with
    ⟨_, hrawLoss, _⟩
  have hinv :
      (Fintype.card F : ℝ)⁻¹ ≤
        (claim34ReaderRho F) ^ ((1 : ℝ) / 3) := by
    simpa [one_div] using hrawLoss
  have hslack :
      SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        7 * (claim34ReaderRho F) ^ ((1 : ℝ) / 3) := by
    exact (SubspaceVsPoint.Claims.claim413PlaneSlack_le_seven_inv_card (F := F)).trans
      (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 7))
  have hε :
      C * (claim34ReaderRho F) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        (C + 7) * (claim34ReaderRho F) ^ crExponent 0 := by
    rw [crExponent_zero]
    nlinarith
  intro e A hA
  exact (hsound e A hA).trans hε

/-- Specialization to the original CR regime interface. -/
theorem paperCRThresholdRegime_spBaseCRErrorRateSound
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
      ((SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily
        (F := F)
        (d := D.dim)
        (k := productCheckQueryArity baseline.queryArity)
        (s := D.lowerDeg)
        (r := D.upperDeg)
        (productCheckQueryArity_pos baseline.queryArity)
        D.lower_le_upper
        (fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)).toData e).ActiveSound
          (claim34ReaderRho F)
          ((C + 7) * (claim34ReaderRho F) ^ crExponent 0) :=
  spBaseCRErrorRateSound_of_thresholds (F := F) baseline hcard (hregime.toSPThresholds hconstants) hconstants

/-- The concrete product-check SP base reader syntax, in the exact form needed
to start the CR constructor.

This records the §4.1 SP reader generated for every product-check
equation: it targets the canonical tuple, has one consistency equation per
local sample, each local test touches at most two pre-final variables, each
evaluator touches one pre-final variable, and it satisfies the CR base
error-rate bound proved from Lemma 4.2. It also records that original domain
points are represented by the shared auxiliary point variable itself, which is
the representation tie used by the later CR constructor. -/
theorem spBaseCRErrorRateSyntax_of_thresholds
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {C c : ℝ}
    (hregime : PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    let R := prodCheckSPBaseReaderFamily baseline hcard
    (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (x : Fin D.dim → F),
          (R.toData e).domainVarAux x = x)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1)),
          (R.localTests e ω).length ≤ 1)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (L : LinearForm F
          (LinearActiveReadVar
            (SubspaceVsPoint.SubSpActiveRead F D.dim
              (productCheckQueryArity baseline.queryArity - 1))
            (Fin D.dim → F))),
          L ∈ R.localTests e ω → L.support.card ≤ 2)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (i : Fin (productCheckQueryArity baseline.queryArity)),
          (R.evaluators e ω i).support.card ≤ 1)
      ∧
      ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
        (R.toData e).ActiveSound
          (claim34ReaderRho F)
          ((C + 7) * (claim34ReaderRho F) ^ crExponent 0) := by
  classical
  intro hwin D R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i
    rfl
  · intro e x
    rfl
  · intro e ω
    exact
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTests_length_le
        (F := F)
        (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω
  · intro e ω L hL
    exact
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTest_support_card
        (F := F)
        (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω L hL
  · intro e ω i
    have hcard_eval :=
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_evaluator_support_card
        (F := F)
        (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω i
    exact hcard_eval.le
  · exact spBaseCRErrorRateSound_of_thresholds
      baseline hcard hregime hconstants

/-- Specialization to the original CR regime interface. -/
theorem paperCRThresholdRegime_spBaseCRErrorRateSyntax
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    let R := prodCheckSPBaseReaderFamily baseline hcard
    (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (x : Fin D.dim → F),
          (R.toData e).domainVarAux x = x)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1)),
          (R.localTests e ω).length ≤ 1)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (L : LinearForm F
          (LinearActiveReadVar
            (SubspaceVsPoint.SubSpActiveRead F D.dim
              (productCheckQueryArity baseline.queryArity - 1))
            (Fin D.dim → F))),
          L ∈ R.localTests e ω → L.support.card ≤ 2)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (i : Fin (productCheckQueryArity baseline.queryArity)),
          (R.evaluators e ω i).support.card ≤ 1)
      ∧
      ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
        (R.toData e).ActiveSound
          (claim34ReaderRho F)
          ((C + 7) * (claim34ReaderRho F) ^ crExponent 0) :=
  spBaseCRErrorRateSyntax_of_thresholds (F := F) baseline hcard (hregime.toSPThresholds hconstants) hconstants

/-- Base case of the §4.7 CR-soundness induction, expressed in the same
`crErrorConst`/`crExponent` normalization as the recursive extension and
composition rounds. This is still the concrete Lemma 4.2 product-check SP
reader, with no soundness bound taken as a hypothesis. -/
theorem spBaseCRRateSyntax_of_thresholds
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {C c Cp : ℝ}
    (hregime : PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    let R := prodCheckSPBaseReaderFamily baseline hcard
    (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (x : Fin D.dim → F),
          (R.toData e).domainVarAux x = x)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1)),
          (R.localTests e ω).length ≤ 1)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (L : LinearForm F
          (LinearActiveReadVar
            (SubspaceVsPoint.SubSpActiveRead F D.dim
              (productCheckQueryArity baseline.queryArity - 1))
            (Fin D.dim → F))),
          L ∈ R.localTests e ω → L.support.card ≤ 2)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (i : Fin (productCheckQueryArity baseline.queryArity)),
          (R.evaluators e ω i).support.card ≤ 1)
      ∧
      ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
        (R.toData e).ActiveSound
          (claim34ReaderRho F)
          (crErrorConst (C + 7) Cp 0 *
            (claim34ReaderRho F) ^ crExponent 0) := by
  classical
  intro hwin D R
  rcases
      spBaseCRErrorRateSyntax_of_thresholds
        (F := F) baseline hcard hregime hconstants with
    ⟨hxs, hdomain, hlocal, hsupport, heval, hsound⟩
  refine ⟨hxs, hdomain, hlocal, hsupport, heval, ?_⟩
  intro e
  simpa [crErrorConst_zero] using hsound e

/-- Specialization to the original CR regime interface. -/
theorem paperCRThresholdRegime_spBaseCRRateSyntax
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c Cp : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    let R := prodCheckSPBaseReaderFamily baseline hcard
    (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (x : Fin D.dim → F),
          (R.toData e).domainVarAux x = x)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1)),
          (R.localTests e ω).length ≤ 1)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (L : LinearForm F
          (LinearActiveReadVar
            (SubspaceVsPoint.SubSpActiveRead F D.dim
              (productCheckQueryArity baseline.queryArity - 1))
            (Fin D.dim → F))),
          L ∈ R.localTests e ω → L.support.card ≤ 2)
      ∧
      (∀ (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (i : Fin (productCheckQueryArity baseline.queryArity)),
          (R.evaluators e ω i).support.card ≤ 1)
      ∧
      ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
        (R.toData e).ActiveSound
          (claim34ReaderRho F)
          (crErrorConst (C + 7) Cp 0 *
            (claim34ReaderRho F) ^ crExponent 0) :=
  spBaseCRRateSyntax_of_thresholds (F := F) baseline hcard (hregime.toSPThresholds hconstants) (Cp := Cp) hconstants

/-- The concrete SubSp inner readers used by the first §4.5 composition round
satisfy the Lemma 4.2 soundness bound at the paper's inner threshold
`ρ' = ε₀^(3/4)`.

This is the product-check specialization of the generic CR inner-reader
threshold transfer: the threshold/raw-loss/field-gap inputs are derived from
the fixed SP thresholds, and the Claim 4.13 chart slack is absorbed into the
same `C + 7` constant used by the base round. -/
theorem firstCompositionInnerSubSpSound_of_thresholds
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {C c : ℝ}
    (hregime : PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c)
    (hinnerBaseRate_le_one :
      crErrorConst (C + 7) (C + 7) 0 *
          (claim34ReaderRho F) ^ crExponent 0 ≤ 1)
    (hinnerDim_le_productDim :
      productCheckQueryArity baseline.queryArity + 2 ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    ∀
      (_ : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : SubspaceVsPoint.SubSpThree F D.dim
        (productCheckQueryArity baseline.queryArity - 1)),
        (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
          (Nat.succ_pos (productCheckQueryArity baseline.queryArity))
          D.lower_le_upper
          (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedInnerXs
            (F := F) (productCheckQueryArity_pos baseline.queryArity) ω)).ActiveSound
          (firstCompositionInnerRho F C)
          ((C + 7) *
            (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3)) := by
  classical
  intro hwin D
  have hCpos : 0 < C := hconstants.1
  have hqpos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hinnerRho_pos : 0 < firstCompositionInnerRho F C := by
    unfold firstCompositionInnerRho
    exact Real.rpow_pos_of_pos
      (crErrorRate_pos (ρ := claim34ReaderRho F)
        (A₀ := C + 7) (Cp := C + 7) (claim34ReaderRho_pos F)
        (by linarith) (by linarith) 0) _
  have hinnerRho_le_one : firstCompositionInnerRho F C ≤ 1 :=
    firstCompositionInnerRho_le_one_of_baseRate_le_one
      F hCpos hinnerBaseRate_le_one
  rcases spBaseInputs_of_thresholds
      baseline hcard hregime with
    ⟨hthresholdBase, hrawLossBase, hfieldBase⟩
  have hinnerRawLoss :
      1 / (Fintype.card F : ℝ) ≤
        (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3) :=
    firstCompositionInnerRawLoss_of_spBaseRawLoss F hCpos hrawLossBase
  have hinnerDim :
      3 ≤ ((productCheckQueryArity baseline.queryArity - 1) + 3) := by
    have hk := productCheckQueryArity_pos baseline.queryArity
    omega
  have hinnerThreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
          ((productCheckQueryArity baseline.queryArity - 1) + 3) D.upperDeg c <
        firstCompositionInnerRho F C := by
    have hinnerDim_le_productDim' :
        ((productCheckQueryArity baseline.queryArity - 1) + 3) ≤ D.dim := by
      rw [productCheckFirstCompositionActiveDim_eq]
      simpa [D, hwin] using hinnerDim_le_productDim
    have hthresholdBase' :
        C * RazSafra.rs97ErrorScalePlus (F := F) D.dim D.upperDeg c <
          claim34ReaderRho F := by
      simpa [D, hwin] using hthresholdBase
    exact firstCompositionInnerThreshold_of_spBaseThreshold
      F hCpos hinnerDim_le_productDim' hthresholdBase'
  have hinnerField :
      ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤
        (firstCompositionInnerRho F C) ^ (2 : ℕ) / 4 := by
    have hfieldBase' :
        ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤
          (claim34ReaderRho F) ^ (2 : ℕ) / 4 := by
      simpa [D, hwin] using hfieldBase
    exact firstCompositionInnerFieldGap_of_spBaseFieldGap F hCpos hfieldBase'
  have hslack :
      SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        7 * (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3) := by
    have hinnerRawLoss' :
        (Fintype.card F : ℝ)⁻¹ ≤
          (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3) := by
      simpa [one_div] using hinnerRawLoss
    exact (SubspaceVsPoint.Claims.claim413PlaneSlack_le_seven_inv_card
      (F := F)).trans
      (mul_le_mul_of_nonneg_left hinnerRawLoss' (by norm_num : (0 : ℝ) ≤ 7))
  have hbudget :
      C * (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        (C + 7) *
          (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3) := by
    nlinarith [hslack]
  exact
    crSubSpInnerActiveSound_of_threshold
      (F0 := F)
      (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (Local := SubspaceVsPoint.SubSpThree F D.dim
        (productCheckQueryArity baseline.queryArity - 1))
      (d := (productCheckQueryArity baseline.queryArity - 1) + 3)
      (t := productCheckQueryArity baseline.queryArity + 1)
      (s := D.lowerDeg) (r := D.upperDeg)
      (C := C) (c := c) (Cp := C + 7)
      (ρ₀ := firstCompositionInnerRho F C)
      hconstants hinnerDim (Nat.succ_pos _) D.lower_le_upper
      (fun _e ω =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedInnerXs
          (F := F) (productCheckQueryArity_pos baseline.queryArity) ω)
      hinnerRho_pos hinnerRho_le_one hqpos hinnerThreshold hinnerRawLoss
      hinnerField hbudget

/-- Specialization to the original CR regime interface. -/
theorem paperCRThresholdRegime_firstCompositionInnerSubSpSound
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c)
    (hinnerBaseRate_le_one :
      crErrorConst (C + 7) (C + 7) 0 *
          (claim34ReaderRho F) ^ crExponent 0 ≤ 1)
    (hinnerDim_le_productDim :
      productCheckQueryArity baseline.queryArity + 2 ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    ∀
      (_ : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : SubspaceVsPoint.SubSpThree F D.dim
        (productCheckQueryArity baseline.queryArity - 1)),
        (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
          (Nat.succ_pos (productCheckQueryArity baseline.queryArity))
          D.lower_le_upper
          (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedInnerXs
            (F := F) (productCheckQueryArity_pos baseline.queryArity) ω)).ActiveSound
          (firstCompositionInnerRho F C)
          ((C + 7) *
            (firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3)) :=
  firstCompositionInnerSubSpSound_of_thresholds (F := F) baseline hcard (hregime.toSPThresholds hconstants) hconstants
    hinnerBaseRate_le_one hinnerDim_le_productDim

/-- The square field-gap input for Lemma 4.21 in the first §4.5 composition
round, derived directly from the product-check paper regime.

This is the square-gap companion to
`paperCRThresholdRegime_firstCompositionInnerSubSpSound`: both are consequences
of the same Lemma 4.2 threshold hypotheses, not extra inputs. -/
theorem firstCompositionSquareGap_of_thresholds
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    {C c : ℝ}
    (hregime : PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    4 * (((SubspaceVsPoint.spDomain F
        ((productCheckQueryArity baseline.queryArity - 1) + 3)
        D.lowerDeg D.upperDeg D.lower_le_upper).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤
      (firstCompositionInnerRho F C) ^ 2 := by
  classical
  intro hwin D
  rcases spBaseInputs_of_thresholds
      baseline hcard hregime with
    ⟨_hthresholdBase, _hrawLossBase, hfieldBase⟩
  have hfieldBase' :
      ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤
        (claim34ReaderRho F) ^ (2 : ℕ) / 4 := by
    simpa [D, hwin] using hfieldBase
  have hinnerField :
      ((D.upperDeg : ℝ) / (Fintype.card F : ℝ)) ≤
        (firstCompositionInnerRho F C) ^ (2 : ℕ) / 4 :=
    firstCompositionInnerFieldGap_of_spBaseFieldGap F hconstants.1 hfieldBase'
  simp only [SubspaceVsPoint.spDomain_upperDeg]
  nlinarith [hinnerField]

/-- Specialization to the original CR regime interface. -/
theorem paperCRThresholdRegime_firstCompositionSquareGap
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    4 * (((SubspaceVsPoint.spDomain F
        ((productCheckQueryArity baseline.queryArity - 1) + 3)
        D.lowerDeg D.upperDeg D.lower_le_upper).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤
      (firstCompositionInnerRho F C) ^ 2 :=
  firstCompositionSquareGap_of_thresholds (F := F) baseline hcard (hregime.toSPThresholds hconstants) hconstants

/-- The restricted equation system underlying the structured product-check
baseline. This is exactly the Section 5 system, not a separate assumption. -/
def Sys_baseline (baseline : GapQSBaseline F) : RestrictedEqSystem F :=
  prodCheckInputSystem baseline.Ψ

instance eqIdxFintype (baseline : GapQSBaseline F) :
    Fintype baseline.Sys_baseline.EqIdx :=
  prodCheckInputSystem.instFintypeEqIdx baseline.Ψ

/-- Lemma 3.1 / Section 5 far-ness transport for the cleaned representation,
from the explicit NO-instance premise on the structured product-check system
used by Claim 3.4. -/
theorem structuredProductCheck_far (baseline : GapQSBaseline F)
    (baseline_far : ∀ a : (prodCheckInputSystem baseline.Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) :
    ∀ a : (prodCheckInputSystem baseline.Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ) :=
  baseline_far

/-- The same far-ness transport stated through the `Sys_baseline` abbreviation. -/
theorem sysBaseline_far (baseline : GapQSBaseline F)
    (baseline_far : ∀ a : (prodCheckInputSystem baseline.Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) :
    letI : Fintype baseline.Sys_baseline.EqIdx := baseline.eqIdxFintype
    ∀ a : baseline.Sys_baseline.Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ) := by
  exact baseline_far

/-- Lemma 3.1 / Section 5 YES transport into the concrete product-check
system. A fully satisfying structured baseline assignment, together with the
paper's good-assignment representation carried by `complete_good`, extends to
a fully satisfying assignment of the product-check system. -/
theorem productCheck_complete_of_sysBaseline_complete
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (a : baseline.Sys_baseline.Assignment)
    (ha : a.satFrac = 1) :
    ∃ a_out :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).Assignment,
      a_out.satFrac = 1 := by
  classical
  obtain ⟨k, f, hk, hI, hrep⟩ := baseline.complete_good a ha
  obtain ⟨_, hfull⟩ :=
    satFrac_eq_one_elim (Sys := baseline.Sys_baseline) a ha
  have hsat : ∀ e, a.satisfies baseline.Sys_baseline e := by
    intro e
    exact hfull e
  have hk_single : (k : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) := by
    have hcast : ((k * 1 + k * 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      simp only [mul_one, Nat.cast_add]
      ring
    rw [hcast] at hk
    have hk_nonneg : (0 : ℝ) ≤ k := by positivity
    nlinarith
  exact prodCheckSystem_satFrac_one_of_inputComplete baseline.Ψ
    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard) a hsat f
    (prodCheckDomain_double_degree_le_upper_of_degree_le_eighth
      F baseline.Ψ.d hcard hk_single)
    hI hrep

/-- Lemma 3.1 / Section 5 YES transport into the low-degree product-check
table used by the CR/LDF-reader encoding. This is the paper's constructive
completeness path before the table is extended to reader representation
variables. -/
theorem productCheck_lowDegreeTable_of_sysBaseline_complete
    (baseline : GapQSBaseline F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (a : baseline.Sys_baseline.Assignment)
    (ha : a.satFrac = 1) :
    ∃ g : LDF F
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg,
      ∀ e :
        (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
        (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
          (fun _ : Unit =>
            g.ofLE
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
          (fun _ => 0) = 0 := by
  classical
  obtain ⟨k, f, hk, hI, hrep⟩ := baseline.complete_good a ha
  obtain ⟨_, hfull⟩ :=
    satFrac_eq_one_elim (Sys := baseline.Sys_baseline) a ha
  have hsat : ∀ e, a.satisfies baseline.Sys_baseline e := by
    intro e
    exact hfull e
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  have hkLower : k * 1 + k * 1 ≤ D.lowerDeg :=
    prodCheckDomain_double_degree_le_lower_of_double_degree_le_eighth
      F baseline.Ψ.d hcard hk
  have hk_single : (k : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) := by
    have hcast : ((k * 1 + k * 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      simp only [mul_one, Nat.cast_add]
      ring
    rw [hcast] at hk
    have hk_nonneg : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hkUpper : k * 1 + k * 1 ≤ D.upperDeg :=
    prodCheckDomain_double_degree_le_upper_of_degree_le_eighth
      F baseline.Ψ.d hcard hk_single
  let g : LDF F D.dim D.lowerDeg := (f.doubleProduct).ofLE hkLower
  refine ⟨g, ?_⟩
  intro e
  have hbase :=
    prodCheckSystem_complete baseline.Ψ hwin f hkUpper hI
      (by
        intro e'
        have := hfull e'
        change baseline.Ψ.rawEval e' a.core = 0 at this
        rw [show (fun v => f.eval (baseline.Ψ.xPt v)) = a.core from funext hrep]
        exact this)
      (fun _ => 0) e
  rcases e with ⟨ψ, ⟨x₁, x₂⟩, ⟨lam0, lam1⟩⟩
  show lam0 * baseline.Ψ.arithEval ψ (g.ofLE D.lower_le_upper) +
      lam1 * ((g.ofLE D.lower_le_upper).eval (pairPoint x₁ baseline.Ψ.xI) *
        (g.ofLE D.lower_le_upper).eval (pairPoint x₂ baseline.Ψ.xI) -
        (g.ofLE D.lower_le_upper).eval (pairPoint x₁ x₂)) = 0
  change lam0 * baseline.Ψ.arithEval ψ ((f.doubleProduct).ofLE hkUpper) +
      lam1 * (((f.doubleProduct).ofLE hkUpper).eval (pairPoint x₁ baseline.Ψ.xI) *
        ((f.doubleProduct).ofLE hkUpper).eval (pairPoint x₂ baseline.Ψ.xI) -
        ((f.doubleProduct).ofLE hkUpper).eval (pairPoint x₁ x₂)) = 0 at hbase
  simp only [g, LDF.ofLE_eval] at hbase ⊢
  exact hbase

end GapQSBaseline

local instance spRandActiveReadDecidableEqClaim34 {F : Type} {d k : ℕ} :
    DecidableEq (SubspaceVsPoint.SPRandActiveRead F d k) :=
  Classical.decEq _

local instance spRandDecidableEqClaim34 {F : Type} {d k : ℕ} :
    DecidableEq (SubspaceVsPoint.SPRand F d k) :=
  Classical.decEq _

/-! ### The Lemma 3.3 output and Claim 3.4 -/

/-- **DFKRS Lemma 3.3, concrete product-check tuple output.**

This structure is produced by the constructor theorems below, not taken as a hypothesis.
It records exactly what the CR/LDF-reader constructor generates for the concrete `prodCheckSystem`
equations: one common local-reader index type, one concrete variable-target
reader whose tuple is the canonical product-check query tuple, and the numerical
parameters needed by Claim 3.4. -/
structure PaperClaim34GeneratedReaderOutput
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) where
  /-- The common local-reader index set produced by the constructor. -/
  Local : Type
  /-- The local-reader set is finite. -/
  localFintype : Fintype Local
  /-- The local-reader set is nonempty, so the plugged system has a nonempty
  averaging space. -/
  localNonempty : Nonempty Local
  /-- The shared representation-variable type for all generated readers. -/
  Var : Type
  /-- Representation variables have decidable equality so local linear forms
  have finite supports. -/
  varDecidableEq : DecidableEq Var
  /-- The shared representation variable for an original domain-table point. -/
  domainVar :
    (Fin
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim → F) → Var
  /-- The generated fixed-tuple concrete reader for each product-check
  equation. This is the direct Definition 3.2 constructor output. -/
  reader :
    (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
    ConcreteTupleReader
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      Local (productCheckQueryArity baseline.queryArity)
  /-- Each fixed reader embeds into the shared representation-variable space. -/
  varEmb : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
    (reader e).Var ↪ Var
  /-- Reader-local domain variables are identified with the shared domain-table
  variables. -/
  varEmb_domain : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (x : Fin
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim → F),
      varEmb e ((reader e).domainVar x) = domainVar x
  /-- The shared YES-side encoding assignment for all representation variables. -/
  encoding :
    LDF F
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
      Var → F
  /-- The shared encoding restricts to each generated reader's encoding. -/
  encoding_emb : ∀
    (f : LDF F
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (v : (reader e).Var),
      encoding f (varEmb e v) = (reader e).encoding f v
  /-- Each generated fixed reader evaluates the exact tuple of product-check
  points used by its substituted equation. -/
  hxs : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (i : Fin (productCheckQueryArity baseline.queryArity)),
      (reader e).xs i = prodCheckFinQueryPoint baseline.Ψ e i
  /-- A uniform bound on the number of linear equations in each local reader.
  This is the concrete Definition 3.2 "constant number of conjunctions" datum
  for the generated CR reader family. -/
  localTestCountBound : ℕ
  /-- Every generated local reader has at most `localTestCountBound` linear
  equations. -/
  localTestCountBound_spec : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local),
      ((reader e).localTests ω).length ≤ localTestCountBound
  /-- A uniform bound on the number of representation variables touched by any
  one generated linear equation or evaluator. -/
  localReadSupportBound : ℕ
  /-- Every generated local-test equation touches at most
  `localReadSupportBound` representation variables. -/
  localTestSupportBound : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local) (L : LinearForm F (reader e).Var),
      L ∈ (reader e).localTests ω → L.support.card ≤ localReadSupportBound
  /-- Every generated evaluator touches at most `localReadSupportBound`
  representation variables. -/
  evaluatorSupportBound : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
      ((reader e).evaluators ω i).support.card ≤ localReadSupportBound
  /-- The reader threshold `ρ`. -/
  ρ : ℝ
  /-- The reader error budget `ε`. -/
  ε : ℝ
  /-- The Claim 3.4 exponent `α`. -/
  α : ℝ
  ρ_pos : 0 < ρ
  ρ_le_one : ρ ≤ 1
  /-- The concrete Lemma 3.3 per-equation soundness guarantee for each fixed
  generated reader. Claim 3.4 averages this over the outer product-check
  equation index after assembling the shared target reader. -/
  readerSound : letI : Fintype Local := localFintype
    ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
        (reader e).isSound ρ ε
  /-- The paper's Claim 4.14 square-gap condition in the product-check domain. -/
  squareGap :
    4 * (((prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
      (Fintype.card F : ℝ)) ≤ ρ ^ 2
  /-- The Section 5 recovery threshold is below the Claim 3.4 random-reassignment
  margin. -/
  threshold :
    prodCheckRecoveryThreshold F ≤
      (ρ / 3) * ((Fintype.card F : ℝ) ^ (-α) - ε)
  α_pos : 0 < α
  α_lt58 : α < 5 / 8

/-- Each fixed generated Lemma 3.3 reader touches only a bounded number of
representation variables in one local-reader conjunction. -/
theorem PaperClaim34GeneratedReaderOutput.localReaderSupport_card_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (out : PaperClaim34GeneratedReaderOutput F hcard baseline)
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : out.Local) :
    ((out.reader e).localReaderSupport ω).card ≤
      (out.localTestCountBound + productCheckQueryArity baseline.queryArity) *
        out.localReadSupportBound := by
  exact ConcreteTupleReader.localReaderSupport_card_le (out.reader e) ω
    (out.localTestCountBound_spec e ω)
    (fun L hL => out.localTestSupportBound e ω L hL)
    (fun i => out.evaluatorSupportBound e ω i)

/-- The concrete plugged system for any fixed generated reader records the
exact local-reader support size as its core dependency metadata. -/
theorem PaperClaim34GeneratedReaderOutput.concreteClaim34System_coreDep_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (out : PaperClaim34GeneratedReaderOutput F hcard baseline)
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ψ' : out.Local → ((out.reader e).Var → F) → Prop)
    (ω : (concreteClaim34System (out.reader e) ψ').EqIdx) :
    (concreteClaim34System (out.reader e) ψ').coreDep ω =
      ((out.reader e).localReaderSupport ω).card := rfl

/-- Therefore every equation in the concrete plugged system for a fixed
generated reader has bounded core dependency. This is the fixed-reader
Definition 3.2 constant-access conclusion exposed by the Lemma 3.3 output
bundle. -/
theorem PaperClaim34GeneratedReaderOutput.concreteClaim34System_coreDep_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (out : PaperClaim34GeneratedReaderOutput F hcard baseline)
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ψ' : out.Local → ((out.reader e).Var → F) → Prop)
    (ω : (concreteClaim34System (out.reader e) ψ').EqIdx) :
    (concreteClaim34System (out.reader e) ψ').coreDep ω ≤
      (out.localTestCountBound + productCheckQueryArity baseline.queryArity) *
        out.localReadSupportBound := by
  rw [out.concreteClaim34System_coreDep_eq e ψ' ω]
  exact out.localReaderSupport_card_le e ω

/-- Package a concrete sound tuple-reader family with the square-gap and
recovery-threshold bounds required by Claim 3.4. -/
noncomputable def paperClaim34GeneratedReaderOutput_of_soundReaderFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {Local Var : Type} [Fintype Local] [Nonempty Local] [DecidableEq Var]
    (domainVar :
      (Fin
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim → F) → Var)
    (reader :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
      ConcreteTupleReader
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        Local (productCheckQueryArity baseline.queryArity))
    (varEmb : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
      (reader e).Var ↪ Var)
    (varEmb_domain : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (x : Fin
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim → F),
        varEmb e ((reader e).domainVar x) = domainVar x)
    (encoding :
      LDF F
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        Var → F)
    (encoding_emb : ∀
      (f : LDF F
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (v : (reader e).Var),
        encoding f (varEmb e v) = (reader e).encoding f v)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        (reader e).xs i = prodCheckFinQueryPoint baseline.Ψ e i)
    (localTestCountBound : ℕ)
    (localTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        ((reader e).localTests ω).length ≤ localTestCountBound)
    (localReadSupportBound : ℕ)
    (localTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (reader e).Var),
        L ∈ (reader e).localTests ω → L.support.card ≤ localReadSupportBound)
    (evaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        ((reader e).evaluators ω i).support.card ≤ localReadSupportBound)
    (ρ ε α : ℝ)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (reader e).isSound
            ρ ε)
    (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hsquare : 4 * (((prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤ ρ ^ 2)
    (hthreshold : prodCheckRecoveryThreshold F ≤
      (ρ / 3) * ((Fintype.card F : ℝ) ^ (-α) - ε))
    (hα_pos : 0 < α) (hα_lt : α < 5 / 8) :
    PaperClaim34GeneratedReaderOutput F hcard baseline := by
  classical
  refine
    { Local := Local
      localFintype := inferInstance
      localNonempty := inferInstance
      Var := Var
      varDecidableEq := inferInstance
      domainVar := domainVar
      reader := reader
      varEmb := varEmb
      varEmb_domain := varEmb_domain
      encoding := encoding
      encoding_emb := encoding_emb
      hxs := hxs
      localTestCountBound := localTestCountBound
      localTestCountBound_spec := localTestCountBound_spec
      localReadSupportBound := localReadSupportBound
      localTestSupportBound := localTestSupportBound
      evaluatorSupportBound := evaluatorSupportBound
      ρ := ρ
      ε := ε
      α := α
      ρ_pos := hρ_pos
      ρ_le_one := hρ_le_one
      readerSound := readerSound
      squareGap := hsquare
      threshold := hthreshold
      α_pos := hα_pos
      α_lt58 := hα_lt }

/-- Build the generated reader at the original eighth-power rate. -/
noncomputable def paperClaim34GeneratedReaderOutput_of_readerFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ)
    {Local Var : Type} [Fintype Local] [Nonempty Local] [DecidableEq Var]
    (domainVar :
      (Fin
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim → F) → Var)
    (reader :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
      ConcreteTupleReader
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        Local (productCheckQueryArity baseline.queryArity))
    (varEmb : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
      (reader e).Var ↪ Var)
    (varEmb_domain : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (x : Fin
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim → F),
        varEmb e ((reader e).domainVar x) = domainVar x)
    (encoding :
      LDF F
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        Var → F)
    (encoding_emb : ∀
      (f : LDF F
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (v : (reader e).Var),
        encoding f (varEmb e v) = (reader e).encoding f v)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        (reader e).xs i = prodCheckFinQueryPoint baseline.Ψ e i)
    (localTestCountBound : ℕ)
    (localTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        ((reader e).localTests ω).length ≤ localTestCountBound)
    (localReadSupportBound : ℕ)
    (localTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (reader e).Var),
        L ∈ (reader e).localTests ω → L.support.card ≤ localReadSupportBound)
    (evaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        ((reader e).evaluators ω i).support.card ≤ localReadSupportBound)
    (ε : ℝ)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (reader e).isSound
            ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ε)
    (hε : ε ≤ (1 / 4) *
      ((Fintype.card F : ℝ) ^ (-crClaim34Alpha K))) :
    PaperClaim34GeneratedReaderOutput F hcard baseline :=
  paperClaim34GeneratedReaderOutput_of_soundReaderFamily
    F hcard baseline domainVar reader varEmb varEmb_domain encoding encoding_emb hxs
    localTestCountBound localTestCountBound_spec localReadSupportBound localTestSupportBound
    evaluatorSupportBound (GapQSBaseline.claim34ReaderRho F) ε (crClaim34Alpha K) readerSound
    (GapQSBaseline.claim34ReaderRho_pos F) (GapQSBaseline.claim34ReaderRho_le_one F)
    (prodCheckDomain_squareGap_eighth F baseline.Ψ.d hcard)
    (prodCheckRecoveryThreshold_le_eighthClaim34Margin F hcard K hε)
    (crClaim34Alpha_pos K) (crClaim34Alpha_lt_five_eighth K)

/-- Build the Lemma 3.3 output bundle from a concrete reader
family whose soundness is already in the CR constructor's explicit
`A_K · ρ^{crExponent K}` form.

This is the numerical step from Section 4.7 to Claim 3.4: the only
extra field-size obligation is the paper's hidden-constant absorption
`4 A_K ≤ |F|^α`, made exact here. -/
noncomputable def paperClaim34GeneratedReaderOutput_of_crReaderFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp : ℝ}
    {Local Var : Type} [Fintype Local] [Nonempty Local] [DecidableEq Var]
    (domainVar :
      (Fin
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim → F) → Var)
    (reader :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
      ConcreteTupleReader
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        Local (productCheckQueryArity baseline.queryArity))
    (varEmb : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
      (reader e).Var ↪ Var)
    (varEmb_domain : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (x : Fin
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim → F),
        varEmb e ((reader e).domainVar x) = domainVar x)
    (encoding :
      LDF F
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg →
        Var → F)
    (encoding_emb : ∀
      (f : LDF F
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg)
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (v : (reader e).Var),
        encoding f (varEmb e v) = (reader e).encoding f v)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        (reader e).xs i = prodCheckFinQueryPoint baseline.Ψ e i)
    (localTestCountBound : ℕ)
    (localTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        ((reader e).localTests ω).length ≤ localTestCountBound)
    (localReadSupportBound : ℕ)
    (localTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (reader e).Var),
        L ∈ (reader e).localTests ω → L.support.card ≤ localReadSupportBound)
    (evaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        ((reader e).evaluators ω i).support.card ≤ localReadSupportBound)
    (hAbs :
      4 * crErrorConst A₀ Cp K ≤
        (Fintype.card F : ℝ) ^ crClaim34Alpha K)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (reader e).isSound
            ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8))
            (crErrorConst A₀ Cp K *
              ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ crExponent K)) :
    PaperClaim34GeneratedReaderOutput F hcard baseline := by
  classical
  refine paperClaim34GeneratedReaderOutput_of_readerFamily
    F hcard baseline K domainVar reader varEmb varEmb_domain
    encoding encoding_emb hxs localTestCountBound localTestCountBound_spec
    localReadSupportBound localTestSupportBound evaluatorSupportBound
    (crErrorConst A₀ Cp K *
      ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ crExponent K)
    readerSound ?_
  exact crErrorRate_le_claim34_quarter_of_absorption
    (Fintype.card F : ℝ) K (by exact_mod_cast Fintype.card_pos) hAbs

/-- Build the Lemma 3.3 output bundle from the concrete final
active-read family produced just before the paper's last §4.6 coefficient
replacement.

This specializes the generic CR finalization API to the product-check Claim 3.4
setting: the shared representation-variable space is
`LinearCoeffVar d Aux`, original domain-table variables live in the auxiliary
side, and each fixed-tuple reader is obtained by replacing active reads
`G[u]` with `G⁰ + ∑ᵢ Gⁱuᵢ`. -/
noncomputable def paperClaim34GeneratedReaderOutput_of_sharedLinearActiveReadFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp : ℝ}
    {Local Read Aux : Type} [Fintype Local] [Nonempty Local]
    [DecidableEq Read] [DecidableEq Aux] (d : ℕ)
    (R : ConcreteTupleReader.SharedLinearActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) d Read Aux)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (preLocalTestCountBound : ℕ)
    (preLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ preLocalTestCountBound)
    (preSupportBound : ℕ)
    (preLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
        L ∈ R.localTests e ω → L.support.card ≤ preSupportBound)
    (preEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ preSupportBound)
    (hAbs :
      4 * crErrorConst A₀ Cp K ≤
        (Fintype.card F : ℝ) ^ crClaim34Alpha K)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (R.toData e).ActiveSound
            ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8))
            (crErrorConst A₀ Cp K *
              ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ crExponent K)) :
    PaperClaim34GeneratedReaderOutput F hcard baseline := by
  classical
  refine paperClaim34GeneratedReaderOutput_of_crReaderFamily
    F hcard baseline K
    (fun x => LinearCoeffVar.aux (d := d) (R.domainVarAux x))
    (fun e => R.finalizedReader e)
    (fun _ => Function.Embedding.refl _)
    ?_ (fun f => linearCoeffEncoding (R.activeEncoding f) (R.auxEncoding f))
    ?_ ?_ preLocalTestCountBound ?_ (preSupportBound * (d + 1)) ?_ ?_
    hAbs ?_
  · intro e x
    rfl
  · intro f e v
    rfl
  · intro e i
    rw [ConcreteTupleReader.SharedLinearActiveReadTupleFamily.finalizedReader_xs]
    exact hxs e i
  · intro e ω
    rw [ConcreteTupleReader.SharedLinearActiveReadTupleFamily.finalizedReader_localTests_length]
    exact preLocalTestCountBound_spec e ω
  · intro e ω L hL
    exact
      R.finalizedReader_localTest_support_card_le preLocalTestSupportBound hL
  · intro e ω i
    exact
      R.finalizedReader_evaluator_support_card_le preEvaluatorSupportBound e ω i
  · intro e
    exact R.finalizedReader_isSound_of_activeSound readerSound e

/-- Replace the final active reads by a block of linear coefficients for
each active domain, retaining the soundness rate and charging the coefficient
blocks to the support bound. -/
noncomputable def paperClaim34GeneratedReaderOutput_of_soundSharedMultiLinearActiveReadFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {Local Act Read Aux : Type} [Fintype Local] [Nonempty Local]
    [DecidableEq Act] [DecidableEq Read] [DecidableEq Aux] (d : ℕ)
    (R : ConcreteTupleReader.SharedMultiLinearActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) d Act Read Aux)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (preLocalTestCountBound : ℕ)
    (preLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ preLocalTestCountBound)
    (preSupportBound : ℕ)
    (preLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
        L ∈ R.localTests e ω → L.support.card ≤ preSupportBound)
    (preEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ preSupportBound)
    (ρ ε α : ℝ)
    (readerSound : ∀ e, (R.toData e).ActiveSound ρ ε)
    (hρpos : 0 < ρ) (hρle : ρ ≤ 1)
    (hsquare : 4 * (((prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
        (Fintype.card F : ℝ)) ≤ ρ ^ 2)
    (hthreshold : prodCheckRecoveryThreshold F ≤
      (ρ / 3) * ((Fintype.card F : ℝ) ^ (-α) - ε))
    (hαpos : 0 < α) (hαlt : α < 5 / 8) :
    PaperClaim34GeneratedReaderOutput F hcard baseline := by
  classical
  refine paperClaim34GeneratedReaderOutput_of_soundReaderFamily
    F hcard baseline
    (fun x => ConcreteTupleReader.MultiLinearCoeffVar.aux
      (d := d) (Act := Act) (R.domainVarAux x))
    (fun e => R.finalizedReader e)
    (fun _ => Function.Embedding.refl _)
    ?_ (fun f => ConcreteTupleReader.multiLinearCoeffEncoding
      (R.activeEncoding f) (R.auxEncoding f))
    ?_ ?_ preLocalTestCountBound ?_ (preSupportBound * (d + 1)) ?_ ?_
    ρ ε α ?_ hρpos hρle hsquare hthreshold hαpos hαlt
  · intro e x
    rfl
  · intro f e v
    rfl
  · intro e i
    rw [ConcreteTupleReader.SharedMultiLinearActiveReadTupleFamily.finalizedReader_xs]
    exact hxs e i
  · intro e ω
    rw [ConcreteTupleReader.SharedMultiLinearActiveReadTupleFamily.finalizedReader_localTests_length]
    exact preLocalTestCountBound_spec e ω
  · intro e ω L hL
    exact
      R.finalizedReader_localTest_support_card_le preLocalTestSupportBound hL
  · intro e ω i
    exact
      R.finalizedReader_evaluator_support_card_le preEvaluatorSupportBound e ω i
  · intro e
    exact R.finalizedReader_isSound_of_activeSound readerSound e

/-- Finalize the shared reader at the original eighth-power rate. -/
noncomputable def paperClaim34GeneratedReaderOutput_of_sharedMultiLinearActiveReadFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp : ℝ}
    {Local Act Read Aux : Type} [Fintype Local] [Nonempty Local]
    [DecidableEq Act] [DecidableEq Read] [DecidableEq Aux] (d : ℕ)
    (R : ConcreteTupleReader.SharedMultiLinearActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) d Act Read Aux)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (preLocalTestCountBound : ℕ)
    (preLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ preLocalTestCountBound)
    (preSupportBound : ℕ)
    (preLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
        L ∈ R.localTests e ω → L.support.card ≤ preSupportBound)
    (preEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ preSupportBound)
    (hAbs :
      4 * crErrorConst A₀ Cp K ≤
        (Fintype.card F : ℝ) ^ crClaim34Alpha K)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (R.toData e).ActiveSound
            ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8))
            (crErrorConst A₀ Cp K *
              ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ crExponent K)) :
    PaperClaim34GeneratedReaderOutput F hcard baseline := by
  have hε := crErrorRate_le_claim34_quarter_of_absorption (A₀ := A₀) (Cp := Cp)
    (Fintype.card F : ℝ) K (by exact_mod_cast Fintype.card_pos) hAbs
  exact paperClaim34GeneratedReaderOutput_of_soundSharedMultiLinearActiveReadFamily
    F hcard baseline d R hxs preLocalTestCountBound preLocalTestCountBound_spec
    preSupportBound preLocalTestSupportBound preEvaluatorSupportBound
    (GapQSBaseline.claim34ReaderRho F) _ (crClaim34Alpha K) readerSound
    (GapQSBaseline.claim34ReaderRho_pos F) (GapQSBaseline.claim34ReaderRho_le_one F)
    (prodCheckDomain_squareGap_eighth F baseline.Ψ.d hcard)
    (prodCheckRecoveryThreshold_le_eighthClaim34Margin F hcard K hε)
    (crClaim34Alpha_pos K) (crClaim34Alpha_lt_five_eighth K)

/-- Build the Lemma 3.3 output bundle from a concrete restricted
active-read family whose active domain has already been linearized.

This is the product-check version of the final §4.6 step for the
`SharedActiveReadTupleFamily` syntax: the lower-degree equality
turns good active encodings into degree-`≤ 1` LDFs, the upper-degree equality
turns feasible active assignments into degree-`≤ 1` assignments, and the
proved many-active coefficient replacement then supplies the concrete Claim 3.4
reader family. -/
noncomputable def paperClaim34GeneratedReaderOutput_of_sharedLinearizedActiveReadFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp : ℝ}
    {ADom : Domain F} (hlower : ADom.lowerDeg = 1) (hupper : ADom.upperDeg = 1)
    {Local Act Read Aux : Type} [Fintype Local] [Nonempty Local]
    [DecidableEq Act] [DecidableEq Read] [DecidableEq Aux]
    (R : SharedActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      ADom
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) Act Read Aux)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (preLocalTestCountBound : ℕ)
    (preLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ preLocalTestCountBound)
    (preSupportBound : ℕ)
    (preLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
        L ∈ R.localTests e ω → L.support.card ≤ preSupportBound)
    (preEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ preSupportBound)
    (hAbs :
      4 * crErrorConst A₀ Cp K ≤
        (Fintype.card F : ℝ) ^ crClaim34Alpha K)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (R.toData e).ActiveSound
            ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8))
            (crErrorConst A₀ Cp K *
              ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ crExponent K)) :
    PaperClaim34GeneratedReaderOutput F hcard baseline := by
  classical
  refine paperClaim34GeneratedReaderOutput_of_sharedMultiLinearActiveReadFamily
    F hcard baseline K ADom.dim (R.toSharedMultiLinear hlower)
    ?_ preLocalTestCountBound ?_ preSupportBound ?_ ?_ hAbs ?_
  · intro e i
    exact hxs e i
  · intro e ω
    exact preLocalTestCountBound_spec e ω
  · intro e ω L hL
    exact preLocalTestSupportBound e ω L hL
  · intro e ω i
    exact preEvaluatorSupportBound e ω i
  · exact SharedActiveReadTupleFamily.toSharedMultiLinear_activeSound
      R hlower hupper readerSound

/-- Build the Lemma 3.3 output after one paper extension
whose output active domain is linear.

This is the final-linearization wiring used by the CR constructor: local tests,
evaluators, target tuples, and supports are unchanged by Definition 4.17
extension; soundness is transported by Proposition 4.18; the resulting
already-linear restricted active-reader family is then finalized by §4.6. -/
noncomputable def paperClaim34GeneratedReaderOutput_of_extendedLinearizedActiveReadFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp : ℝ}
    (E : Domain.PaperExtension F)
    (hlower : E.dom_out.lowerDeg = 1) (hupper : E.dom_out.upperDeg = 1)
    {Local Act Read Aux : Type} [Fintype Local] [Nonempty Local]
    [DecidableEq Act] [DecidableEq Read] [DecidableEq Aux]
    (R : SharedActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      E.dom_in
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) Act Read Aux)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (preLocalTestCountBound : ℕ)
    (preLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ preLocalTestCountBound)
    (preSupportBound : ℕ)
    (preLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
        L ∈ R.localTests e ω → L.support.card ≤ preSupportBound)
    (preEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ preSupportBound)
    (hAbs :
      4 * crErrorConst A₀ Cp K ≤
        (Fintype.card F : ℝ) ^ crClaim34Alpha K)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (R.toData e).ActiveSound
            ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8))
            (crErrorConst A₀ Cp K *
              ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ crExponent K)) :
    PaperClaim34GeneratedReaderOutput F hcard baseline := by
  classical
  refine paperClaim34GeneratedReaderOutput_of_sharedLinearizedActiveReadFamily
    F hcard baseline K hlower hupper (SharedActiveReadTupleFamily.extendActive E R)
    ?_ preLocalTestCountBound ?_ preSupportBound ?_ ?_ hAbs ?_
  · intro e i
    exact hxs e i
  · intro e ω
    exact preLocalTestCountBound_spec e ω
  · intro e ω L hL
    exact preLocalTestSupportBound e ω L hL
  · intro e ω i
    exact preEvaluatorSupportBound e ω i
  · exact SharedActiveReadTupleFamily.extendActive_activeSound E R readerSound

/-- **DFKRS Lemma 3.3, pre-final active-read constructor output.**

This is the concrete output of the CR/LDF-reader constructor immediately before
the paper's final §4.6 coefficient replacement
`G[u] ↦ G⁰ + ∑ᵢ Gⁱuᵢ`. It is a conclusion of the constructor theorems, not an
assumption: the constructor produces one shared local-reader index set, one
shared auxiliary representation, the shared family of active domains, and for
every product-check equation the pre-final active-read tuple reader evaluating
the canonical tuple `prodCheckFinQueryPoint`.

The final coefficient replacement, support accounting, and Claim 3.4 numerical
bookkeeping are proved below from this bundle. -/
structure PaperClaim34SharedLinearActiveReadOutput
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (ρ : ℝ := GapQSBaseline.claim34ReaderRho F) where
  /-- The constant-depth CR iteration count. -/
  K : ℕ
  /-- Base soundness constant from the SP reader. -/
  A₀ : ℝ
  /-- Constant accumulated by the composition steps. -/
  Cp : ℝ
  /-- The shared local-reader index set produced by the constructor. -/
  Local : Type
  localFintype : Fintype Local
  localNonempty : Nonempty Local
  /-- Active linear domains present immediately before the final §4.6 coefficient
  replacement. Each active domain gets its own coefficient block
  `G⁰, G¹, ..., Gᵈ`. -/
  Act : Type
  actDecidableEq : DecidableEq Act
  /-- Pre-final active read codes. -/
  Read : Type
  readDecidableEq : DecidableEq Read
  /-- Shared auxiliary representation variables, including the original domain
  table variables. -/
  Aux : Type
  auxDecidableEq : DecidableEq Aux
  /-- Dimension of the final linear active domain before coefficient
  replacement. -/
  d : ℕ
  /-- The shared family of pre-final active-read tuple readers. -/
  R : ConcreteTupleReader.SharedMultiLinearActiveReadTupleFamily
    (prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
    (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
    Local (productCheckQueryArity baseline.queryArity) d Act Read Aux
  /-- Each equation-reader targets the exact tuple of product-check points
  specified by §3.2 before the reader is plugged into the equation. -/
  hxs : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (i : Fin (productCheckQueryArity baseline.queryArity)),
      R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i
  /-- A uniform bound on the number of pre-final local-test equations. -/
  preLocalTestCountBound : ℕ
  preLocalTestCountBound_spec : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local),
      (R.localTests e ω).length ≤ preLocalTestCountBound
  /-- A uniform bound on pre-final local-test and evaluator supports. -/
  preSupportBound : ℕ
  preLocalTestSupportBound : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
      L ∈ R.localTests e ω → L.support.card ≤ preSupportBound
  preEvaluatorSupportBound : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
      (R.evaluators e ω i).support.card ≤ preSupportBound
  /-- The restricted pre-final active-reader soundness before §4.6 coefficient
  replacement: active tables must be induced by degree-`≤ 1` LDFs, exactly as
  in the paper's active-domain reader model. -/
  readerSound :
    letI : Fintype Local := localFintype
    let : DecidableEq Act := actDecidableEq
    let : DecidableEq Read := readDecidableEq
    let : DecidableEq Aux := auxDecidableEq
    ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
        (R.toData e).ActiveSound
          ρ
          (crErrorConst A₀ Cp K *
            ρ ^ crExponent K)

/-- Package an already-linear restricted active-reader family as the
pre-final Lemma 3.3 constructor output.

This is the pre-final analogue of
`paperClaim34GeneratedReaderOutput_of_sharedLinearizedActiveReadFamily`: it
does not perform Claim 3.4 finalization, but records the concrete family exactly
at the point just before the §4.6 coefficient replacement. -/
noncomputable def paperClaim34SharedLinearActiveReadOutput_of_sharedLinearizedActiveReadFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) (A₀ Cp : ℝ) {ρ : ℝ}
    {ADom : Domain F} (hlower : ADom.lowerDeg = 1) (hupper : ADom.upperDeg = 1)
    {Local Act Read Aux : Type} [Fintype Local] [Nonempty Local]
    [DecidableEq Act] [DecidableEq Read] [DecidableEq Aux]
    (R : SharedActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      ADom
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) Act Read Aux)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (preLocalTestCountBound : ℕ)
    (preLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ preLocalTestCountBound)
    (preSupportBound : ℕ)
    (preLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
        L ∈ R.localTests e ω → L.support.card ≤ preSupportBound)
    (preEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ preSupportBound)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (R.toData e).ActiveSound
            ρ
            (crErrorConst A₀ Cp K *
              ρ ^ crExponent K)) :
    PaperClaim34SharedLinearActiveReadOutput F hcard baseline ρ := by
  classical
  let Rlin := R.toSharedMultiLinear hlower
  refine
    { K := K
      A₀ := A₀
      Cp := Cp
      Local := Local
      localFintype := inferInstance
      localNonempty := inferInstance
      Act := Act
      actDecidableEq := inferInstance
      Read := Read
      readDecidableEq := inferInstance
      Aux := Aux
      auxDecidableEq := inferInstance
      d := ADom.dim
      R := Rlin
      hxs := ?_
      preLocalTestCountBound := preLocalTestCountBound
      preLocalTestCountBound_spec := ?_
      preSupportBound := preSupportBound
      preLocalTestSupportBound := ?_
      preEvaluatorSupportBound := ?_
      readerSound := ?_ }
  · intro e i
    exact hxs e i
  · intro e ω
    exact preLocalTestCountBound_spec e ω
  · intro e ω L hL
    exact preLocalTestSupportBound e ω L hL
  · intro e ω i
    exact preEvaluatorSupportBound e ω i
  · exact SharedActiveReadTupleFamily.toSharedMultiLinear_activeSound
      R hlower hupper readerSound

/-- Package a restricted active-reader family after one paper
extension whose output active domain is linear as the pre-final Lemma 3.3
constructor output. -/
noncomputable def paperClaim34SharedLinearActiveReadOutput_of_extendedLinearizedActiveReadFamily
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) (A₀ Cp : ℝ)
    (E : Domain.PaperExtension F)
    (hlower : E.dom_out.lowerDeg = 1) (hupper : E.dom_out.upperDeg = 1)
    {Local Act Read Aux : Type} [Fintype Local] [Nonempty Local]
    [DecidableEq Act] [DecidableEq Read] [DecidableEq Aux]
    (R : SharedActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      E.dom_in
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) Act Read Aux)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (preLocalTestCountBound : ℕ)
    (preLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ preLocalTestCountBound)
    (preSupportBound : ℕ)
    (preLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
        L ∈ R.localTests e ω → L.support.card ≤ preSupportBound)
    (preEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ preSupportBound)
    (readerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (R.toData e).ActiveSound
            ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8))
            (crErrorConst A₀ Cp K *
              ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ crExponent K)) :
    PaperClaim34SharedLinearActiveReadOutput F hcard baseline :=
  paperClaim34SharedLinearActiveReadOutput_of_sharedLinearizedActiveReadFamily
    F hcard baseline K A₀ Cp hlower hupper
    (SharedActiveReadTupleFamily.extendActive E R)
    hxs preLocalTestCountBound preLocalTestCountBound_spec preSupportBound
    preLocalTestSupportBound preEvaluatorSupportBound
    (SharedActiveReadTupleFamily.extendActive_activeSound E R readerSound)

/-- Package one §4.5 composition round, followed by the final §4.6
linearization extension, as a pre-final Claim 3.4 constructor output.

This is the product-check specialization of the paper step
`R_i' -> R_{i+1}` at the last CR round: active reads of the current restricted
reader are replaced by canonical SP local readers, the Lemma 4.21 error
recurrence advances `K` to `K+1`, and the resulting active SP domain is
linearized so the coefficient replacement can be applied to it. -/
noncomputable def paperClaim34SharedLinearActiveReadOutput_of_composedFinalLinearization
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp : ℝ}
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    {d t s r : ℕ} (hsr : s ≤ r)
    (hlinLower : 1 ≤ (SubspaceVsPoint.spDomain F (t + 2) s r hsr).lowerDeg)
    {Local ActOut ReadOut AuxOut : Type}
    [Fintype Local] [Nonempty Local] [Fintype ActOut]
    [Nonempty (SubspaceVsPoint.CanonicalFixedTupleSPRand F d)]
    [DecidableEq Local] [DecidableEq ActOut] [DecidableEq ReadOut]
    [DecidableEq AuxOut]
    (R : SharedActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (SubspaceVsPoint.spDomain F d s r hsr)
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) ActOut ReadOut AuxOut)
    (xsInner :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
        Local → Fin t → Fin d → F)
    (outerAct :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
        Local → ActOut)
    (readIndex :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local),
          {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local) (read : ReadOut)
        (_ : (R.toData e).outerReadUsed ω read),
          R.readAct e read = outerAct e ω)
    (hreadPoint :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local) (read : ReadOut)
        (h : (R.toData e).outerReadUsed ω read),
          xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (outerLocalTestCountBound : ℕ)
    (outerLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ outerLocalTestCountBound)
    (outerSupportBound : ℕ)
    (outerLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests e ω → L.support.card ≤ outerSupportBound)
    (outerEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ outerSupportBound)
    (houterSound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
        (R.toData e).ActiveSound
          (GapQSBaseline.claim34ReaderRho F)
          (crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K))
    (hinnerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local),
          (SubspaceVsPoint.concreteCanonicalFixedTupleSPActiveReadData hsr
            (xsInner e ω)).ActiveSound
            ((crErrorConst A₀ Cp K *
                (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
              ((3 : ℝ) / 4))
            (Cp *
              ((crErrorConst A₀ Cp K *
                  (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
                ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)))
    (hsquare :
      4 * (((SubspaceVsPoint.spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    PaperClaim34SharedLinearActiveReadOutput F hcard baseline := by
  classical
  let Rcomp :=
    SubspaceVsPoint.composeActiveSPSharedFamily
      (F := F)
      (D := prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (Eq := (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
      (AuxOut := AuxOut)
      (d := d) (k := productCheckQueryArity baseline.queryArity)
      (t := t) (s := s) (r := r)
      hsr R xsInner outerAct readIndex hreadAct hreadPoint
  let E :=
    Extensions.paperLinearizationExtension
      (SubspaceVsPoint.spDomain F (t + 2) s r hsr) hlinLower
  refine
    paperClaim34SharedLinearActiveReadOutput_of_extendedLinearizedActiveReadFamily
      F hcard baseline (K + 1) A₀ Cp E rfl rfl Rcomp
      ?_ (1 + outerLocalTestCountBound) ?_ (max 2 outerSupportBound)
      ?_ ?_ ?_
  · intro e i
    exact hxs e i
  · intro e ωη
    exact
      SubspaceVsPoint.composeActiveSPSharedFamily_localTests_length_le
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (d := d) (k := productCheckQueryArity baseline.queryArity)
        (t := t) (s := s) (r := r)
        hsr R xsInner outerAct readIndex hreadAct hreadPoint
        outerLocalTestCountBound_spec e ωη.1 ωη.2
  · intro e ωη L hL
    exact
      SubspaceVsPoint.composeActiveSPSharedFamily_localTest_support_card_le_canonical
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (d := d) (k := productCheckQueryArity baseline.queryArity)
        (t := t) (s := s) (r := r)
        hsr R xsInner outerAct readIndex hreadAct hreadPoint
        outerLocalTestSupportBound hL
  · intro e ωη i
    exact
      (SubspaceVsPoint.composeActiveSPSharedFamily_evaluator_support_card_le_canonical
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (d := d) (k := productCheckQueryArity baseline.queryArity)
        (t := t) (s := s) (r := r)
        hsr R xsInner outerAct readIndex hreadAct hreadPoint
        outerEvaluatorSupportBound e ωη.1 ωη.2 i).trans
        (Nat.le_max_right 2 outerSupportBound)
  · have hqpos : 0 < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hρpos : 0 < GapQSBaseline.claim34ReaderRho F := by
      unfold GapQSBaseline.claim34ReaderRho
      exact Real.rpow_pos_of_pos hqpos _
    exact
      crComposeActiveSPSharedFamily_activeSound_step
        (F0 := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (d := d) (k := productCheckQueryArity baseline.queryArity)
        (t := t) (s := s) (r := r) (K := K)
        hsr R xsInner outerAct readIndex hreadAct hreadPoint
        hρpos.le hA₀.le hCp
        (crErrorRate_pos hρpos hA₀ hCp K)
        houterSound hinnerSound hsquare

/-- Package one §4.5 SubSp composition round, followed by
the final §4.6 linearization extension, as a pre-final Claim 3.4 constructor
output.

This is the SubSp analogue of
`paperClaim34SharedLinearActiveReadOutput_of_composedFinalLinearization`: the
inner readers are the positive-arity `SubSpThree` readers from Lemma 4.2, and
the error recurrence is the proved Lemma 4.21 SubSp family theorem. -/
noncomputable def paperClaim34SharedLinearActiveReadOutput_of_subSpComposedFinalLinearization
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp : ℝ}
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    {d t s r : ℕ} (ht : 0 < t) (hsr : s ≤ r)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F ((t - 1) + 3) s r hsr).lowerDeg)
    {Local ActOut ReadOut AuxOut : Type}
    [Fintype Local] [Nonempty Local] [Fintype ActOut]
    [Nonempty (SubspaceVsPoint.SubSpThree F d (t - 1))]
    [DecidableEq Local] [DecidableEq ActOut] [DecidableEq ReadOut]
    [DecidableEq AuxOut]
    (R : SharedActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (SubspaceVsPoint.spDomain F d s r hsr)
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) ActOut ReadOut AuxOut)
    (xsInner :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
        Local → Fin t → Fin d → F)
    (outerAct :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
        Local → ActOut)
    (readIndex :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local),
          {read : ReadOut // (R.toData e).outerReadUsed ω read} → Fin t)
    (hreadAct :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local) (read : ReadOut)
        (_ : (R.toData e).outerReadUsed ω read),
          R.readAct e read = outerAct e ω)
    (hreadPoint :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local) (read : ReadOut)
        (h : (R.toData e).outerReadUsed ω read),
          xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (outerLocalTestCountBound : ℕ)
    (outerLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ outerLocalTestCountBound)
    (outerSupportBound : ℕ)
    (outerLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests e ω → L.support.card ≤ outerSupportBound)
    (outerEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ outerSupportBound)
    (houterSound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
        (R.toData e).ActiveSound
          (GapQSBaseline.claim34ReaderRho F)
          (crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K))
    (hinnerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local),
          (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
            ht hsr (xsInner e ω)).ActiveSound
            ((crErrorConst A₀ Cp K *
                (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
              ((3 : ℝ) / 4))
            (Cp *
              ((crErrorConst A₀ Cp K *
                  (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
                ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)))
    (hsquare :
      4 * (((SubspaceVsPoint.spDomain F d s r hsr).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2) :
    PaperClaim34SharedLinearActiveReadOutput F hcard baseline := by
  classical
  let Rcomp :=
    SubspaceVsPoint.composeActiveSubSpSharedFamily
      (F := F)
      (D := prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (Eq := (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
      (AuxOut := AuxOut)
      (d := d) (k := productCheckQueryArity baseline.queryArity)
      (t := t) (s := s) (r := r)
      ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
  let E :=
    Extensions.paperLinearizationExtension
      (SubspaceVsPoint.spDomain F ((t - 1) + 3) s r hsr) hlinLower
  refine
    paperClaim34SharedLinearActiveReadOutput_of_extendedLinearizedActiveReadFamily
      F hcard baseline (K + 1) A₀ Cp E rfl rfl Rcomp
      ?_ (1 + outerLocalTestCountBound) ?_ (max 2 outerSupportBound)
      ?_ ?_ ?_
  · intro e i
    exact hxs e i
  · intro e ωη
    exact
      SubspaceVsPoint.composeActiveSubSpSharedFamily_localTests_length_le
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (d := d) (k := productCheckQueryArity baseline.queryArity)
        (t := t) (s := s) (r := r)
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
        outerLocalTestCountBound_spec e ωη.1 ωη.2
  · intro e ωη L hL
    exact
      SubspaceVsPoint.composeActiveSubSpSharedFamily_localTest_support_card_le_concrete
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (d := d) (k := productCheckQueryArity baseline.queryArity)
        (t := t) (s := s) (r := r)
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
        outerLocalTestSupportBound hL
  · intro e ωη i
    exact
      (SubspaceVsPoint.composeActiveSubSpSharedFamily_evaluator_support_card_le_concrete
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (d := d) (k := productCheckQueryArity baseline.queryArity)
        (t := t) (s := s) (r := r)
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
        outerEvaluatorSupportBound e ωη.1 ωη.2 i).trans
        (Nat.le_max_right 2 outerSupportBound)
  · have hqpos : 0 < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hρpos : 0 < GapQSBaseline.claim34ReaderRho F := by
      unfold GapQSBaseline.claim34ReaderRho
      exact Real.rpow_pos_of_pos hqpos _
    exact
      crComposeActiveSubSpSharedFamily_activeSound_step
        (F0 := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (d := d) (k := productCheckQueryArity baseline.queryArity)
        (t := t) (s := s) (r := r) (K := K)
        ht hsr R xsInner outerAct readIndex hreadAct hreadPoint
        hρpos.le hA₀.le hCp
        (crErrorRate_pos hρpos hA₀ hCp K)
        houterSound hinnerSound hsquare

/-- Package one intermediate §4.6 CR round, followed by the final
linearization extension, as a pre-final Claim 3.4 constructor output.

This is the paper step after the first composition round: apply Proposition
4.19 power-substitution to the current active domain, compose the resulting
full extension domain with the positive-arity SubSp reader from Lemma 4.2, and
then apply the final Proposition 4.20 linearization.  Unlike
`paperClaim34SharedLinearActiveReadOutput_of_subSpComposedFinalLinearization`,
the inner-reader soundness and square field-gap inputs are derived here from
the paper threshold hypotheses for the power-substituted domain. -/
noncomputable def paperClaim34SharedLinearActiveReadOutput_of_powerSubstitutionSubSpCompositionFinalLinearization
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp C c : ℝ}
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    {ADom : Domain F} {innerT b powT : ℕ}
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    (hinnerT : 0 < innerT)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F ((innerT - 1) + 3)
        (ADom.dim * powT * (b - 1))
        (ADom.upperDeg / b ^ (powT - 1)) hgap).lowerDeg)
    {Local ActOut ReadOut AuxOut : Type}
    [Fintype Local] [Nonempty Local] [Fintype ActOut]
    [Nonempty (SubspaceVsPoint.SubSpThree F (ADom.dim * powT) (innerT - 1))]
    [DecidableEq Local] [DecidableEq ActOut] [DecidableEq ReadOut]
    [DecidableEq AuxOut]
    (R : SharedActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      ADom
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) ActOut ReadOut AuxOut)
    (xsInner :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
        Local → Fin innerT → Fin (ADom.dim * powT) → F)
    (outerAct :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
        Local → ActOut)
    (readIndex :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local),
          {read : ReadOut //
            ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
              ω read} → Fin innerT)
    (hreadAct :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local) (read : ReadOut)
        (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read),
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
            outerAct e ω)
    (hreadPoint :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local) (read : ReadOut)
        (h : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read),
          xsInner e ω (readIndex e ω ⟨read, h⟩) =
            (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readPoint e read)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (outerLocalTestCountBound : ℕ)
    (outerLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ outerLocalTestCountBound)
    (outerSupportBound : ℕ)
    (outerLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests e ω → L.support.card ≤ outerSupportBound)
    (outerEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ outerSupportBound)
    (houterSound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
        (R.toData e).ActiveSound
          (GapQSBaseline.claim34ReaderRho F)
          (crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c)
    (hdim : 3 ≤ ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp K *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (ADom.dim * powT) (ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp K *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp K *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp K *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    PaperClaim34SharedLinearActiveReadOutput F hcard baseline := by
  classical
  let Rround :=
    powerSubstitutionThenComposeSubSpSharedFamily
      (F0 := F)
      (D := prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (ADom := ADom)
      (Eq := (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
      (AuxOut := AuxOut)
      (k := productCheckQueryArity baseline.queryArity)
      (b := b) (powT := powT) (innerT := innerT)
      hb hpowT_pos hdigits hgap hinnerT R xsInner outerAct readIndex
      hreadAct hreadPoint
  let E :=
    Extensions.paperLinearizationExtension
      (SubspaceVsPoint.spDomain F ((innerT - 1) + 3)
        (ADom.dim * powT * (b - 1))
        (ADom.upperDeg / b ^ (powT - 1)) hgap) hlinLower
  refine
    paperClaim34SharedLinearActiveReadOutput_of_extendedLinearizedActiveReadFamily
      F hcard baseline (K + 1) A₀ Cp E rfl rfl Rround
      ?_ (1 + outerLocalTestCountBound) ?_ (max 2 outerSupportBound)
      ?_ ?_ ?_
  · intro e i
    exact hxs e i
  · intro e ωη
    exact
      powerSubstitutionThenComposeSubSpSharedFamily_localTests_length_le
        (F0 := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (ADom := ADom)
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (k := productCheckQueryArity baseline.queryArity)
        hb hpowT_pos hdigits hgap hinnerT R xsInner outerAct readIndex
        hreadAct hreadPoint outerLocalTestCountBound_spec e ωη.1 ωη.2
  · intro e ωη L hL
    exact
      powerSubstitutionThenComposeSubSpSharedFamily_localTest_support_card_le
        (F0 := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (ADom := ADom)
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (k := productCheckQueryArity baseline.queryArity)
        hb hpowT_pos hdigits hgap hinnerT R xsInner outerAct readIndex
        hreadAct hreadPoint outerLocalTestSupportBound hL
  · intro e ωη i
    exact
      (powerSubstitutionThenComposeSubSpSharedFamily_evaluator_support_card_le
        (F0 := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (ADom := ADom)
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (k := productCheckQueryArity baseline.queryArity)
        hb hpowT_pos hdigits hgap hinnerT R xsInner outerAct readIndex
        hreadAct hreadPoint outerEvaluatorSupportBound e ωη.1 ωη.2 i).trans
        (Nat.le_max_right 2 outerSupportBound)
  · have hqpos : 0 < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hρpos : 0 < GapQSBaseline.claim34ReaderRho F := by
      unfold GapQSBaseline.claim34ReaderRho
      exact Real.rpow_pos_of_pos hqpos _
    have hroundSound :=
      crPowerSubstitutionThenComposeActiveSubSpSharedFamily_activeSound_of_threshold
        (F0 := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (ADom := ADom)
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := Local) (ActOut := ActOut) (ReadOut := ReadOut)
        (AuxOut := AuxOut)
        (k := productCheckQueryArity baseline.queryArity)
        (innerT := innerT) (K := K) (b := b) (powT := powT)
        hb hpowT_pos hdigits hgap hinnerT R xsInner outerAct readIndex
        hreadAct hreadPoint hconstants hdim hρpos.le hA₀.le hCp
        (crErrorRate_pos hρpos hA₀ hCp K)
        hinnerRho_le_one hqpos hthreshold hrawLoss hfield hbudget houterSound
    intro e
    exact hroundSound e

/-- Full-read uniformized version of the intermediate §4.6 CR round.

Unlike
`paperClaim34SharedLinearActiveReadOutput_of_powerSubstitutionSubSpCompositionFinalLinearization`,
this takes no `readIndex`/`hreadPoint` data:
the §4.5 uniformization pads every sampled local reader by the entire finite
read alphabet.  The only structural input is the paper's
invariant that every read actually used by the sampled local reader belongs to
one active domain (`hreadAct`), which CR-produced families satisfy. -/
noncomputable def paperClaim34SharedLinearActiveReadOutput_of_powerSubstitutionSubSpCompositionFinalLinearization_fullRead
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (K : ℕ) {A₀ Cp C c : ℝ}
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    {ADom : Domain F} {b powT : ℕ}
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap : ADom.dim * powT * (b - 1) ≤ ADom.upperDeg / b ^ (powT - 1))
    {Local ActOut ReadOut AuxOut : Type}
    [Fintype Local] [Nonempty Local] [Fintype ActOut]
    [Fintype ReadOut]
    [Nonempty (SubspaceVsPoint.SubSpThree F (ADom.dim * powT)
      (Fintype.card ReadOut - 1))]
    [DecidableEq Local] [DecidableEq ActOut] [DecidableEq ReadOut]
    [DecidableEq AuxOut]
    (hreadCard_pos : 0 < Fintype.card ReadOut)
    (hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F ((Fintype.card ReadOut - 1) + 3)
        (ADom.dim * powT * (b - 1))
        (ADom.upperDeg / b ^ (powT - 1)) hgap).lowerDeg)
    (R : SharedActiveReadTupleFamily
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      ADom
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
      Local (productCheckQueryArity baseline.queryArity) ActOut ReadOut AuxOut)
    (outerAct :
      (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
        Local → ActOut)
    (hreadAct :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : Local) (read : ReadOut)
        (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).toData e).outerReadUsed
          ω read),
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).readAct e read =
            outerAct e ω)
    (hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs e i = prodCheckFinQueryPoint baseline.Ψ e i)
    (outerLocalTestCountBound : ℕ)
    (outerLocalTestCountBound_spec : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local),
        (R.localTests e ω).length ≤ outerLocalTestCountBound)
    (outerSupportBound : ℕ)
    (outerLocalTestSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (L : LinearForm F (LinearActiveReadVar ReadOut AuxOut)),
        L ∈ R.localTests e ω → L.support.card ≤ outerSupportBound)
    (outerEvaluatorSupportBound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        (R.evaluators e ω i).support.card ≤ outerSupportBound)
    (houterSound : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
        (R.toData e).ActiveSound
          (GapQSBaseline.claim34ReaderRho F)
          (crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c)
    (hdim : 3 ≤ ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp K *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (ADom.dim * powT) (ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp K *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^ ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp K *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp K *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp K *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    PaperClaim34SharedLinearActiveReadOutput F hcard baseline := by
  classical
  exact
    paperClaim34SharedLinearActiveReadOutput_of_powerSubstitutionSubSpCompositionFinalLinearization
      F hcard baseline K hA₀ hCp hb hpowT_pos hdigits hgap
      hreadCard_pos hlinLower R
      (fun e _ω =>
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).fullReadXs e)
      outerAct
      (fun e ω =>
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).fullReadIndex e ω)
      hreadAct
      (fun e ω read hused =>
        (powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap R).fullReadXs_fullReadIndex
          e ω read hused)
      hxs outerLocalTestCountBound outerLocalTestCountBound_spec
      outerSupportBound outerLocalTestSupportBound outerEvaluatorSupportBound
      houterSound hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield hbudget

namespace PaperClaim34SharedLinearActiveReadOutput

/-- The Claim 3.4 numeric absorption needed after the Lemma 3.3 CR constructor
has produced its concrete hidden constants. This is intentionally not a field of
`PaperClaim34SharedLinearActiveReadOutput`: Lemma 3.3 constructs the reader
family and its `O(ρ^c)` constant, while the field-size absorption is the later
Claim 3.4 step. -/
def IsAbsorbed
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (out : PaperClaim34SharedLinearActiveReadOutput F hcard baseline) : Prop :=
  4 * crErrorConst out.A₀ out.Cp out.K ≤
    (Fintype.card F : ℝ) ^ crClaim34Alpha out.K

/-- Claim 3.4's large-field absorption, with the threshold chosen after the constants.  Once
Lemma 3.3 has produced a concrete pre-final CR reader, its constants
`A₀`, `Cp`, and `K` are fixed; therefore there is a field-cardinality
threshold beyond which the exact absorption predicate `out.IsAbsorbed` holds. -/
theorem exists_absorptionCardThreshold
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (out : PaperClaim34SharedLinearActiveReadOutput F hcard baseline) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) → out.IsAbsorbed := by
  rcases exists_claim34_absorption_threshold (A₀ := out.A₀) (Cp := out.Cp) out.K with
    ⟨q₀, hq₀⟩
  exact ⟨q₀, claim34_absorption_of_threshold_le_card F hq₀⟩

/-- Finalize the pre-final CR constructor output into the Claim
3.4 generated-reader bundle. This discharges the final §4.6 coefficient
replacement and all support accounting. The numeric absorption is supplied
explicitly as the Claim 3.4 step, rather than hidden in the Lemma 3.3
constructor output. -/
noncomputable def toGeneratedReaderOutput
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (out : PaperClaim34SharedLinearActiveReadOutput F hcard baseline)
    (hAbs : out.IsAbsorbed) :
    PaperClaim34GeneratedReaderOutput F hcard baseline := by
  classical
  letI : Fintype out.Local := out.localFintype
  let : Nonempty out.Local := out.localNonempty
  let : DecidableEq out.Act := out.actDecidableEq
  let : DecidableEq out.Read := out.readDecidableEq
  let : DecidableEq out.Aux := out.auxDecidableEq
  exact paperClaim34GeneratedReaderOutput_of_sharedMultiLinearActiveReadFamily
    F hcard baseline out.K (A₀ := out.A₀) (Cp := out.Cp) out.d out.R
    out.hxs out.preLocalTestCountBound out.preLocalTestCountBound_spec
    out.preSupportBound out.preLocalTestSupportBound
    out.preEvaluatorSupportBound hAbs out.readerSound

end PaperClaim34SharedLinearActiveReadOutput

/-- An absorbed Lemma 3.3 constructor witness: the concrete pre-final CR reader
output together with the Claim 3.4 field-size absorption for the constants it
produces. -/
def PaperClaim34AbsorbedSharedLinearActiveReadOutput
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) : Prop :=
  ∃ out : PaperClaim34SharedLinearActiveReadOutput F hcard baseline,
    out.IsAbsorbed

/-- Compose the SP base reader once and linearize at fixed SP threshold constants. -/
theorem exists_paperClaim34SharedLinearActiveReadOutput_of_firstCompositionThresholds
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c)
    (hinnerBaseRate_le_one :
      crErrorConst (C + 7) (C + 7) 0 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0 ≤ 1)
    (hinnerDim_le_productDim :
      productCheckQueryArity baseline.queryArity + 2 ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) :
    Nonempty (PaperClaim34SharedLinearActiveReadOutput F hcard baseline) := by
  classical
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  let R := GapQSBaseline.prodCheckSPBaseReaderFamily baseline hcard
  have hCpos : 0 < C := hconstants.1
  have hA₀ : 0 < C + 7 := by linarith
  have hCp : 0 ≤ C + 7 := by linarith
  have htInner : 0 < productCheckQueryArity baseline.queryArity + 1 :=
    Nat.succ_pos _
  have hDLower : 1 ≤ D.lowerDeg := by
    dsimp [D, hwin, prodCheckDomain]
    have hx_one :
        (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) := by
      linarith
    have hceil :
        (1 : ℝ) ≤
          (⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ : ℝ) :=
      hx_one.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  have hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F
        ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
        D.lowerDeg D.upperDeg D.lower_le_upper).lowerDeg := by
    simpa using hDLower
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := C + 7) hconstants with
    ⟨hxs, _hdomain, hlocal, hsupport, heval, houterSound⟩
  have hinnerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1)),
          (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
            htInner D.lower_le_upper
            (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedInnerXs
              (F := F) (productCheckQueryArity_pos baseline.queryArity) ω)).ActiveSound
            (GapQSBaseline.firstCompositionInnerRho F C)
            ((C + 7) *
              (GapQSBaseline.firstCompositionInnerRho F C) ^ ((1 : ℝ) / 3)) := by
    simpa [hwin, D] using
      GapQSBaseline.firstCompositionInnerSubSpSound_of_thresholds
        (F := F) baseline hcard hregime hconstants
        hinnerBaseRate_le_one hinnerDim_le_productDim
  have hsquare :
      4 * (((SubspaceVsPoint.spDomain F
          ((productCheckQueryArity baseline.queryArity - 1) + 3)
          D.lowerDeg D.upperDeg D.lower_le_upper).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤
        (GapQSBaseline.firstCompositionInnerRho F C) ^ 2 := by
    have hh := GapQSBaseline.firstCompositionSquareGap_of_thresholds
      (F := F) baseline hcard hregime hconstants
    exact hh
  have heval2 :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (i : Fin (productCheckQueryArity baseline.queryArity)),
          (R.evaluators e ω i).support.card ≤ 2 := by
    intro e ω i
    exact (heval e ω i).trans (by norm_num)
  refine ⟨
    paperClaim34SharedLinearActiveReadOutput_of_subSpComposedFinalLinearization
      F hcard baseline 0
      (A₀ := C + 7) (Cp := C + 7) hA₀ hCp
      (d := (productCheckQueryArity baseline.queryArity - 1) + 3)
      (t := productCheckQueryArity baseline.queryArity + 1)
      (s := D.lowerDeg) (r := D.upperDeg)
      htInner D.lower_le_upper hlinLower
      (R := R)
      (xsInner := fun _e ω =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedInnerXs
          (F := F) (productCheckQueryArity_pos baseline.queryArity) ω)
      (outerAct := fun e ω =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedOuterAct
          (F := F) (productCheckQueryArity_pos baseline.queryArity) e ω)
      (readIndex := fun e ω =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedReadIndex
          (F := F) (productCheckQueryArity_pos baseline.queryArity)
          D.lower_le_upper
          (fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x) e ω)
      ?_ ?_ hxs 1 hlocal 2 hsupport heval2 houterSound hinnerSound ?_⟩
  · intro e ω read hused
    exact
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPShared_readIndex_act
        (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω read hused
  · intro e ω read hused
    exact
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPShared_readIndex_point
        (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω ⟨read, hused⟩
  · simpa [GapQSBaseline.firstCompositionInnerRho] using hsquare

/-- Specialization to the original CR regime interface. -/
theorem exists_paperClaim34SharedLinearActiveReadOutput_of_spBaseOneSubSpCompositionFinalLinearization
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c)
    (hinnerBaseRate_le_one :
      crErrorConst (C + 7) (C + 7) 0 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0 ≤ 1)
    (hinnerDim_le_productDim :
      productCheckQueryArity baseline.queryArity + 2 ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) :
    Nonempty (PaperClaim34SharedLinearActiveReadOutput F hcard baseline) :=
  exists_paperClaim34SharedLinearActiveReadOutput_of_firstCompositionThresholds F hcard baseline (hregime.toSPThresholds hconstants) hconstants
    hinnerBaseRate_le_one hinnerDim_le_productDim

/-- The next concrete CR constructor step after
`exists_paperClaim34SharedLinearActiveReadOutput_of_spBaseOneSubSpCompositionRegime`:
build the first composed-and-linearized family `R₁`, prove its reader
syntax and active-soundness invariants, and run one §4.6
power-substitution/composition/full-read round followed by final
linearization.

The hypotheses are exactly the second-round paper schedule
conditions for the first-round linearized active domain: digit expansion,
degree gap, SubSp dimension, Raz--Safra threshold, raw chart loss, field
square-gap, and the Claim 4.13 budget inequality. -/
theorem exists_paperClaim34SharedLinearActiveReadOutput_of_spBaseOneCompositionThenPowerRound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c)
    {b powT : ℕ}
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits :
      (GapQSBaseline.firstCompositionLinearizedActiveDomain baseline hcard).lowerDeg + 1 ≤
        b ^ powT)
    (hgap :
      (GapQSBaseline.firstCompositionLinearizedActiveDomain baseline hcard).dim *
          powT * (b - 1) ≤
        (GapQSBaseline.firstCompositionLinearizedActiveDomain baseline hcard).upperDeg /
          b ^ (powT - 1))
    (hdim :
      3 ≤ (GapQSBaseline.firstCompositionLinearizedActiveDomain baseline hcard).dim *
        powT)
    (hinnerRho_le_one :
      (crErrorConst (C + 7) (C + 7) 1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent 1) ^ ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
          ((GapQSBaseline.firstCompositionLinearizedActiveDomain baseline hcard).dim *
            powT)
          ((GapQSBaseline.firstCompositionLinearizedActiveDomain baseline hcard).upperDeg /
            b ^ (powT - 1))
          c <
        (crErrorConst (C + 7) (C + 7) 1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent 1) ^ ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst (C + 7) (C + 7) 1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent 1) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      ((((GapQSBaseline.firstCompositionLinearizedActiveDomain baseline hcard).upperDeg /
              b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst (C + 7) (C + 7) 1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent 1) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst (C + 7) (C + 7) 1 *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent 1) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        (C + 7) *
          ((crErrorConst (C + 7) (C + 7) 1 *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent 1) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    Nonempty (PaperClaim34SharedLinearActiveReadOutput F hcard baseline) := by
  classical
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  let R := GapQSBaseline.prodCheckSPBaseReaderFamily baseline hcard
  let xsInner :=
    fun
      (_e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)) =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedInnerXs
          (F := F) (productCheckQueryArity_pos baseline.queryArity) ω
  let outerAct :=
    fun
      (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)) =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedOuterAct
          (F := F) (productCheckQueryArity_pos baseline.queryArity) e ω
  let readIndex :=
    fun
      (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)) =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedReadIndex
          (F := F) (productCheckQueryArity_pos baseline.queryArity)
          D.lower_le_upper
          (fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x) e ω
  have hCpos : 0 < C := hconstants.1
  have hA₀ : 0 < C + 7 := by linarith
  have hCp : 0 ≤ C + 7 := by linarith
  have htInner : 0 < productCheckQueryArity baseline.queryArity + 1 :=
    Nat.succ_pos _
  have hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F
        ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
        D.lowerDeg D.upperDeg D.lower_le_upper).lowerDeg := by
    exact GapQSBaseline.firstCompositionSpDomain_lowerDeg_ge_one baseline hcard
  have hreadAct :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1))
        (read : SubspaceVsPoint.SubSpActiveRead F D.dim (productCheckQueryArity baseline.queryArity - 1))
        (_ : (R.toData e).outerReadUsed ω read),
          R.readAct e read = outerAct e ω := by
    intro e ω read hused
    simpa [R, GapQSBaseline.prodCheckSPBaseReaderFamily, D, hwin, outerAct] using
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPShared_readIndex_act
        (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω read hused
  have hreadPoint :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1))
        (read : SubspaceVsPoint.SubSpActiveRead F D.dim (productCheckQueryArity baseline.queryArity - 1))
        (h : (R.toData e).outerReadUsed ω read),
          xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read := by
    intro e ω read hused
    simpa [R, GapQSBaseline.prodCheckSPBaseReaderFamily, D, hwin, xsInner, readIndex] using
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPShared_readIndex_point
        (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω ⟨read, hused⟩
  let Rlin :=
    linearizedComposeActiveSubSpSharedFamily
      htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex hreadAct hreadPoint
  have hdigits' :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F
          ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
          D.lowerDeg D.upperDeg D.lower_le_upper) hlinLower).dom_out.lowerDeg + 1 ≤
        b ^ powT := by
    simpa [GapQSBaseline.firstCompositionLinearizedActiveDomain,
      GapQSBaseline.firstCompositionLinearizationExtension, D, hwin] using hdigits
  have hgap' :
      (Extensions.paperLinearizationExtension
        (SubspaceVsPoint.spDomain F
          ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
          D.lowerDeg D.upperDeg D.lower_le_upper) hlinLower).dom_out.dim *
          powT * (b - 1) ≤
        (Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F
            ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
            D.lowerDeg D.upperDeg D.lower_le_upper) hlinLower).dom_out.upperDeg /
          b ^ (powT - 1) := by
    exact hgap
  have hlinLowerNext :
      1 ≤ (SubspaceVsPoint.spDomain F
        ((Fintype.card
            (SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
              SubspaceVsPoint.SubSpActiveRead F
                ((productCheckQueryArity baseline.queryArity - 1) + 3)
                (productCheckQueryArity baseline.queryArity + 1 - 1)) - 1) + 3)
        ((Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F
            ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
            D.lowerDeg D.upperDeg D.lower_le_upper) hlinLower).dom_out.dim *
            powT * (b - 1))
        ((Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F
            ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
            D.lowerDeg D.upperDeg D.lower_le_upper) hlinLower).dom_out.upperDeg /
            b ^ (powT - 1)) hgap').lowerDeg := by
    simp
    have hdim' :
        3 ≤ Extensions.linDim D.lowerDeg (productCheckQueryArity baseline.queryArity + 3) *
          powT := by
      rw [GapQSBaseline.firstCompositionLinearizedActiveDomain_dim] at hdim
      simpa only [Nat.add_sub_cancel] using hdim
    have hprod_pos :
        0 < Extensions.linDim D.lowerDeg (productCheckQueryArity baseline.queryArity + 3) *
          powT := by
      exact Nat.lt_of_lt_of_le (by decide : 0 < 3) hdim'
    have hbsub_pos : 0 < b - 1 :=
      Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hb)
    exact Nat.succ_le_of_lt (Nat.mul_pos hprod_pos hbsub_pos)
  rcases
      GapQSBaseline.paperCRThresholdRegime_spBaseCRRateSyntax
        (F := F) baseline hcard hregime (Cp := C + 7) hconstants with
    ⟨hxs, _hdomain, hlocal, hsupport, heval, houterSound⟩
  have hinnerBaseRate_le_one :
      crErrorConst (C + 7) (C + 7) 0 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0 ≤ 1 := by
    simpa [crExponent_zero] using
      hregime.firstCompositionBaseRate C c hconstants
  have hinnerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)),
          (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
            htInner D.lower_le_upper (xsInner e ω)).ActiveSound
            ((crErrorConst (C + 7) (C + 7) 0 *
                (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0) ^ ((3 : ℝ) / 4))
            ((C + 7) *
              ((crErrorConst (C + 7) (C + 7) 0 *
                  (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0) ^
                ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) := by
    simpa [GapQSBaseline.firstCompositionInnerRho, xsInner, D, hwin] using
      GapQSBaseline.paperCRThresholdRegime_firstCompositionInnerSubSpSound
        (F := F) baseline hcard hregime hconstants
        hinnerBaseRate_le_one hregime.firstCompositionDim
  have hsquare :
      4 * (((SubspaceVsPoint.spDomain F
          ((productCheckQueryArity baseline.queryArity - 1) + 3)
          D.lowerDeg D.upperDeg D.lower_le_upper).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst (C + 7) (C + 7) 0 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0) ^
          ((3 : ℝ) / 4)) ^ 2 := by
    have hh := GapQSBaseline.paperCRThresholdRegime_firstCompositionSquareGap
      (F := F) baseline hcard hregime hconstants
    exact hh
  have hρpos : 0 < GapQSBaseline.claim34ReaderRho F :=
    GapQSBaseline.claim34ReaderRho_pos F
  have hRlinSound :
      ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
        (Rlin.toData e).ActiveSound (GapQSBaseline.claim34ReaderRho F)
          (crErrorConst (C + 7) (C + 7) 1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent 1) := by
    exact
      linearizedComposeActiveSubSpSharedFamily_activeSound_step
        (F0 := F)
        (D := D)
        (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (Local := SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (ActOut := (prodCheckSystem baseline.Ψ hwin).EqIdx ×
          SubspaceVsPoint.SubSpRand F D.dim)
        (ReadOut := SubspaceVsPoint.SubSpActiveRead F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (AuxOut := Fin D.dim → F)
        (d := (productCheckQueryArity baseline.queryArity - 1) + 3)
        (k := productCheckQueryArity baseline.queryArity)
        (t := productCheckQueryArity baseline.queryArity + 1)
        (s := D.lowerDeg) (r := D.upperDeg) (K := 0)
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint hρpos.le hA₀.le hCp
        (crErrorRate_pos hρpos hA₀ hCp 0) houterSound hinnerSound hsquare
  have hRlinXs :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (i : Fin (productCheckQueryArity baseline.queryArity)),
          Rlin.xs e i = prodCheckFinQueryPoint baseline.Ψ e i := by
    intro e i
    exact hxs e i
  have hRlinLocal :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ωη :
          SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
            SubspaceVsPoint.SubSpThree F
              ((productCheckQueryArity baseline.queryArity - 1) + 3)
              (productCheckQueryArity baseline.queryArity + 1 - 1)),
          (Rlin.localTests e ωη).length ≤ 2 := by
    intro e ωη
    exact
      (linearizedComposeActiveSubSpSharedFamily_localTests_length_le
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint hlocal e ωη).trans (by norm_num)
  have hRlinSupport :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ωη :
          SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
            SubspaceVsPoint.SubSpThree F
              ((productCheckQueryArity baseline.queryArity - 1) + 3)
              (productCheckQueryArity baseline.queryArity + 1 - 1))
        (L : LinearForm F
          (LinearActiveReadVar
            (SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
              SubspaceVsPoint.SubSpActiveRead F
                ((productCheckQueryArity baseline.queryArity - 1) + 3)
                (productCheckQueryArity baseline.queryArity + 1 - 1))
            ((Fin D.dim → F) ⊕
              (((prodCheckSystem baseline.Ψ hwin).EqIdx ×
                  SubspaceVsPoint.SubSpRand F D.dim) ×
                (Fin ((productCheckQueryArity baseline.queryArity - 1) + 3) → F))))),
          L ∈ Rlin.localTests e ωη → L.support.card ≤ 2 := by
    intro e ωη L hL
    exact
      (linearizedComposeActiveSubSpSharedFamily_localTest_support_card_le
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint hsupport hL).trans (by norm_num)
  have hRlinEval :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ωη :
          SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
            SubspaceVsPoint.SubSpThree F
              ((productCheckQueryArity baseline.queryArity - 1) + 3)
              (productCheckQueryArity baseline.queryArity + 1 - 1))
        (i : Fin (productCheckQueryArity baseline.queryArity)),
          (Rlin.evaluators e ωη i).support.card ≤ 2 := by
    intro e ωη i
    exact
      (linearizedComposeActiveSubSpSharedFamily_evaluator_support_card_le
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint
        (fun e ω i => (heval e ω i).trans (by norm_num)) e ωη i)
  have hreadActRound :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ωη :
          SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
            SubspaceVsPoint.SubSpThree F
              ((productCheckQueryArity baseline.queryArity - 1) + 3)
              (productCheckQueryArity baseline.queryArity + 1 - 1))
        (read :
          SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
            SubspaceVsPoint.SubSpActiveRead F
              ((productCheckQueryArity baseline.queryArity - 1) + 3)
              (productCheckQueryArity baseline.queryArity + 1 - 1))
        (_ : ((powerSubstitutedSharedFamily hb hpowT_pos hdigits' hgap' Rlin).toData e).outerReadUsed
          ωη read),
          (powerSubstitutedSharedFamily hb hpowT_pos hdigits' hgap' Rlin).readAct e read =
            (e, ωη.1, ωη.2.1) := by
    intro e ωη read hused
    exact
      powerSubstitutedLinearizedComposeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed
        htInner D.lower_le_upper hlinLower hb hpowT_pos hdigits' hgap'
        R xsInner outerAct readIndex hreadAct hreadPoint e ωη read hused
  refine ⟨
    paperClaim34SharedLinearActiveReadOutput_of_powerSubstitutionSubSpCompositionFinalLinearization_fullRead
      F hcard baseline 1
      (A₀ := C + 7) (Cp := C + 7) (C := C) (c := c)
      hA₀ hCp hb hpowT_pos hdigits' hgap'
      (hreadCard_pos := Fintype.card_pos)
      hlinLowerNext
      Rlin
      (fun e ωη => (e, ωη.1, ωη.2.1))
      hreadActRound hRlinXs 2 hRlinLocal 2 hRlinSupport hRlinEval
      hRlinSound hconstants ?_ hinnerRho_le_one ?_ hrawLoss ?_ hbudget⟩
  · exact hdim
  · exact hthreshold
  · exact hfield

/-- One typed restricted-reader round in the paper's §4.6 CR schedule.

The concrete reader/index/active-read types change after each composition
round, so the finite schedule cannot be represented as a homogeneous list of
readers. This bundle records one heterogeneously typed round together with the
uniform invariants that the next CR step uses: exact target tuple, the
paper invariant that each sampled local reader touches one active domain,
syntax bounds, and round-`i` active soundness at the paper error rate
`crErrorConst A₀ Cp i * ρ ^ crExponent i`. -/
structure PaperClaim34CRRound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (A₀ Cp : ℝ) (i : ℕ)
    (ρ : ℝ := GapQSBaseline.claim34ReaderRho F) where
  /-- Positive permissible-answer rate, shared by the whole recursion. -/
  readerRho_pos : 0 < ρ
  ADom : Domain F
  /-- Every active domain in the §4.6 CR schedule is a positive-arity
  SubSp-style domain.  The SP base has dimension `(k-1)+3`; every recursive
  successor has the padded local-tuple dimension, also at least three. -/
  ADom_dim_ge_three : 3 ≤ ADom.dim
  Local : Type
  localFintype : Fintype Local
  localNonempty : Nonempty Local
  localDecidableEq : DecidableEq Local
  Act : Type
  actFintype : Fintype Act
  actDecidableEq : DecidableEq Act
  Read : Type
  readFintype : Fintype Read
  readNonempty : Nonempty Read
  readDecidableEq : DecidableEq Read
  Aux : Type
  auxDecidableEq : DecidableEq Aux
  R : SharedActiveReadTupleFamily
    (prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
    ADom
    (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx
    Local (productCheckQueryArity baseline.queryArity) Act Read Aux
  hxs : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (j : Fin (productCheckQueryArity baseline.queryArity)),
      R.xs e j = prodCheckFinQueryPoint baseline.Ψ e j
  localActive :
    (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx →
      Local → Act
  localActive_spec : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local) (read : Read),
      (R.toData e).outerReadUsed ω read →
        R.readAct e read = localActive e ω
  localTestCountBound : ℕ
  localTestCountBound_spec : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local),
      (R.localTests e ω).length ≤ localTestCountBound
  localReadSupportBound : ℕ
  localTestSupportBound : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local) (L : LinearForm F (LinearActiveReadVar Read Aux)),
      L ∈ R.localTests e ω → L.support.card ≤ localReadSupportBound
  evaluatorSupportBound : ∀
    (e : (prodCheckSystem baseline.Ψ
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
    (ω : Local) (j : Fin (productCheckQueryArity baseline.queryArity)),
      (R.evaluators e ω j).support.card ≤ localReadSupportBound
  readerSound :
    letI : Fintype Local := localFintype
    let : Nonempty Local := localNonempty
    let : DecidableEq Local := localDecidableEq
    let : DecidableEq Act := actDecidableEq
    let : DecidableEq Read := readDecidableEq
    let : DecidableEq Aux := auxDecidableEq
    ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
        (R.toData e).ActiveSound
          ρ
          (crErrorConst A₀ Cp i *
            ρ ^ crExponent i)

namespace PaperClaim34CRRound

/-- The paper §4.7 local tuple bound for one sampled outer local reader:
the active reads that can be substituted into the inner SubSp reader are
covered by the local-test equations and the `k` output evaluators.  This is the
finite quantity behind the paper's statement that for every constant round the
number of variables and conjunctions in each local reader is bounded by a
constant; it is not the cardinality of the whole shared read alphabet. -/
def localTouchedReadBound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ) : ℕ :=
  (round.localTestCountBound + productCheckQueryArity baseline.queryArity) *
    round.localReadSupportBound

/-- A positive padded version of `localTouchedReadBound`, suitable as the
`t`-parameter in the inner SubSp composition. -/
def positiveLocalTouchedReadBound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ) : ℕ :=
  max 1 round.localTouchedReadBound

theorem positiveLocalTouchedReadBound_pos
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ) :
    0 < round.positiveLocalTouchedReadBound := by
  simp [positiveLocalTouchedReadBound]

theorem localTouchedReadBound_le_of_bounds
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i Btests Bsupport : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (htests : round.localTestCountBound ≤ Btests)
    (hsupport : round.localReadSupportBound ≤ Bsupport) :
    round.localTouchedReadBound ≤
      (Btests + productCheckQueryArity baseline.queryArity) * Bsupport := by
  unfold localTouchedReadBound
  exact Nat.mul_le_mul
    (Nat.add_le_add_right htests (productCheckQueryArity baseline.queryArity))
    hsupport

theorem positiveLocalTouchedReadBound_le_of_localTouchedReadBound_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i B : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hBpos : 1 ≤ B) (hB : round.localTouchedReadBound ≤ B) :
    round.positiveLocalTouchedReadBound ≤ B := by
  exact Nat.max_le.mpr ⟨hBpos, hB⟩

/-- The active dimension used by the paper's bounded local tuple
composition for this round. -/
def localTupleDimension
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ) : ℕ :=
  (round.positiveLocalTouchedReadBound - 1) + 3

theorem localTupleDimension_eq_add_two
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ) :
    round.localTupleDimension = round.positiveLocalTouchedReadBound + 2 := by
  have hpos := round.positiveLocalTouchedReadBound_pos
  unfold localTupleDimension
  omega

theorem localTupleDimension_ge_three
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ) :
    3 ≤ round.localTupleDimension := by
  rw [round.localTupleDimension_eq_add_two]
  have hpos := round.positiveLocalTouchedReadBound_pos
  omega

theorem localTupleDimension_le_of_localTouchedReadBound_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i B : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hBpos : 1 ≤ B) (hB : round.localTouchedReadBound ≤ B) :
    round.localTupleDimension ≤ B + 2 := by
  rw [round.localTupleDimension_eq_add_two]
  have hmax : round.positiveLocalTouchedReadBound ≤ B := by
    exact round.positiveLocalTouchedReadBound_le_of_localTouchedReadBound_le hBpos hB
  omega

theorem localTupleDimension_le_of_bounds
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i Btests Bsupport B : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hBpos : 1 ≤ B)
    (htests : round.localTestCountBound ≤ Btests)
    (hsupport : round.localReadSupportBound ≤ Bsupport)
    (hB : (Btests + productCheckQueryArity baseline.queryArity) * Bsupport ≤ B) :
    round.localTupleDimension ≤ B + 2 := by
  exact round.localTupleDimension_le_of_localTouchedReadBound_le hBpos
    ((round.localTouchedReadBound_le_of_bounds htests hsupport).trans hB)

/-- Exact active tuple dimension from exact local-reader syntax.

This is the generic round-level form of the §4.7 constant-local-reader
calculation.  If round `i` has exactly `i+1` local equations and every
linear form touches exactly the two reads used by the concrete SubSp reader,
then the next composition has the closed active dimension used by the numeric
constructor recurrence. -/
theorem localTupleDimension_eq_of_exactSyntax
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (htests : round.localTestCountBound = i + 1)
    (hsupport : round.localReadSupportBound = 2) :
    round.localTupleDimension =
      ((i + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2 := by
  rw [round.localTupleDimension_eq_add_two]
  unfold positiveLocalTouchedReadBound
  unfold localTouchedReadBound
  rw [htests, hsupport]
  rw [Nat.max_eq_right]
  omega

/-- Active domain after one §4.6 power-substitution/composition successor
round.  The paper recurrence reads directly from this definition:
`d'` is the local touched-read tuple dimension, while
`s' = d*t*(b-1)` and `r' = r / b^(t-1)` are exactly Proposition 4.19's
lower/upper-degree outputs. -/
def powerSuccessorADom
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1)) :
    Domain F :=
  SubspaceVsPoint.spDomain F round.localTupleDimension
    (round.ADom.dim * powT * (b - 1))
    (round.ADom.upperDeg / b ^ (powT - 1)) hgap

@[simp] theorem powerSuccessorADom_dim
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1)) :
    (round.powerSuccessorADom (b := b) (powT := powT) hgap).dim =
      round.localTupleDimension := by
  rfl

theorem powerSuccessorADom_dim_ge_three
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1)) :
    3 ≤ (round.powerSuccessorADom (b := b) (powT := powT) hgap).dim := by
  rw [round.powerSuccessorADom_dim hgap]
  exact round.localTupleDimension_ge_three

@[simp] theorem powerSuccessorADom_lowerDeg
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1)) :
    (round.powerSuccessorADom (b := b) (powT := powT) hgap).lowerDeg =
      round.ADom.dim * powT * (b - 1) := by
  rfl

@[simp] theorem powerSuccessorADom_upperDeg
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1)) :
    (round.powerSuccessorADom (b := b) (powT := powT) hgap).upperDeg =
      round.ADom.upperDeg / b ^ (powT - 1) := by
  rfl

end PaperClaim34CRRound

/-- Package the concrete product-check SP reader with its base soundness
estimate at the selected rate. The reader's support is independent of the
rate. -/
noncomputable def paperClaim34CRRound_zero_of_spBaseSound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp ρ : ℝ} (hρ : 0 < ρ)
    (hsound : ∀ e, ((GapQSBaseline.prodCheckSPBaseReaderFamily baseline hcard).toData e).ActiveSound
      ρ (A₀ * ρ ^ crExponent 0)) :
    PaperClaim34CRRound F hcard baseline A₀ Cp 0 ρ := by
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  let ADom :=
    SubspaceVsPoint.spDomain F ((productCheckQueryArity baseline.queryArity - 1) + 3)
      D.lowerDeg D.upperDeg D.lower_le_upper
  let R := GapQSBaseline.prodCheckSPBaseReaderFamily baseline hcard
  refine
    { readerRho_pos := hρ
      ADom := ADom
      ADom_dim_ge_three := by
        dsimp [ADom]
        omega
      Local := SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)
      localFintype := inferInstance
      localNonempty := inferInstance
      localDecidableEq := Classical.decEq _
      Act := (prodCheckSystem baseline.Ψ hwin).EqIdx × SubspaceVsPoint.SubSpRand F D.dim
      actFintype := inferInstance
      actDecidableEq := Classical.decEq _
      Read := SubspaceVsPoint.SubSpActiveRead F D.dim
        (productCheckQueryArity baseline.queryArity - 1)
      readFintype := inferInstance
      readNonempty := inferInstance
      readDecidableEq := inferInstance
      Aux := Fin D.dim → F
      auxDecidableEq := inferInstance
      R := R
      hxs := ?_
      localActive := fun e ω =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedOuterAct
          (F := F) (productCheckQueryArity_pos baseline.queryArity) e ω
      localActive_spec := ?_
      localTestCountBound := 1
      localTestCountBound_spec := ?_
      localReadSupportBound := 2
      localTestSupportBound := ?_
      evaluatorSupportBound := ?_
      readerSound := ?_ }
  · intro e i
    rfl
  · intro e ω read hused
    simpa [R, GapQSBaseline.prodCheckSPBaseReaderFamily, D, hwin] using
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPShared_readIndex_act
        (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω read hused
  · intro e ω
    exact SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTests_length_le
      (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
      (hsr := D.lower_le_upper) (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x) e ω
  · intro e ω L hL
    exact SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_localTest_support_card
      (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
      (hsr := D.lower_le_upper) (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x) e ω L hL
  · intro e ω i
    have heval :=
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedActiveReadFamily_evaluator_support_card
        (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper) (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x) e ω i
    exact heval.le.trans (by norm_num)
  · intro _ _ _ _ _ e
    rw [crErrorConst_zero]
    exact hsound e

/-- The concrete SP base reader at the original eighth-power rate. -/
noncomputable def paperClaim34CRRound_zero_of_spBase
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) (baseline : GapQSBaseline F)
    {C c Cp : ℝ} (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    PaperClaim34CRRound F hcard baseline (C + 7) Cp 0 :=
  paperClaim34CRRound_zero_of_spBaseSound F hcard baseline
    (GapQSBaseline.claim34ReaderRho_pos F)
    (GapQSBaseline.spBaseCRErrorRateSound_of_thresholds baseline hcard hregime hconstants)

@[simp] theorem paperClaim34CRRound_zero_ADom_dim
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {C c Cp : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    (paperClaim34CRRound_zero_of_spBase F hcard baseline hregime
      (Cp := Cp) hconstants).ADom.dim =
      ((productCheckQueryArity baseline.queryArity - 1) + 3) := by
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := Cp) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem paperClaim34CRRound_zero_ADom_lowerDeg
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {C c Cp : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    (paperClaim34CRRound_zero_of_spBase F hcard baseline hregime
      (Cp := Cp) hconstants).ADom.lowerDeg = D.lowerDeg := by
  intro hwin D
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := Cp) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem paperClaim34CRRound_zero_ADom_upperDeg
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {C c Cp : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    (paperClaim34CRRound_zero_of_spBase F hcard baseline hregime
      (Cp := Cp) hconstants).ADom.upperDeg = D.upperDeg := by
  intro hwin D
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := Cp) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem paperClaim34CRRound_zero_localTestCountBound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {C c Cp : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    (paperClaim34CRRound_zero_of_spBase F hcard baseline hregime
      (Cp := Cp) hconstants).localTestCountBound = 1 := by
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := Cp) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem paperClaim34CRRound_zero_localReadSupportBound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {C c Cp : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    (paperClaim34CRRound_zero_of_spBase F hcard baseline hregime
      (Cp := Cp) hconstants).localReadSupportBound = 2 := by
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := Cp) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

theorem paperClaim34CRRound_zero_localTupleDimension_le
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {C c Cp : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c)
    {Bnat : ℕ}
    (hBpos : 1 ≤ Bnat)
    (hB : (1 + productCheckQueryArity baseline.queryArity) * 2 ≤ Bnat) :
    (paperClaim34CRRound_zero_of_spBase F hcard baseline hregime
      (Cp := Cp) hconstants).localTupleDimension ≤ Bnat + 2 := by
  apply PaperClaim34CRRound.localTupleDimension_le_of_bounds
    (Btests := 1) (Bsupport := 2)
  · exact hBpos
  · rw [paperClaim34CRRound_zero_localTestCountBound]
  · rw [paperClaim34CRRound_zero_localReadSupportBound]
  · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hB

/-- The one-composition final-linearization reader, packaged as a typed
schedule round.

This is the schedule-shaped form of the first §4.5 composition
round: start from the concrete SP base reader `R₀`, use the active-read points
touched by a sampled outer local reader as the inner SubSp tuple, apply Lemma
4.21, and transport the result across the paper linearization extension.

This is not the general intermediate `R₁` of a multi-power-round schedule:
for `0 < i < K`, the paper uses power-substitution before composition and does
not linearize until the final transition.  This records the
final-linearization transition in the first nontrivial case, with the same
shape as the final step `R_{K-1} -> R_K` of the schedule. -/
noncomputable def paperClaim34CRRound_one_of_spBaseComposition
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    {C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
          F C c) :
    PaperClaim34CRRound F hcard baseline (C + 7) (C + 7) 1 := by
  classical
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  let R := GapQSBaseline.prodCheckSPBaseReaderFamily baseline hcard
  let xsInner :=
    fun
      (_e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)) =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedInnerXs
          (F := F) (productCheckQueryArity_pos baseline.queryArity) ω
  let outerAct :=
    fun
      (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)) =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedOuterAct
          (F := F) (productCheckQueryArity_pos baseline.queryArity) e ω
  let readIndex :=
    fun
      (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)) =>
        SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPSharedReadIndex
          (F := F) (productCheckQueryArity_pos baseline.queryArity)
          D.lower_le_upper
          (fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x) e ω
  have hA₀ : 0 < C + 7 := by
    linarith [hconstants.1]
  have hCp : 0 ≤ C + 7 := by
    linarith [hconstants.1]
  have htInner : 0 < productCheckQueryArity baseline.queryArity + 1 :=
    Nat.succ_pos _
  have hlinLower :
      1 ≤ (SubspaceVsPoint.spDomain F
        ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
        D.lowerDeg D.upperDeg D.lower_le_upper).lowerDeg := by
    exact GapQSBaseline.firstCompositionSpDomain_lowerDeg_ge_one baseline hcard
  have hreadAct :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1))
        (read : SubspaceVsPoint.SubSpActiveRead F D.dim (productCheckQueryArity baseline.queryArity - 1))
        (_ : (R.toData e).outerReadUsed ω read),
          R.readAct e read = outerAct e ω := by
    intro e ω read hused
    simpa [R, GapQSBaseline.prodCheckSPBaseReaderFamily, D, hwin, outerAct] using
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPShared_readIndex_act
        (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω read hused
  have hreadPoint :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1))
        (read : SubspaceVsPoint.SubSpActiveRead F D.dim (productCheckQueryArity baseline.queryArity - 1))
        (h : (R.toData e).outerReadUsed ω read),
          xsInner e ω (readIndex e ω ⟨read, h⟩) = R.readPoint e read := by
    intro e ω read hused
    simpa [R, GapQSBaseline.prodCheckSPBaseReaderFamily, D, hwin, xsInner, readIndex] using
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPShared_readIndex_point
        (F := F) (hk := productCheckQueryArity_pos baseline.queryArity)
        (hsr := D.lower_le_upper)
        (xs := fun e i x => prodCheckFinQueryPoint baseline.Ψ e i x)
        e ω ⟨read, hused⟩
  let Rlin :=
    linearizedComposeActiveSubSpSharedFamily
      htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex hreadAct hreadPoint
  rcases
      GapQSBaseline.paperCRThresholdRegime_spBaseCRRateSyntax
        (F := F) baseline hcard hregime (Cp := C + 7) hconstants with
    ⟨hxs, _hdomain, hlocal, hsupport, heval, houterSound⟩
  have hinnerBaseRate_le_one :
      crErrorConst (C + 7) (C + 7) 0 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0 ≤ 1 := by
    simpa [crExponent_zero] using
      hregime.firstCompositionBaseRate C c hconstants
  have hinnerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1)),
          (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
            htInner D.lower_le_upper (xsInner e ω)).ActiveSound
            ((crErrorConst (C + 7) (C + 7) 0 *
                (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0) ^ ((3 : ℝ) / 4))
            ((C + 7) *
              ((crErrorConst (C + 7) (C + 7) 0 *
                  (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0) ^
                ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) := by
    simpa [GapQSBaseline.firstCompositionInnerRho, xsInner, D, hwin] using
      GapQSBaseline.paperCRThresholdRegime_firstCompositionInnerSubSpSound
        (F := F) baseline hcard hregime hconstants
        hinnerBaseRate_le_one hregime.firstCompositionDim
  have hsquare :
      4 * (((SubspaceVsPoint.spDomain F
          ((productCheckQueryArity baseline.queryArity - 1) + 3)
          D.lowerDeg D.upperDeg D.lower_le_upper).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst (C + 7) (C + 7) 0 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent 0) ^
          ((3 : ℝ) / 4)) ^ 2 := by
    have hh := GapQSBaseline.paperCRThresholdRegime_firstCompositionSquareGap
      (F := F) baseline hcard hregime hconstants
    exact hh
  have hρpos : 0 < GapQSBaseline.claim34ReaderRho F :=
    GapQSBaseline.claim34ReaderRho_pos F
  have hRlinSound :
      ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
        (Rlin.toData e).ActiveSound (GapQSBaseline.claim34ReaderRho F)
          (crErrorConst (C + 7) (C + 7) 1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent 1) := by
    exact
      linearizedComposeActiveSubSpSharedFamily_activeSound_step
        (F0 := F)
        (D := D)
        (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (Local := SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (ActOut := (prodCheckSystem baseline.Ψ hwin).EqIdx ×
          SubspaceVsPoint.SubSpRand F D.dim)
        (ReadOut := SubspaceVsPoint.SubSpActiveRead F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (AuxOut := Fin D.dim → F)
        (d := (productCheckQueryArity baseline.queryArity - 1) + 3)
        (k := productCheckQueryArity baseline.queryArity)
        (t := productCheckQueryArity baseline.queryArity + 1)
        (s := D.lowerDeg) (r := D.upperDeg) (K := 0)
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint hρpos.le hA₀.le hCp
        (crErrorRate_pos hρpos hA₀ hCp 0) houterSound hinnerSound hsquare
  have hRlinLocal :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ωη :
          SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
            SubspaceVsPoint.SubSpThree F
              ((productCheckQueryArity baseline.queryArity - 1) + 3)
              (productCheckQueryArity baseline.queryArity + 1 - 1)),
          (Rlin.localTests e ωη).length ≤ 2 := by
    intro e ωη
    exact
      (linearizedComposeActiveSubSpSharedFamily_localTests_length_le
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint hlocal e ωη).trans (by norm_num)
  have hRlinSupport :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ωη :
          SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
            SubspaceVsPoint.SubSpThree F
              ((productCheckQueryArity baseline.queryArity - 1) + 3)
              (productCheckQueryArity baseline.queryArity + 1 - 1))
        (L : LinearForm F
          (LinearActiveReadVar
            (SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
              SubspaceVsPoint.SubSpActiveRead F
                ((productCheckQueryArity baseline.queryArity - 1) + 3)
                (productCheckQueryArity baseline.queryArity + 1 - 1))
            ((Fin D.dim → F) ⊕
              (((prodCheckSystem baseline.Ψ hwin).EqIdx ×
                  SubspaceVsPoint.SubSpRand F D.dim) ×
                (Fin ((productCheckQueryArity baseline.queryArity - 1) + 3) → F))))),
          L ∈ Rlin.localTests e ωη → L.support.card ≤ 2 := by
    intro e ωη L hL
    exact
      (linearizedComposeActiveSubSpSharedFamily_localTest_support_card_le
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint hsupport hL).trans (by norm_num)
  have hRlinEval :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ωη :
          SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
            SubspaceVsPoint.SubSpThree F
              ((productCheckQueryArity baseline.queryArity - 1) + 3)
              (productCheckQueryArity baseline.queryArity + 1 - 1))
        (i : Fin (productCheckQueryArity baseline.queryArity)),
          (Rlin.evaluators e ωη i).support.card ≤ 2 := by
    intro e ωη i
    exact
      (linearizedComposeActiveSubSpSharedFamily_evaluator_support_card_le
        (outerSupportBound := 2)
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint
        (fun e ω i => (heval e ω i).trans (by norm_num)) e ωη i).trans
        (by norm_num)
  refine
    { readerRho_pos := hρpos
      ADom :=
        (Extensions.paperLinearizationExtension
          (SubspaceVsPoint.spDomain F
            ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
            D.lowerDeg D.upperDeg D.lower_le_upper) hlinLower).dom_out
      ADom_dim_ge_three := by
        have hsourceDim_two :
            2 ≤ (SubspaceVsPoint.spDomain F
              ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
              D.lowerDeg D.upperDeg D.lower_le_upper).dim := by
          dsimp [SubspaceVsPoint.spDomain]
          omega
        exact
          Extensions.paperLinearizationExtension_dom_out_dim_ge_three
            (SubspaceVsPoint.spDomain F
              ((productCheckQueryArity baseline.queryArity + 1 - 1) + 3)
              D.lowerDeg D.upperDeg D.lower_le_upper)
            hlinLower hsourceDim_two
      Local := SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
        SubspaceVsPoint.SubSpThree F
          ((productCheckQueryArity baseline.queryArity - 1) + 3)
          (productCheckQueryArity baseline.queryArity + 1 - 1)
      localFintype := inferInstance
      localNonempty := inferInstance
      localDecidableEq := inferInstance
      Act := (prodCheckSystem baseline.Ψ hwin).EqIdx ×
        SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
        SubspaceVsPoint.SubSpRand F ((productCheckQueryArity baseline.queryArity - 1) + 3)
      actFintype := inferInstance
      actDecidableEq := inferInstance
      Read := SubspaceVsPoint.SubSpThree F D.dim (productCheckQueryArity baseline.queryArity - 1) ×
        SubspaceVsPoint.SubSpActiveRead F
          ((productCheckQueryArity baseline.queryArity - 1) + 3)
          (productCheckQueryArity baseline.queryArity + 1 - 1)
      readFintype := inferInstance
      readNonempty := inferInstance
      readDecidableEq := inferInstance
      Aux := (Fin D.dim → F) ⊕
        (((prodCheckSystem baseline.Ψ hwin).EqIdx ×
            SubspaceVsPoint.SubSpRand F D.dim) ×
          (Fin ((productCheckQueryArity baseline.queryArity - 1) + 3) → F))
      auxDecidableEq := inferInstance
      R := Rlin
      hxs := ?_
      localActive := fun e ωη => (e, ωη.1, ωη.2.1)
      localActive_spec := ?_
      localTestCountBound := 2
      localTestCountBound_spec := ?_
      localReadSupportBound := 2
      localTestSupportBound := ?_
      evaluatorSupportBound := ?_
      readerSound := ?_ }
  · intro e i
    exact hxs e i
  · intro e ωη read hused
    exact
      linearizedComposeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed
        (F0 := F) (D := D)
        (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (Local := SubspaceVsPoint.SubSpThree F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (ActOut := (prodCheckSystem baseline.Ψ hwin).EqIdx ×
          SubspaceVsPoint.SubSpRand F D.dim)
        (ReadOut := SubspaceVsPoint.SubSpActiveRead F D.dim
          (productCheckQueryArity baseline.queryArity - 1))
        (AuxOut := Fin D.dim → F)
        (d := (productCheckQueryArity baseline.queryArity - 1) + 3)
        (k := productCheckQueryArity baseline.queryArity)
        (t := productCheckQueryArity baseline.queryArity + 1)
        (s := D.lowerDeg) (r := D.upperDeg)
        htInner D.lower_le_upper hlinLower R xsInner outerAct readIndex
        hreadAct hreadPoint e ωη read hused
  · intro e ω
    exact hRlinLocal e ω
  · intro e ω L hL
    exact hRlinSupport e ω L hL
  · intro e ω i
    exact hRlinEval e ω i
  · intro _ _ _ _ _ e
    exact hRlinSound e

/-- One generic §4.6 power-substitution/composition successor round.

This is the reader-side induction step of the schedule:
given a typed round `R_i`, apply Proposition 4.19 power-substitution to its
active domain, use full-read uniformization to feed the touched active-read
points to the SubSp reader, and package the composed reader as `R_{i+1}`.

The theorem keeps the §4.7 numeric conditions as explicit hypotheses:
digit expansion, degree gap, inner SubSp dimension, Raz--Safra threshold, raw
chart loss, square field-gap, and the Claim 4.13 budget inequality.  The reader
syntax fields are proved from `round.localActive_spec`, full-read indexing, and the
power-substitution/composition lemmas. -/
noncomputable def paperClaim34CRRound_succ_of_powerSubstitutionComposition
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    PaperClaim34CRRound F hcard baseline A₀ Cp (i + 1) ρ := by
  classical
  have hρpos := round.readerRho_pos
  letI : Fintype round.Local := round.localFintype
  let : Nonempty round.Local := round.localNonempty
  let : DecidableEq round.Local := round.localDecidableEq
  letI : Fintype round.Act := round.actFintype
  let : DecidableEq round.Act := round.actDecidableEq
  letI : Fintype round.Read := round.readFintype
  let : Nonempty round.Read := round.readNonempty
  let : DecidableEq round.Read := round.readDecidableEq
  let : DecidableEq round.Aux := round.auxDecidableEq
  let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
  let D := prodCheckDomain F baseline.Ψ.d hwin
  let Rpow := powerSubstitutedSharedFamily hb hpowT_pos hdigits hgap round.R
  have hRpowOuterReadSupportBound :
      ∀ e ω,
        ((Rpow.toData e).outerReadSupport ω).card ≤
          round.localTouchedReadBound := by
    intro e ω
    have hbound :=
      (Rpow.toData e).outerReadSupport_card_le ω
        (testCount := round.localTestCountBound)
        (supportBound := round.localReadSupportBound)
        (by
          change (round.R.localTests e ω).length ≤ round.localTestCountBound
          exact round.localTestCountBound_spec e ω)
        (by
          intro L hL
          change L ∈ round.R.localTests e ω at hL
          exact round.localTestSupportBound e ω L hL)
        (by
          intro j
          change (round.R.evaluators e ω j).support.card ≤ round.localReadSupportBound
          exact round.evaluatorSupportBound e ω j)
    simpa [PaperClaim34CRRound.localTouchedReadBound] using hbound
  let xsInner :=
    fun
      (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : round.Local) =>
        Rpow.boundedReadXs e ω (hRpowOuterReadSupportBound e ω)
  let readIndex :=
    fun
      (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (ω : round.Local) =>
        Rpow.boundedReadIndex e ω (hRpowOuterReadSupportBound e ω)
  have hreadAct :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : round.Local) (read : round.Read)
        (_ : (Rpow.toData e).outerReadUsed ω read),
          Rpow.readAct e read = round.localActive e ω := by
    intro e ω read hused
    simpa [Rpow] using
      powerSubstitutedSharedFamily_readAct_eq_of_outerReadUsed
        hb hpowT_pos hdigits hgap round.R round.localActive
        round.localActive_spec e ω read hused
  have hreadPoint :
      ∀
        (e : (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (ω : round.Local) (read : round.Read)
        (h : (Rpow.toData e).outerReadUsed ω read),
          xsInner e ω (readIndex e ω ⟨read, h⟩) =
            Rpow.readPoint e read := by
    intro e ω read hused
    exact Rpow.boundedReadXs_boundedReadIndex e ω
      (hRpowOuterReadSupportBound e ω) read hused
  let Rnext :=
    powerSubstitutionThenComposeSubSpSharedFamily
      (F0 := F) (D := D) (ADom := round.ADom)
      (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
      (Local := round.Local) (ActOut := round.Act)
      (ReadOut := round.Read) (AuxOut := round.Aux)
      (k := productCheckQueryArity baseline.queryArity)
      (b := b) (powT := powT) (innerT := round.positiveLocalTouchedReadBound)
      hb hpowT_pos hdigits hgap round.positiveLocalTouchedReadBound_pos round.R xsInner
      round.localActive readIndex hreadAct hreadPoint
  have hRnextSound :
      ∀ e : (prodCheckSystem baseline.Ψ hwin).EqIdx,
        (Rnext.toData e).ActiveSound ρ
          (crErrorConst A₀ Cp (i + 1) *
            ρ ^ crExponent (i + 1)) := by
    have hF : 0 < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos
    exact
      crPowerSubstitutionThenComposeActiveSubSpSharedFamily_activeSound_of_threshold
        (F0 := F) (D := D) (ADom := round.ADom)
        (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (Local := round.Local) (ActOut := round.Act)
        (ReadOut := round.Read) (AuxOut := round.Aux)
        (k := productCheckQueryArity baseline.queryArity)
        (innerT := round.positiveLocalTouchedReadBound) (K := i)
        (b := b) (powT := powT)
        hb hpowT_pos hdigits hgap round.positiveLocalTouchedReadBound_pos round.R xsInner
        round.localActive readIndex hreadAct hreadPoint
        hconstants hdim hρpos.le hA₀.le hCp
        (crErrorRate_pos hρpos hA₀ hCp i)
        hinnerRho_le_one hF hthreshold hrawLoss hfield hbudget
        round.readerSound
  refine
    { readerRho_pos := hρpos
      ADom :=
        round.powerSuccessorADom (b := b) (powT := powT) hgap
      ADom_dim_ge_three := by
        exact round.powerSuccessorADom_dim_ge_three hgap
      Local := round.Local ×
        SubspaceVsPoint.SubSpThree F (round.ADom.dim * powT)
          (round.positiveLocalTouchedReadBound - 1)
      localFintype := inferInstance
      localNonempty := inferInstance
      localDecidableEq := inferInstance
      Act := (prodCheckSystem baseline.Ψ hwin).EqIdx ×
        round.Local × SubspaceVsPoint.SubSpRand F (round.ADom.dim * powT)
      actFintype := inferInstance
      actDecidableEq := inferInstance
      Read := round.Local ×
        SubspaceVsPoint.SubSpActiveRead F (round.ADom.dim * powT)
          (round.positiveLocalTouchedReadBound - 1)
      readFintype := inferInstance
      readNonempty := inferInstance
      readDecidableEq := inferInstance
      Aux := round.Aux ⊕
        (round.Act × (Fin (round.ADom.dim * powT) → F))
      auxDecidableEq := inferInstance
      R := Rnext
      hxs := ?_
      localActive := fun e ωη => (e, ωη.1, ωη.2.1)
      localActive_spec := ?_
      localTestCountBound := 1 + round.localTestCountBound
      localTestCountBound_spec := ?_
      localReadSupportBound := max 2 round.localReadSupportBound
      localTestSupportBound := ?_
      evaluatorSupportBound := ?_
      readerSound := ?_ }
  · intro e j
    exact round.hxs e j
  · intro e ωη read hused
    exact
      SubspaceVsPoint.composeActiveSubSpSharedFamily_readAct_eq_of_outerReadUsed
        round.positiveLocalTouchedReadBound_pos hgap Rpow xsInner round.localActive readIndex
        hreadAct hreadPoint read hused
  · intro e ωη
    exact
      powerSubstitutionThenComposeSubSpSharedFamily_localTests_length_le
        (F0 := F) (D := D) (ADom := round.ADom)
        (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (Local := round.Local) (ActOut := round.Act)
        (ReadOut := round.Read) (AuxOut := round.Aux)
        (k := productCheckQueryArity baseline.queryArity)
        hb hpowT_pos hdigits hgap round.positiveLocalTouchedReadBound_pos round.R xsInner
        round.localActive readIndex hreadAct hreadPoint
        round.localTestCountBound_spec e ωη.1 ωη.2
  · intro e ωη L hL
    exact
      powerSubstitutionThenComposeSubSpSharedFamily_localTest_support_card_le
        (F0 := F) (D := D) (ADom := round.ADom)
        (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (Local := round.Local) (ActOut := round.Act)
        (ReadOut := round.Read) (AuxOut := round.Aux)
        (k := productCheckQueryArity baseline.queryArity)
        hb hpowT_pos hdigits hgap round.positiveLocalTouchedReadBound_pos round.R xsInner
        round.localActive readIndex hreadAct hreadPoint
        round.localTestSupportBound hL
  · intro e ωη j
    exact
      (powerSubstitutionThenComposeSubSpSharedFamily_evaluator_support_card_le
        (F0 := F) (D := D) (ADom := round.ADom)
        (Eq := (prodCheckSystem baseline.Ψ hwin).EqIdx)
        (Local := round.Local) (ActOut := round.Act)
        (ReadOut := round.Read) (AuxOut := round.Aux)
        (k := productCheckQueryArity baseline.queryArity)
        hb hpowT_pos hdigits hgap round.positiveLocalTouchedReadBound_pos round.R xsInner
        round.localActive readIndex hreadAct hreadPoint
        round.evaluatorSupportBound e ωη.1 ωη.2 j).trans
        (Nat.le_max_right 2 round.localReadSupportBound)
  · intro _ _ _ _ _ e
    exact hRnextSound e

/-- The §4.6 power-substitution/composition successor is independent of the
particular proof terms used for the Lemma 4.2 numeric side conditions.

This is needed by the recursive §4.7 schedule construction: the reader
sequence is built using concrete large-field witnesses, while the schedule API
later exposes the successor equation for any proof terms of the same
inequalities.  The data of the successor reader is determined by
`round`, `b`, `t`, and the digit/gap inputs; the other arguments populate
proof fields only. -/
theorem paperClaim34CRRound_succ_of_powerSubstitutionComposition_proof_irrel
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho₁ hinnerRho₂ :
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold₁ hthreshold₂ :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss₁ hrawLoss₂ :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield₁ hfield₂ :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget₁ hbudget₂ :
      C *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho₁ hthreshold₁ hrawLoss₁ hfield₁
        hbudget₁ =
      paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho₂ hthreshold₂ hrawLoss₂ hfield₂
        hbudget₂ := by
  cases Subsingleton.elim hinnerRho₁ hinnerRho₂
  cases Subsingleton.elim hthreshold₁ hthreshold₂
  cases Subsingleton.elim hrawLoss₁ hrawLoss₂
  cases Subsingleton.elim hfield₁ hfield₂
  cases Subsingleton.elim hbudget₁ hbudget₂
  rfl

/-- The §4.6 successor does not depend on any proof-only argument.

This stronger proof-irrelevance form is used by the bounded §4.7 constructor:
the recursive state is built with canonical proofs obtained from the
constructor invariant, while the skeleton exposes the same successor
equation with separately named proof fields. -/
theorem paperClaim34CRRound_succ_of_powerSubstitutionComposition_all_proof_irrel
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb₁ hb₂ : 2 ≤ b)
    (hpowT_pos₁ hpowT_pos₂ : 0 < powT)
    (hdigits₁ hdigits₂ : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap₁ hgap₂ :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim₁ hdim₂ : 3 ≤ round.ADom.dim * powT)
    (hinnerRho₁ hinnerRho₂ :
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold₁ hthreshold₂ :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss₁ hrawLoss₂ :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield₁ hfield₂ :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget₁ hbudget₂ :
      C *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb₁ hpowT_pos₁ hdigits₁ hgap₁
        hconstants hdim₁ hinnerRho₁ hthreshold₁ hrawLoss₁ hfield₁
        hbudget₁ =
      paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb₂ hpowT_pos₂ hdigits₂ hgap₂
        hconstants hdim₂ hinnerRho₂ hthreshold₂ hrawLoss₂ hfield₂
        hbudget₂ := by
  cases Subsingleton.elim hb₁ hb₂
  cases Subsingleton.elim hpowT_pos₁ hpowT_pos₂
  cases Subsingleton.elim hdigits₁ hdigits₂
  cases Subsingleton.elim hgap₁ hgap₂
  cases Subsingleton.elim hdim₁ hdim₂
  cases Subsingleton.elim hinnerRho₁ hinnerRho₂
  cases Subsingleton.elim hthreshold₁ hthreshold₂
  cases Subsingleton.elim hrawLoss₁ hrawLoss₂
  cases Subsingleton.elim hfield₁ hfield₂
  cases Subsingleton.elim hbudget₁ hbudget₂
  rfl

/-- The active domain field of one §4.6 power-substitution/composition
successor is exactly the Proposition 4.19 successor domain. -/
@[simp] theorem paperClaim34CRRound_succ_ADom
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).ADom =
      round.powerSuccessorADom (b := b) (powT := powT) hgap := by
  rfl

/-- Consequently, every §4.6 successor round has enough active coordinates for
the next positive-arity SubSp composition. -/
theorem paperClaim34CRRound_succ_ADom_dim_ge_three
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    3 ≤ (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).ADom.dim := by
  rw [paperClaim34CRRound_succ_ADom]
  exact round.powerSuccessorADom_dim_ge_three hgap

/-- Lower-degree recurrence for one §4.6 power-substitution/composition
successor: `s_{i+1} = d_i * t_i * (b_i - 1)`, the exact finite form of
DFKRS Equation (4.23). -/
@[simp] theorem paperClaim34CRRound_succ_ADom_lowerDeg
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).ADom.lowerDeg =
      round.ADom.dim * powT * (b - 1) := by
  rw [paperClaim34CRRound_succ_ADom]
  exact round.powerSuccessorADom_lowerDeg hgap

/-- Upper-degree recurrence for one §4.6 power-substitution/composition
successor: `r_{i+1} = r_i / b_i^(t_i-1)`, the exact finite form used in
the §4.7 lower/upper-degree gap calculation. -/
@[simp] theorem paperClaim34CRRound_succ_ADom_upperDeg
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).ADom.upperDeg =
      round.ADom.upperDeg / b ^ (powT - 1) := by
  rw [paperClaim34CRRound_succ_ADom]
  exact round.powerSuccessorADom_upperDeg hgap

/-- One §4.6 successor adds exactly one inner SubSp consistency equation to
each sampled local reader. -/
@[simp] theorem paperClaim34CRRound_succ_localTestCountBound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).localTestCountBound =
      1 + round.localTestCountBound := by
  rfl

/-- One §4.6 successor keeps evaluator/test support bounded by the maximum of
the inner SubSp support `2` and the previous outer-reader support. -/
@[simp] theorem paperClaim34CRRound_succ_localReadSupportBound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).localReadSupportBound =
      max 2 round.localReadSupportBound := by
  rfl

/-- Internal invariant for the bounded §4.7 recursive reader prefix.

It records the equalities that the
finite construction maintains: active lower/upper/dimension parameters
match the constructor recurrences, and the local syntax is exactly the
constant-size syntax described in §4.7. -/
structure PaperCRSection47ConstructorRoundInvariant
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (A₀ Cp : ℝ) (i : ℕ) {ρ : ℝ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ) : Prop where
  lowerDeg_eq :
    round.ADom.lowerDeg =
      GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i
  upperDeg_eq :
    round.ADom.upperDeg =
      GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i
  dim_eq :
    round.ADom.dim =
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i
  localTestCountBound_eq :
    round.localTestCountBound = i + 1
  localReadSupportBound_eq :
    round.localReadSupportBound = 2

namespace PaperCRSection47ConstructorRoundInvariant

/-- One §4.6 power-substitution/composition step preserves the concrete
§4.7 constructor invariant.

The proof reads these off the successor constructor:
Proposition 4.19 gives the lower/upper recurrence, and the exact local syntax
lemma gives the next active dimension. -/
theorem succ_of_powerSubstitutionComposition
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i b powT : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ)
    (hinv :
      PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp i round)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hbase_eq :
      b =
        GapQSBaseline.paperCRSection47PowerBaseForDim
          (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim)
    (hheight_eq :
      powT =
        GapQSBaseline.paperCRSection47PowerDigitHeight
          (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          ρ ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            ρ ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              ρ ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp (i + 1)
      (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget) := by
  constructor
  · rw [paperClaim34CRRound_succ_ADom_lowerDeg]
    rw [hinv.dim_eq, hheight_eq, hbase_eq]
    simp [GapQSBaseline.paperCRSection47ConstructorLowerDegSeq_succ]
  · rw [paperClaim34CRRound_succ_ADom_upperDeg]
    rw [hinv.upperDeg_eq, hheight_eq, hbase_eq]
    simp [GapQSBaseline.paperCRSection47ConstructorUpperDegSeq_succ]
  · rw [paperClaim34CRRound_succ_ADom]
    rw [PaperClaim34CRRound.powerSuccessorADom_dim]
    have hlocal :=
      round.localTupleDimension_eq_of_exactSyntax
        hinv.localTestCountBound_eq hinv.localReadSupportBound_eq
    rw [hlocal]
    simp [GapQSBaseline.paperCRSection47ConstructorDimSeq_succ]
  · rw [paperClaim34CRRound_succ_localTestCountBound]
    rw [hinv.localTestCountBound_eq]
    omega
  · rw [paperClaim34CRRound_succ_localReadSupportBound]
    rw [hinv.localReadSupportBound_eq]
    rfl

end PaperCRSection47ConstructorRoundInvariant

/-- One §4.6 successor preserves the constant local-reader syntax bounds in
the exact form used by the §4.7 recurrence: one new outer conjunction is
added, and the read support is the maximum of the inner SubSp support `2` and
the previous support. -/
theorem paperClaim34CRRound_succ_localSyntaxBounds_of_bounds
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ} {i b powT Btests Bsupport : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (htests : round.localTestCountBound ≤ Btests)
    (hsupport : round.localReadSupportBound ≤ Bsupport) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).localTestCountBound ≤ Btests + 1 ∧
      (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).localReadSupportBound ≤ max 2 Bsupport := by
  constructor
  · rw [paperClaim34CRRound_succ_localTestCountBound]
    omega
  · rw [paperClaim34CRRound_succ_localReadSupportBound]
    exact Nat.max_le.mpr
      ⟨Nat.le_max_left 2 Bsupport,
        hsupport.trans (Nat.le_max_right 2 Bsupport)⟩

/-- The active dimension after one §4.6 power-substitution/composition step is
bounded by any bound on the predecessor's concrete local tuple dimension.
This is the successor-side bookkeeping used in §4.7 when the paper says every
round still has only constantly many variables in each sampled local reader. -/
theorem paperClaim34CRRound_succ_ADom_dim_le_of_localTupleDimension_le
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ} {i b powT B : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hlocal : round.localTupleDimension ≤ B) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).ADom.dim ≤ B := by
  rw [paperClaim34CRRound_succ_ADom]
  simp [hlocal]

/-- The active upper degree after one §4.6 power-substitution/composition step
is bounded by any bound on the predecessor's active upper degree.  This is the
finite monotonicity used in §4.7 when every inner SubSp call is compared back
to the original product-check upper-degree window. -/
theorem paperClaim34CRRound_succ_ADom_upperDeg_le_of_round_upperDeg_le
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ} {i b powT U : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hupper : round.ADom.upperDeg ≤ U) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).ADom.upperDeg ≤ U := by
  rw [paperClaim34CRRound_succ_ADom]
  exact (Nat.div_le_self _ _).trans hupper

/-- Finite local-syntax growth for one §4.6 successor.  This is the exact
formal version of the §4.7 observation that a constant number of CR rounds
keeps each sampled local reader constant-size: the number of tests increments
by one and support is bounded by `max 2` of the previous support. -/
theorem paperClaim34CRRound_succ_localTupleDimension_le_of_bounds
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ} {i b powT Btests Bsupport B : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hb : 2 ≤ b) (hpowT_pos : 0 < powT)
    (hdigits : round.ADom.lowerDeg + 1 ≤ b ^ powT)
    (hgap :
      round.ADom.dim * powT * (b - 1) ≤
        round.ADom.upperDeg / b ^ (powT - 1))
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim : 3 ≤ round.ADom.dim * powT)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (round.ADom.dim * powT)
        (round.ADom.upperDeg / b ^ (powT - 1)) c <
      (crErrorConst A₀ Cp i *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (((round.ADom.upperDeg / b ^ (powT - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hBpos : 1 ≤ B)
    (htests : round.localTestCountBound ≤ Btests)
    (hsupport : round.localReadSupportBound ≤ Bsupport)
    (hB : ((1 + Btests) + productCheckQueryArity baseline.queryArity) *
        max 2 Bsupport ≤ B) :
    (paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline round hA₀ hCp hb hpowT_pos hdigits hgap
        hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
        hbudget).localTupleDimension ≤ B + 2 := by
  apply PaperClaim34CRRound.localTupleDimension_le_of_bounds
    (Btests := 1 + Btests) (Bsupport := max 2 Bsupport)
  · exact hBpos
  · rw [paperClaim34CRRound_succ_localTestCountBound]
    omega
  · rw [paperClaim34CRRound_succ_localReadSupportBound]
    exact Nat.max_le.mpr
      ⟨Nat.le_max_left 2 Bsupport,
        hsupport.trans (Nat.le_max_right 2 Bsupport)⟩
  · exact hB

/-- The final paper §4.6 transition, in the order used by the paper:
linearize the current active domain, compose the resulting linearized active
domain with the SubSp reader, and then expose the many-active linear family
used by coefficient replacement.

This is the final-step counterpart to
`paperClaim34CRRound_succ_of_powerSubstitutionComposition`.  It deliberately
does not apply power-substitution.  The hypotheses are exactly the
final-round §4.7 analytic inputs for the linearized active domain: the inner
SubSp dimension, Raz--Safra threshold, raw chart loss, field square-gap, and
Claim-4.13 budget. -/
noncomputable def paperClaim34SharedLinearActiveReadOutput_of_finalLinearizationThenSubSpComposition
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {K : ℕ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp K ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hlinLower : 1 ≤ round.ADom.lowerDeg)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hdim :
      3 ≤ (Extensions.paperLinearizationExtension round.ADom hlinLower).dom_out.dim)
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp K *
          ρ ^ crExponent K) ^
        ((3 : ℝ) / 4) ≤ 1)
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        (Extensions.paperLinearizationExtension round.ADom hlinLower).dom_out.dim
        1 c <
      (crErrorConst A₀ Cp K *
          ρ ^ crExponent K) ^
        ((3 : ℝ) / 4))
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp K *
            ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3))
    (hfield :
      (1 / (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp K *
            ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4)
    (hbudget :
      C *
          ((crErrorConst A₀ Cp K *
              ρ ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp K *
              ρ ^ crExponent K) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :
    PaperClaim34SharedLinearActiveReadOutput F hcard baseline ρ := by
  classical
  have hρpos := round.readerRho_pos
  letI : Fintype round.Local := round.localFintype
  let : Nonempty round.Local := round.localNonempty
  let : DecidableEq round.Local := round.localDecidableEq
  letI : Fintype round.Act := round.actFintype
  let : DecidableEq round.Act := round.actDecidableEq
  letI : Fintype round.Read := round.readFintype
  let : Nonempty round.Read := round.readNonempty
  let : DecidableEq round.Read := round.readDecidableEq
  let : DecidableEq round.Aux := round.auxDecidableEq
  let E := Extensions.paperLinearizationExtension round.ADom hlinLower
  let Rlin := SharedActiveReadTupleFamily.extendActive E round.R
  let innerT := round.positiveLocalTouchedReadBound
  have hinnerT : 0 < innerT := by
    dsimp [innerT]
    exact round.positiveLocalTouchedReadBound_pos
  have hRlinOuterReadSupportBound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : round.Local),
          ((Rlin.toData e).outerReadSupport ω).card ≤
            round.localTouchedReadBound := by
    intro e ω
    have hbound :=
      (Rlin.toData e).outerReadSupport_card_le ω
        (testCount := round.localTestCountBound)
        (supportBound := round.localReadSupportBound)
        (by
          change (round.R.localTests e ω).length ≤ round.localTestCountBound
          exact round.localTestCountBound_spec e ω)
        (by
          intro L hL
          change L ∈ round.R.localTests e ω at hL
          exact round.localTestSupportBound e ω L hL)
        (by
          intro j
          change (round.R.evaluators e ω j).support.card ≤ round.localReadSupportBound
          exact round.evaluatorSupportBound e ω j)
    simpa [PaperClaim34CRRound.localTouchedReadBound] using hbound
  let xsInner :=
    fun
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : round.Local) =>
        Rlin.boundedReadXs e ω (hRlinOuterReadSupportBound e ω)
  let readIndex :=
    fun
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (ω : round.Local) =>
        Rlin.boundedReadIndex e ω (hRlinOuterReadSupportBound e ω)
  have hreadAct :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : round.Local) (read : round.Read)
        (_ : (Rlin.toData e).outerReadUsed ω read),
          Rlin.readAct e read = round.localActive e ω := by
    intro e ω read hused
    exact
      SharedActiveReadTupleFamily.extendActive_readAct_eq_of_outerReadUsed
        E round.R round.localActive round.localActive_spec e ω read hused
  have hreadPoint :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : round.Local) (read : round.Read)
        (h : (Rlin.toData e).outerReadUsed ω read),
          xsInner e ω (readIndex e ω ⟨read, h⟩) = Rlin.readPoint e read := by
    intro e ω read hused
    exact Rlin.boundedReadXs_boundedReadIndex e ω
      (hRlinOuterReadSupportBound e ω) read hused
  let Rcomp :=
    SubspaceVsPoint.composeActiveSubSpSharedFamily
      (F := F)
      (D := prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
      (Eq := (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (Local := round.Local) (ActOut := round.Act)
      (ReadOut := round.Read) (AuxOut := round.Aux)
      (d := E.dom_out.dim) (k := productCheckQueryArity baseline.queryArity)
      (t := innerT) (s := 1) (r := 1)
      hinnerT (le_refl 1) Rlin xsInner round.localActive readIndex
      hreadAct hreadPoint
  have houterSoundExt :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (Rlin.toData e).ActiveSound
            ρ
            (crErrorConst A₀ Cp K *
              ρ ^ crExponent K) := by
    exact SharedActiveReadTupleFamily.extendActive_activeSound E round.R round.readerSound
  have hF : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hinnerSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (ω : round.Local),
          (SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPActiveReadData
            hinnerT (le_refl 1) (xsInner e ω)).ActiveSound
            ((crErrorConst A₀ Cp K *
                ρ ^ crExponent K) ^
              ((3 : ℝ) / 4))
            (Cp *
              ((crErrorConst A₀ Cp K *
                  ρ ^ crExponent K) ^
                ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) :=
    crSubSpInnerActiveSound_of_threshold
      (F0 := F)
      (Eq := (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (Local := round.Local)
      (d := E.dom_out.dim) (t := innerT) (s := 1) (r := 1)
      (C := C) (c := c) (Cp := Cp)
      (ρ₀ := (crErrorConst A₀ Cp K *
        ρ ^ crExponent K) ^ ((3 : ℝ) / 4))
      hconstants hdim hinnerT (le_refl 1) xsInner
      (Real.rpow_pos_of_pos (crErrorRate_pos hρpos hA₀ hCp K) _)
      hinnerRho_le_one hF hthreshold hrawLoss
      (by
        norm_num
        rw [one_div] at hfield
        exact hfield)
      hbudget
  have hsquare :
      4 * (((SubspaceVsPoint.spDomain F E.dom_out.dim 1 1 (le_refl 1)).upperDeg : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp K *
            ρ ^ crExponent K) ^
          ((3 : ℝ) / 4)) ^ 2 := by
    simp only [SubspaceVsPoint.spDomain_upperDeg]
    nlinarith [hfield]
  have hRcompSound :
      ∀
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          (Rcomp.toData e).ActiveSound
            ρ
            (crErrorConst A₀ Cp (K + 1) *
              ρ ^ crExponent (K + 1)) := by
    exact
      crComposeActiveSubSpSharedFamily_activeSound_step
        (F0 := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := round.Local) (ActOut := round.Act)
        (ReadOut := round.Read) (AuxOut := round.Aux)
        (d := E.dom_out.dim) (k := productCheckQueryArity baseline.queryArity)
        (t := innerT) (s := 1) (r := 1) (K := K)
        hinnerT (le_refl 1) Rlin xsInner round.localActive readIndex
        hreadAct hreadPoint hρpos.le hA₀.le hCp
        (crErrorRate_pos hρpos hA₀ hCp K)
        houterSoundExt hinnerSound hsquare
  refine
    paperClaim34SharedLinearActiveReadOutput_of_sharedLinearizedActiveReadFamily
      F hcard baseline (K + 1) A₀ Cp
      (ADom := SubspaceVsPoint.spDomain F ((innerT - 1) + 3) 1 1 (le_refl 1))
      rfl rfl Rcomp ?_ (1 + round.localTestCountBound) ?_
      (max 2 round.localReadSupportBound) ?_ ?_ ?_
  · intro e i
    exact round.hxs e i
  · intro e ωη
    exact
      SubspaceVsPoint.composeActiveSubSpSharedFamily_localTests_length_le
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := round.Local) (ActOut := round.Act)
        (ReadOut := round.Read) (AuxOut := round.Aux)
        (d := E.dom_out.dim) (k := productCheckQueryArity baseline.queryArity)
        (t := innerT) (s := 1) (r := 1)
        hinnerT (le_refl 1) Rlin xsInner round.localActive readIndex
        hreadAct hreadPoint round.localTestCountBound_spec e ωη.1 ωη.2
  · intro e ωη L hL
    exact
      SubspaceVsPoint.composeActiveSubSpSharedFamily_localTest_support_card_le_concrete
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := round.Local) (ActOut := round.Act)
        (ReadOut := round.Read) (AuxOut := round.Aux)
        (d := E.dom_out.dim) (k := productCheckQueryArity baseline.queryArity)
        (t := innerT) (s := 1) (r := 1)
        hinnerT (le_refl 1) Rlin xsInner round.localActive readIndex
        hreadAct hreadPoint round.localTestSupportBound hL
  · intro e ωη i
    exact
      (SubspaceVsPoint.composeActiveSubSpSharedFamily_evaluator_support_card_le_concrete
        (F := F)
        (D := prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        (Eq := (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
        (Local := round.Local) (ActOut := round.Act)
        (ReadOut := round.Read) (AuxOut := round.Aux)
        (d := E.dom_out.dim) (k := productCheckQueryArity baseline.queryArity)
        (t := innerT) (s := 1) (r := 1)
        hinnerT (le_refl 1) Rlin xsInner round.localActive readIndex
        hreadAct hreadPoint
        round.evaluatorSupportBound e ωη.1 ωη.2 i).trans
        (Nat.le_max_right 2 round.localReadSupportBound)
  · intro e
    exact hRcompSound e

/-- Index `R_i` inside a CR schedule when `i` is one of the
power-substitution rounds.  If there are `N` power-substitution rounds, the
restricted-reader sequence recorded here is `R_0, ..., R_N`; the final
linearization/composition transition is stored separately as `final`. -/
def paperClaim34CRPowerRoundIndex (N : ℕ) (i : Fin N) : Fin (N + 1) :=
  ⟨i.1, by omega⟩

@[simp]
theorem paperClaim34CRPowerRoundIndex_val (N : ℕ) (i : Fin N) :
    (paperClaim34CRPowerRoundIndex N i : ℕ) = (i : ℕ) := by
  rfl

/-- The target `R_{i+1}` of the `i`th power-substitution transition inside a
finite CR schedule recording `R_0, ..., R_N`. -/
def paperClaim34CRPowerRoundSuccIndex (N : ℕ) (i : Fin N) : Fin (N + 1) :=
  ⟨i.1 + 1, by omega⟩

/-- The source `R_{K-1}` for the final linearization transition, where `K` is
the final restricted-reader index and `N = K - 1` is the number of preceding
power-substitution transitions. -/
def paperClaim34CRLinearizationSourceIndex (N : ℕ) : Fin (N + 1) :=
  ⟨N, by omega⟩

/-- Heterogeneous iterator for the finite CR restricted-reader prefix.

The concrete reader/index/active-read types change after every composition
round, so the paper's sequence `R_0, ..., R_N` is indexed by its round number
rather than by one homogeneous list type.  This definition is pure dependent
bookkeeping: it turns a base reader and a successor constructor into
the corresponding typed finite prefix.  The mathematical conditions for the
successor are not part of this iterator. -/
noncomputable def paperClaim34CRRoundIterNat
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) {A₀ Cp : ℝ}
    (base : PaperClaim34CRRound F hcard baseline A₀ Cp 0)
    (step : ∀ i : ℕ,
      PaperClaim34CRRound F hcard baseline A₀ Cp i →
        PaperClaim34CRRound F hcard baseline A₀ Cp (i + 1))
    (i : ℕ) : PaperClaim34CRRound F hcard baseline A₀ Cp i :=
  Nat.rec (motive := fun i => PaperClaim34CRRound F hcard baseline A₀ Cp i)
    base (fun i round => step i round) i

@[simp] theorem paperClaim34CRRoundIterNat_zero
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) {A₀ Cp : ℝ}
    (base : PaperClaim34CRRound F hcard baseline A₀ Cp 0)
    (step : ∀ i : ℕ,
      PaperClaim34CRRound F hcard baseline A₀ Cp i →
        PaperClaim34CRRound F hcard baseline A₀ Cp (i + 1)) :
    paperClaim34CRRoundIterNat F hcard baseline base step 0 = base := by
  rfl

@[simp] theorem paperClaim34CRRoundIterNat_succ
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) {A₀ Cp : ℝ}
    (base : PaperClaim34CRRound F hcard baseline A₀ Cp 0)
    (step : ∀ i : ℕ,
      PaperClaim34CRRound F hcard baseline A₀ Cp i →
        PaperClaim34CRRound F hcard baseline A₀ Cp (i + 1))
    (i : ℕ) :
    paperClaim34CRRoundIterNat F hcard baseline base step (i + 1) =
      step i (paperClaim34CRRoundIterNat F hcard baseline base step i) := by
  rfl

/-- Finite `Fin (N+1)` view of `paperClaim34CRRoundIterNat`. -/
noncomputable def paperClaim34CRRoundIter
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) {A₀ Cp : ℝ}
    (N : ℕ)
    (base : PaperClaim34CRRound F hcard baseline A₀ Cp 0)
    (step : ∀ i : ℕ,
      PaperClaim34CRRound F hcard baseline A₀ Cp i →
        PaperClaim34CRRound F hcard baseline A₀ Cp (i + 1))
    (i : Fin (N + 1)) :
    PaperClaim34CRRound F hcard baseline A₀ Cp i.1 :=
  paperClaim34CRRoundIterNat F hcard baseline base step i.1

@[simp] theorem paperClaim34CRRoundIter_zero
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) {A₀ Cp : ℝ}
    (N : ℕ)
    (base : PaperClaim34CRRound F hcard baseline A₀ Cp 0)
    (step : ∀ i : ℕ,
      PaperClaim34CRRound F hcard baseline A₀ Cp i →
        PaperClaim34CRRound F hcard baseline A₀ Cp (i + 1)) :
    paperClaim34CRRoundIter F hcard baseline N base step
        ⟨0, Nat.succ_pos N⟩ =
      base := by
  rfl

@[simp] theorem paperClaim34CRRoundIter_succ
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) {A₀ Cp : ℝ}
    (N : ℕ)
    (base : PaperClaim34CRRound F hcard baseline A₀ Cp 0)
    (step : ∀ i : ℕ,
      PaperClaim34CRRound F hcard baseline A₀ Cp i →
        PaperClaim34CRRound F hcard baseline A₀ Cp (i + 1))
    (i : Fin N) :
    paperClaim34CRRoundIter F hcard baseline N base step
        (paperClaim34CRPowerRoundSuccIndex N i) =
      step i.1
        (paperClaim34CRRoundIter F hcard baseline N base step
          (paperClaim34CRPowerRoundIndex N i)) := by
  rfl

/-- The SP-base restricted reader with the paper constants `A₀ = Cp = C + 7`,
cast to named schedule constants.  This is only a dependent-type convenience
for the schedule statement below; the underlying object is the concrete
`paperClaim34CRRound_zero_of_spBase`. -/
noncomputable def paperClaim34CRRound_zero_cast_of_spBase
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀ : A₀ = C + 7) (hCp : Cp = C + 7)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    PaperClaim34CRRound F hcard baseline A₀ Cp 0 := by
  subst A₀
  subst Cp
  exact paperClaim34CRRound_zero_of_spBase
    F hcard baseline hregime (Cp := C + 7) hconstants

@[simp] theorem paperClaim34CRRound_zero_cast_ADom_lowerDeg
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀ : A₀ = C + 7) (hCp : Cp = C + 7)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    (paperClaim34CRRound_zero_cast_of_spBase
      F hcard baseline hregime hA₀ hCp hconstants).ADom.lowerDeg =
      D.lowerDeg := by
  intro hwin D
  subst A₀
  subst Cp
  unfold paperClaim34CRRound_zero_cast_of_spBase
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := C + 7) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem paperClaim34CRRound_zero_cast_ADom_upperDeg
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀ : A₀ = C + 7) (hCp : Cp = C + 7)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    let hwin := prodCheck_degreeWindow_of_card_eighth_gt_two F hcard
    let D := prodCheckDomain F baseline.Ψ.d hwin
    (paperClaim34CRRound_zero_cast_of_spBase
      F hcard baseline hregime hA₀ hCp hconstants).ADom.upperDeg =
      D.upperDeg := by
  intro hwin D
  subst A₀
  subst Cp
  unfold paperClaim34CRRound_zero_cast_of_spBase
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := C + 7) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem paperClaim34CRRound_zero_cast_ADom_dim
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀ : A₀ = C + 7) (hCp : Cp = C + 7)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    (paperClaim34CRRound_zero_cast_of_spBase
      F hcard baseline hregime hA₀ hCp hconstants).ADom.dim =
      ((productCheckQueryArity baseline.queryArity - 1) + 3) := by
  subst A₀
  subst Cp
  unfold paperClaim34CRRound_zero_cast_of_spBase
  simp

@[simp] theorem paperClaim34CRRound_zero_cast_localTestCountBound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀ : A₀ = C + 7) (hCp : Cp = C + 7)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    (paperClaim34CRRound_zero_cast_of_spBase
      F hcard baseline hregime hA₀ hCp hconstants).localTestCountBound = 1 := by
  subst A₀
  subst Cp
  unfold paperClaim34CRRound_zero_cast_of_spBase
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := C + 7) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem paperClaim34CRRound_zero_cast_localReadSupportBound
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀ : A₀ = C + 7) (hCp : Cp = C + 7)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    (paperClaim34CRRound_zero_cast_of_spBase
      F hcard baseline hregime hA₀ hCp hconstants).localReadSupportBound = 2 := by
  subst A₀
  subst Cp
  unfold paperClaim34CRRound_zero_cast_of_spBase
  unfold paperClaim34CRRound_zero_of_spBase
  rcases
      GapQSBaseline.spBaseCRRateSyntax_of_thresholds
        (F := F) baseline hcard hregime (Cp := C + 7) hconstants with
    ⟨_, _, _, _, _, _⟩
  rfl

/-- The concrete SP-base reader is the base case of the §4.7 constructor
round invariant. -/
theorem PaperCRSection47ConstructorRoundInvariant.zero_cast_of_spBase
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀ : A₀ = C + 7) (hCp : Cp = C + 7)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp 0
      (paperClaim34CRRound_zero_cast_of_spBase
        F hcard baseline hregime hA₀ hCp hconstants) := by
  constructor
  · simp [GapQSBaseline.paperCRSection47ConstructorLowerDegSeq_zero]
  · simp [GapQSBaseline.paperCRSection47ConstructorUpperDegSeq_zero]
  · simp [GapQSBaseline.paperCRSection47ConstructorDimSeq_zero]
  · simp
  · simp

namespace PaperCRSection47ConstructorRoundInvariant

/-- Invariant-to-reader digit obligation for the §4.7 power-substitution
step. -/
theorem powerDigits
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    {round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ}
    (hinv :
      PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp i round) :
    round.ADom.lowerDeg + 1 ≤
      GapQSBaseline.paperCRSection47PowerBaseForDim
          (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
        GapQSBaseline.paperCRSection47PowerDigitHeight
          (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rw [hinv.lowerDeg_eq]
  exact GapQSBaseline.paperCRSection47PowerDigitHeight_digits _ _

/-- Invariant-to-reader Proposition 4.19 degree-gap conversion. -/
theorem powerGap_of_constructorGap
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    {round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ}
    (hinv :
      PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp i round)
    (hgap :
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)) :
    round.ADom.dim *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        round.ADom.upperDeg /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  rw [hinv.dim_eq, hinv.upperDeg_eq]
  exact hgap

/-- Invariant-to-reader inner-dimension nondegeneracy for the next SubSp
composition. -/
theorem powerInnerDim_ge_three
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    {round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ}
    (hinv :
      PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp i round) :
    3 ≤
      round.ADom.dim *
        GapQSBaseline.paperCRSection47PowerDigitHeight
          (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rw [hinv.dim_eq]
  exact GapQSBaseline.paperCRSection47ConstructorPowerInnerDim_ge_three
    baseline hcard i

/-- Invariant-to-reader tuple-budget bound for the next SubSp composition. -/
theorem powerInnerDim_le_tupleBudget_mul_prodCheckDim
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i N : ℕ}
    {round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ}
    (hinv :
      PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp i round)
    (hD :
      0 <
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim)
    (hi : i ≤ N) :
    round.ADom.dim *
        GapQSBaseline.paperCRSection47PowerDigitHeight
          (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ≤
      (((N + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2) *
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rw [hinv.dim_eq]
  exact
    GapQSBaseline.paperCRSection47ConstructorPowerInnerDim_le_tupleBudget_mul_prodCheckDim
      hD hi

/-- Invariant-to-reader upper-degree window for the next SubSp composition. -/
theorem powerOutputUpperDeg_le_prodCheckUpper
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F} {A₀ Cp ρ : ℝ} {i : ℕ}
    {round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ}
    (hinv :
      PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp i round) :
    round.ADom.upperDeg /
        GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
          (GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  rw [hinv.upperDeg_eq]
  exact
    (Nat.div_le_self _ _).trans
      (GapQSBaseline.paperCRSection47ConstructorUpperDegSeq_le_prodCheckUpper
        baseline hcard i)

end PaperCRSection47ConstructorRoundInvariant

/-- Uniform Lemma 4.2 numeric inputs for every concrete §4.7
power-substitution round maintained by the constructor invariant.

This is the paper's large-field threshold transfer, in the form used by the
constructor: once the invariant identifies the reader round with the
numeric recurrence, the product-check dimension and
upper-degree bounds give the SubSp Lemma 4.2 side conditions. -/
theorem GapQSBaseline.PaperCRLemma33AsymptoticRegime.exists_constructorPowerRound_lemma42Inputs
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (hregime : baseline.paperCRThresholdRegime hcard)
    {A₀ Cp C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp) (hCp_eq : Cp = C + 7)
    (powerRoundCount : ℕ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ i : Fin powerRoundCount,
      ∀ {round : PaperClaim34CRRound F hcard baseline A₀ Cp i.1},
        PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp i.1 round →
        let height :=
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        let base :=
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        let dInner := round.ADom.dim * height
        let rInner := round.ADom.upperDeg / base ^ (height - 1)
        let inner :=
          (crErrorConst A₀ Cp i.1 *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
            ((3 : ℝ) / 4)
        inner ≤ 1 ∧
          C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c < inner ∧
          1 / (Fintype.card F : ℝ) ≤ inner ^ ((1 : ℝ) / 3) ∧
          ((rInner : ℝ) / (Fintype.card F : ℝ)) ≤
            inner ^ (2 : ℕ) / 4 ∧
          C * inner ^ ((1 : ℝ) / 3) +
              SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
            Cp * inner ^ ((1 : ℝ) / 3) := by
  let B : ℕ := ((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2
  have hBpos : 0 < B := by
    dsimp [B]
    omega
  rcases
      GapQSBaseline.exists_crRoundLemma42Inputs_of_bounds_upto
        F baseline hregime hconstants hA₀ hCp hCp_eq hBpos powerRoundCount with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge i round hinv
  let height :=
    GapQSBaseline.paperCRSection47PowerDigitHeight
      (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  let base :=
    GapQSBaseline.paperCRSection47PowerBaseForDim
      (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  have hdim :
      round.ADom.dim * height ≤
        B *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
    dsimp [height, B]
    exact
      PaperCRSection47ConstructorRoundInvariant.powerInnerDim_le_tupleBudget_mul_prodCheckDim
        hinv (by simpa using hasymp.prodCheckDim_pos)
        (Nat.le_of_lt i.2)
  have hupper :
      round.ADom.upperDeg / base ^ (height - 1) ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
    dsimp [base, height]
    exact
      PaperCRSection47ConstructorRoundInvariant.powerOutputUpperDeg_le_prodCheckUpper hinv
  exact hq₀ hlarge i.1 (Nat.le_of_lt i.2) hdim hupper

/-- The Lemma 4.2 numeric side conditions for a concrete §4.7 constructor
power round.

The active round itself is still heterogeneous; this named predicate keeps the
bounded-recursion statements from repeating the full product-check chart and
inner-error expression. -/
def PaperCRSection47ConstructorLemma42InputsAt
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (A₀ Cp C c : ℝ) {i : ℕ} {ρ : ℝ}
    (round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ) : Prop :=
  let height :=
    GapQSBaseline.paperCRSection47PowerDigitHeight
      (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  let base :=
    GapQSBaseline.paperCRSection47PowerBaseForDim
      (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  let dInner := round.ADom.dim * height
  let rInner := round.ADom.upperDeg / base ^ (height - 1)
  let inner :=
    (crErrorConst A₀ Cp i *
        ρ ^ crExponent i) ^
      ((3 : ℝ) / 4)
  inner ≤ 1 ∧
    C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c < inner ∧
    1 / (Fintype.card F : ℝ) ≤ inner ^ ((1 : ℝ) / 3) ∧
    ((rInner : ℝ) / (Fintype.card F : ℝ)) ≤ inner ^ (2 : ℕ) / 4 ∧
    C * inner ^ ((1 : ℝ) / 3) +
        SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
      Cp * inner ^ ((1 : ℝ) / 3)

/-- A single concrete round together with the §4.7 constructor invariant that
identifies its active parameters with the paper recurrence. -/
structure PaperCRSection47ConstructorRoundState
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) (A₀ Cp : ℝ) (i : ℕ)
    (ρ : ℝ := GapQSBaseline.claim34ReaderRho F) where
  round : PaperClaim34CRRound F hcard baseline A₀ Cp i ρ
  invariant :
    PaperCRSection47ConstructorRoundInvariant F hcard baseline A₀ Cp i round

namespace PaperCRSection47ConstructorRoundState

/-- The concrete SP base reader as a §4.7 constructor state. -/
noncomputable def zeroOfSPBase
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀ : A₀ = C + 7) (hCp : Cp = C + 7)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) :
    PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp 0 where
  round :=
    paperClaim34CRRound_zero_cast_of_spBase
      F hcard baseline hregime hA₀ hCp hconstants
  invariant :=
    PaperCRSection47ConstructorRoundInvariant.zero_cast_of_spBase
      F hcard baseline hregime hA₀ hCp hconstants

/-- One valid §4.6 power-substitution/composition step advances a
constructor state and preserves the §4.7 recurrence invariant. -/
noncomputable def succOfPowerSubstitutionComposition
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ} {i : ℕ}
    (state : PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hconstructorGap :
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (hinputs :
      PaperCRSection47ConstructorLemma42InputsAt F hcard baseline A₀ Cp C c
        state.round) :
    PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp (i + 1) ρ := by
  let height :=
    GapQSBaseline.paperCRSection47PowerDigitHeight
      (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  let base :=
    GapQSBaseline.paperCRSection47PowerBaseForDim
      (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  have hb : 2 ≤ base := by
    dsimp [base]
    exact GapQSBaseline.paperCRSection47PowerBaseForDim_ge_two _ _
  have hheight_pos : 0 < height := by
    dsimp [height]
    exact GapQSBaseline.paperCRSection47PowerDigitHeight_pos _ _
  have hdigits : state.round.ADom.lowerDeg + 1 ≤ base ^ height := by
    dsimp [base, height]
    exact PaperCRSection47ConstructorRoundInvariant.powerDigits state.invariant
  have hgap :
      state.round.ADom.dim * height * (base - 1) ≤
        state.round.ADom.upperDeg / base ^ (height - 1) := by
    dsimp [base, height]
    exact
      PaperCRSection47ConstructorRoundInvariant.powerGap_of_constructorGap
        state.invariant hconstructorGap
  have hdim : 3 ≤ state.round.ADom.dim * height := by
    dsimp [height]
    exact PaperCRSection47ConstructorRoundInvariant.powerInnerDim_ge_three
      state.invariant
  dsimp [PaperCRSection47ConstructorLemma42InputsAt, base, height] at hinputs
  rcases hinputs with
    ⟨hinnerRho_le_one, hthreshold, hrawLoss, hfield, hbudget⟩
  let nextRound :=
    paperClaim34CRRound_succ_of_powerSubstitutionComposition
      F hcard baseline state.round hA₀ hCp hb hheight_pos hdigits hgap
      hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield hbudget
  exact
    { round := nextRound
      invariant := by
        dsimp [nextRound]
        exact
          PaperCRSection47ConstructorRoundInvariant.succ_of_powerSubstitutionComposition
            F hcard baseline state.round state.invariant hA₀ hCp
            (by rfl) (by rfl) hb hheight_pos hdigits hgap
            hconstants hdim hinnerRho_le_one hthreshold hrawLoss hfield
            hbudget }

end PaperCRSection47ConstructorRoundState

/-- Bounded heterogeneous recursive construction of the §4.7 constructor
states.

Unlike the all-`Nat` iterator `paperClaim34CRRoundIterNat`, this definition only asks for the
Proposition 4.19 gap and Lemma 4.2 threshold inputs on the finite range
`i < N`, matching the paper's constant-length recurrence. -/
noncomputable def paperCRSection47ConstructorBoundedStateFrom
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c ρ : ℝ}
    (base : PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp 0 ρ)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (N : ℕ)
    (hgap : ∀ i : Fin N,
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i.1 *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i.1 /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (hinputs : ∀ i : Fin N,
      ∀ state :
        PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i.1 ρ,
        PaperCRSection47ConstructorLemma42InputsAt F hcard baseline A₀ Cp C c
          state.round) :
    (i : ℕ) → i ≤ N →
      PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i ρ
  | 0, _ =>
      base
  | i + 1, hi =>
      let prev :=
        paperCRSection47ConstructorBoundedStateFrom
          F hcard baseline base hA₀ hCp hconstants
          N hgap hinputs i (Nat.le_of_succ_le hi)
      let idx : Fin N := ⟨i, Nat.lt_of_succ_le hi⟩
      PaperCRSection47ConstructorRoundState.succOfPowerSubstitutionComposition
        F hcard baseline prev hA₀ hCp hconstants (hgap idx)
        (hinputs idx prev)

/-- The bounded constructor at the original eighth-power rate. -/
noncomputable def paperCRSection47ConstructorBoundedState
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀_eq : A₀ = C + 7) (hCp_eq : Cp = C + 7)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (N : ℕ)
    (hgap : ∀ i : Fin N,
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i.1 *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i.1 /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (hinputs : ∀ i : Fin N,
      ∀ state :
        PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i.1,
        PaperCRSection47ConstructorLemma42InputsAt F hcard baseline A₀ Cp C c
          state.round) :
    (i : ℕ) → i ≤ N →
      PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i :=
  paperCRSection47ConstructorBoundedStateFrom F hcard baseline
    (PaperCRSection47ConstructorRoundState.zeroOfSPBase
      F hcard baseline hregime hA₀_eq hCp_eq hconstants)
    hA₀ hCp hconstants N hgap hinputs

@[simp] theorem paperCRSection47ConstructorBoundedState_zero
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀_eq : A₀ = C + 7) (hCp_eq : Cp = C + 7)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (N : ℕ) (hzero : 0 ≤ N)
    (hgap : ∀ i : Fin N,
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i.1 *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i.1 /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (hinputs : ∀ i : Fin N,
      ∀ state :
        PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i.1,
        PaperCRSection47ConstructorLemma42InputsAt F hcard baseline A₀ Cp C c
          state.round) :
    paperCRSection47ConstructorBoundedState
        F hcard baseline hregime hA₀_eq hCp_eq hA₀ hCp hconstants
        N hgap hinputs 0 hzero =
      PaperCRSection47ConstructorRoundState.zeroOfSPBase
        F hcard baseline hregime hA₀_eq hCp_eq hconstants := by
  rfl

@[simp] theorem paperCRSection47ConstructorBoundedState_succ
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀_eq : A₀ = C + 7) (hCp_eq : Cp = C + 7)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (N i : ℕ) (hi : i + 1 ≤ N)
    (hgap : ∀ i : Fin N,
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i.1 *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i.1 /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (hinputs : ∀ i : Fin N,
      ∀ state :
        PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i.1,
        PaperCRSection47ConstructorLemma42InputsAt F hcard baseline A₀ Cp C c
          state.round) :
    paperCRSection47ConstructorBoundedState
        F hcard baseline hregime hA₀_eq hCp_eq hA₀ hCp hconstants
        N hgap hinputs (i + 1) hi =
      let prev :=
        paperCRSection47ConstructorBoundedState
          F hcard baseline hregime hA₀_eq hCp_eq hA₀ hCp hconstants
          N hgap hinputs i (Nat.le_of_succ_le hi)
      let idx : Fin N := ⟨i, Nat.lt_of_succ_le hi⟩
      PaperCRSection47ConstructorRoundState.succOfPowerSubstitutionComposition
        F hcard baseline prev hA₀ hCp hconstants (hgap idx)
        (hinputs idx prev) := by
  rfl

/-- The bounded constructor state is independent of the particular proof of
the bound `i ≤ N`. -/
theorem paperCRSection47ConstructorBoundedState_eq_of_le
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    {A₀ Cp C c : ℝ}
    (hregime : GapQSBaseline.PaperSPThresholds baseline hcard C c)
    (hA₀_eq : A₀ = C + 7) (hCp_eq : Cp = C + 7)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (N i : ℕ)
    (hgap : ∀ i : Fin N,
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i.1 *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i.1 /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1))
    (hinputs : ∀ i : Fin N,
      ∀ state :
        PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i.1,
        PaperCRSection47ConstructorLemma42InputsAt F hcard baseline A₀ Cp C c
          state.round)
    (hi₁ hi₂ : i ≤ N) :
    paperCRSection47ConstructorBoundedState
        F hcard baseline hregime hA₀_eq hCp_eq hA₀ hCp hconstants
        N hgap hinputs i hi₁ =
      paperCRSection47ConstructorBoundedState
        F hcard baseline hregime hA₀_eq hCp_eq hA₀ hCp hconstants
        N hgap hinputs i hi₂ := by
  induction i with
  | zero =>
      rfl
  | succ i ih =>
      have hprev :
          paperCRSection47ConstructorBoundedState
              F hcard baseline hregime hA₀_eq hCp_eq hA₀ hCp hconstants
              N hgap hinputs i (Nat.le_of_succ_le hi₁) =
            paperCRSection47ConstructorBoundedState
              F hcard baseline hregime hA₀_eq hCp_eq hA₀ hCp hconstants
              N hgap hinputs i (Nat.le_of_succ_le hi₂) :=
        ih (Nat.le_of_succ_le hi₁) (Nat.le_of_succ_le hi₂)
      cases hprev
      have hidx :
          (⟨i, Nat.lt_of_succ_le hi₁⟩ : Fin N) =
            ⟨i, Nat.lt_of_succ_le hi₂⟩ := by
        ext
        rfl
      cases hidx
      rfl

/-- **DFKRS §4.7 recursive round skeleton.**

This is the part of the CR recurrence that does not involve the Lemma 4.2
threshold numerics.  It records the
heterogeneous restricted-reader prefix `R₀, ..., R_{i₀+1}`, the exact §4.6
power-substitution bases/heights, the Proposition 4.19 digit and degree-gap
checks, and the tuple/upper-degree bounds needed to apply the inner SubSp
reader in each round.

The theorem producing this skeleton is the §4.7 construction together with the
lower/upper-gap argument: it builds the recursive prefix and proves the two late
gap checks after the positive-prefix Equation (4.24) argument, namely the
pre-critical polylogarithmic transition and the final base-`2` transition. -/
structure PaperCRSection47RecursiveRoundSkeleton
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (powerRoundCount : ℕ)
    (A₀ Cp C c : ℝ)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hA₀_eq : A₀ = C + 7) (hCp_eq : Cp = C + 7)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp) where
  powerRoundCount_eq :
    powerRoundCount = GapQSBaseline.paperCRSection47PowerRoundCount hasymp.beta
  rounds : (i : Fin (powerRoundCount + 1)) →
    PaperClaim34CRRound F hcard baseline A₀ Cp i.1
  roundZero_eq :
    rounds ⟨0, Nat.succ_pos powerRoundCount⟩ =
      paperClaim34CRRound_zero_cast_of_spBase
        F hcard baseline (hregime.toSPThresholds hconstants) hA₀_eq hCp_eq hconstants
  powerBase : Fin powerRoundCount → ℕ
  powerHeight : Fin powerRoundCount → ℕ
  powerHeight_le_dim : ∀ i : Fin powerRoundCount,
    powerHeight i ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  powerHeight_eq : ∀ i : Fin powerRoundCount,
    powerHeight i =
      GapQSBaseline.paperCRSection47PowerDigitHeight
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  powerBase_eq : ∀ i : Fin powerRoundCount,
    powerBase i =
      GapQSBaseline.paperCRSection47PowerBaseForDim
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  powerBase_ge_two : ∀ i : Fin powerRoundCount, 2 ≤ powerBase i
  powerHeight_pos : ∀ i : Fin powerRoundCount, 0 < powerHeight i
  powerDigits : ∀ i : Fin powerRoundCount,
    ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg + 1) ≤
      powerBase i ^ powerHeight i
  powerGap : ∀ i : Fin powerRoundCount,
    (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        powerHeight i * (powerBase i - 1) ≤
      (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        powerBase i ^ (powerHeight i - 1)
  powerInnerDim : ∀ i : Fin powerRoundCount,
    3 ≤ (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
      powerHeight i
  powerInnerDim_le_tupleBudget_mul_prodCheckDim : ∀ i : Fin powerRoundCount,
    (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        powerHeight i ≤
      (((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2) *
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  powerOutputUpperDeg_le_prodCheckUpper : ∀ i : Fin powerRoundCount,
    (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        powerBase i ^ (powerHeight i - 1) ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg
  roundSucc_eq_of : ∀ i : Fin powerRoundCount,
    (hinnerRho_le_one :
      (crErrorConst A₀ Cp i.1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
        ((3 : ℝ) / 4) ≤ 1) →
    (hthreshold :
      C * RazSafra.rs97ErrorScalePlus (F := F)
        ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
          powerHeight i)
        ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
          powerBase i ^ (powerHeight i - 1)) c <
      (crErrorConst A₀ Cp i.1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
        ((3 : ℝ) / 4)) →
    (hrawLoss :
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) →
    (hfield :
      ((((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
              powerBase i ^ (powerHeight i - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4) →
    (hbudget :
      C *
          ((crErrorConst A₀ Cp i.1 *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i.1 *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)) →
    rounds (paperClaim34CRPowerRoundSuccIndex powerRoundCount i) =
      paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i))
        hA₀ hCp (powerBase_ge_two i) (powerHeight_pos i)
        (powerDigits i) (powerGap i) hconstants (powerInnerDim i)
        hinnerRho_le_one hthreshold hrawLoss hfield hbudget

/-- **DFKRS §4.7 recursive round skeleton theorem.**

This is the main mathematical step of the CR recurrence
itself.  It states the finite
large-field consequence of the paper's Lemma 3.3 asymptotic regime, namely
that the rounded recurrence constructs `R₀, ..., R_{i₀+1}` and preserves the
Proposition 4.19 lower/upper-degree gap through the pre-critical and final
base-`2` rounds. -/
theorem exists_paperCRSection47RecursiveRoundSkeleton_of_lemma33AsymptoticRegime
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A₀ Cp C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hA₀_eq : A₀ = C + 7) (hCp_eq : Cp = C + 7)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (powerRoundCount : ℕ)
    (hpowerRoundCount_eq :
      powerRoundCount = GapQSBaseline.paperCRSection47PowerRoundCount hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      Nonempty
        (PaperCRSection47RecursiveRoundSkeleton F hcard baseline hregime hasymp
          powerRoundCount A₀ Cp C c hconstants hA₀_eq hCp_eq hA₀ hCp) := by
  classical
  have hA₀_one : 1 ≤ A₀ := by
    rw [hA₀_eq]
    linarith [hconstants.1]
  rcases
      hasymp.exists_constructorPowerRound_powerGaps
        powerRoundCount hpowerRoundCount_eq with
    ⟨qGap, hqGap⟩
  rcases
      hasymp.exists_constructorPowerRound_lemma42Inputs
        hregime hconstants hA₀_one hCp hCp_eq powerRoundCount with
    ⟨qInputs, hqInputs⟩
  refine ⟨max qGap qInputs, ?_⟩
  intro hlarge
  have hlargeGap : qGap ≤ (Fintype.card F : ℝ) :=
    (le_max_left qGap qInputs).trans hlarge
  have hlargeInputs : qInputs ≤ (Fintype.card F : ℝ) :=
    (le_max_right qGap qInputs).trans hlarge
  let hgap : ∀ i : Fin powerRoundCount,
      GapQSBaseline.paperCRSection47ConstructorDimSeq baseline i.1 *
          GapQSBaseline.paperCRSection47PowerDigitHeight
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
          (GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) ≤
        GapQSBaseline.paperCRSection47ConstructorUpperDegSeq baseline hcard i.1 /
          GapQSBaseline.paperCRSection47PowerBaseForDim
            (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim ^
            (GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) :=
    fun i => hqGap hlargeGap i
  let hinputs : ∀ i : Fin powerRoundCount,
      ∀ state :
        PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp i.1,
        PaperCRSection47ConstructorLemma42InputsAt F hcard baseline A₀ Cp C c
          state.round := by
    intro i state
    simpa [PaperCRSection47ConstructorLemma42InputsAt] using
      hqInputs hlargeInputs i state.invariant
  let stateAt :=
    paperCRSection47ConstructorBoundedState
      F hcard baseline (hregime.toSPThresholds hconstants) hA₀_eq hCp_eq hA₀ hCp hconstants
      powerRoundCount hgap hinputs
  let roundState :
      (j : Fin (powerRoundCount + 1)) →
        PaperCRSection47ConstructorRoundState F hcard baseline A₀ Cp j.1 :=
    fun j => stateAt j.1 (Nat.le_of_lt_succ j.2)
  let rounds : (j : Fin (powerRoundCount + 1)) →
      PaperClaim34CRRound F hcard baseline A₀ Cp j.1 :=
    fun j => (roundState j).round
  let powerBase : Fin powerRoundCount → ℕ := fun i =>
    GapQSBaseline.paperCRSection47PowerBaseForDim
      (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  let powerHeight : Fin powerRoundCount → ℕ := fun i =>
    GapQSBaseline.paperCRSection47PowerDigitHeight
      (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  exact ⟨
    { powerRoundCount_eq := hpowerRoundCount_eq
      rounds := rounds
      roundZero_eq := by
        rfl
      powerBase := powerBase
      powerHeight := powerHeight
      powerHeight_le_dim := by
        intro i
        dsimp [powerHeight]
        exact GapQSBaseline.paperCRSection47PowerDigitHeight_le_dim
          (s := GapQSBaseline.paperCRSection47ConstructorLowerDegSeq
            baseline hcard i.1)
          (by simpa using hasymp.prodCheckDim_pos)
      powerHeight_eq := by
        intro i
        have hinv :=
          (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).invariant
        have hlow :
            (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg =
              GapQSBaseline.paperCRSection47ConstructorLowerDegSeq
                baseline hcard i.1 := by
          simpa [rounds, roundState, paperClaim34CRPowerRoundIndex] using
            hinv.lowerDeg_eq
        change
          GapQSBaseline.paperCRSection47PowerDigitHeight
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim =
            GapQSBaseline.paperCRSection47PowerDigitHeight
              (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        rw [hlow]
      powerBase_eq := by
        intro i
        have hinv :=
          (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).invariant
        have hlow :
            (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg =
              GapQSBaseline.paperCRSection47ConstructorLowerDegSeq
                baseline hcard i.1 := by
          simpa [rounds, roundState, paperClaim34CRPowerRoundIndex] using
            hinv.lowerDeg_eq
        change
          GapQSBaseline.paperCRSection47PowerBaseForDim
              (GapQSBaseline.paperCRSection47ConstructorLowerDegSeq baseline hcard i.1)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim =
            GapQSBaseline.paperCRSection47PowerBaseForDim
              (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
        rw [hlow]
      powerBase_ge_two := by
        intro i
        dsimp [powerBase]
        exact GapQSBaseline.paperCRSection47PowerBaseForDim_ge_two _ _
      powerHeight_pos := by
        intro i
        dsimp [powerHeight]
        exact GapQSBaseline.paperCRSection47PowerDigitHeight_pos _ _
      powerDigits := by
        intro i
        exact
          (by
            have hinv :=
              (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).invariant
            simpa [rounds, roundState, powerBase, powerHeight,
              paperClaim34CRPowerRoundIndex] using
              PaperCRSection47ConstructorRoundInvariant.powerDigits hinv)
      powerGap := by
        intro i
        have hinv :=
          (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).invariant
        simpa [rounds, roundState, powerBase, powerHeight,
          paperClaim34CRPowerRoundIndex] using
          PaperCRSection47ConstructorRoundInvariant.powerGap_of_constructorGap
            hinv (hgap i)
      powerInnerDim := by
        intro i
        have hinv :=
          (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).invariant
        simpa [rounds, roundState, powerHeight,
          paperClaim34CRPowerRoundIndex] using
          PaperCRSection47ConstructorRoundInvariant.powerInnerDim_ge_three hinv
      powerInnerDim_le_tupleBudget_mul_prodCheckDim := by
        intro i
        have hinv :=
          (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).invariant
        simpa [rounds, roundState, powerHeight,
          paperClaim34CRPowerRoundIndex] using
          PaperCRSection47ConstructorRoundInvariant.powerInnerDim_le_tupleBudget_mul_prodCheckDim
            hinv (by simpa using hasymp.prodCheckDim_pos) (Nat.le_of_lt i.2)
      powerOutputUpperDeg_le_prodCheckUpper := by
        intro i
        have hinv :=
          (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).invariant
        simpa [rounds, roundState, powerBase, powerHeight,
          paperClaim34CRPowerRoundIndex] using
          PaperCRSection47ConstructorRoundInvariant.powerOutputUpperDeg_le_prodCheckUpper
            hinv
      roundSucc_eq_of := by
        intro i hinnerRho_le_one hthreshold hrawLoss hfield hbudget
        let src := paperClaim34CRPowerRoundIndex powerRoundCount i
        let dst := paperClaim34CRPowerRoundSuccIndex powerRoundCount i
        have hdst :
            roundState dst =
              PaperCRSection47ConstructorRoundState.succOfPowerSubstitutionComposition
                F hcard baseline (roundState src) hA₀ hCp hconstants (hgap i)
                (hinputs i (roundState src)) := by
          dsimp [roundState, stateAt, dst, src,
            paperClaim34CRPowerRoundSuccIndex, paperClaim34CRPowerRoundIndex]
          rw [paperCRSection47ConstructorBoundedState_succ]
        have hround := congrArg PaperCRSection47ConstructorRoundState.round hdst
        dsimp [src, dst, rounds] at hround ⊢
        rw [hround]
        change
          (PaperCRSection47ConstructorRoundState.succOfPowerSubstitutionComposition
              F hcard baseline
              (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i))
              hA₀ hCp hconstants (hgap i)
              (hinputs i
                (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)))).round =
            paperClaim34CRRound_succ_of_powerSubstitutionComposition
              F hcard baseline
              (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).round
              hA₀ hCp _ _ _ _ hconstants _ hinnerRho_le_one hthreshold
              hrawLoss hfield hbudget
        generalize hcanonical_eq :
          hinputs i (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)) =
            canonicalInputs
        rcases canonicalInputs with
          ⟨hinnerRho₀, hthreshold₀, hrawLoss₀, hfield₀, hbudget₀⟩
        dsimp [PaperCRSection47ConstructorRoundState.succOfPowerSubstitutionComposition]
        exact
          paperClaim34CRRound_succ_of_powerSubstitutionComposition_all_proof_irrel
            F hcard baseline (roundState (paperClaim34CRPowerRoundIndex powerRoundCount i)).round
            hA₀ hCp _ _ _ _ _ _ _ _ hconstants _ _
            hinnerRho₀ hinnerRho_le_one hthreshold₀ hthreshold
            hrawLoss₀ hrawLoss hfield₀ hfield hbudget₀ hbudget }⟩

/-- **DFKRS §4.7 finite recursive CR schedule datum.**

This is the recurrence output before the final Proposition 4.20
linearization transport. It records the recursive reader sequence
`R_0, ..., R_N`, the rounded power-substitution bases and heights, every
Proposition 4.19 degree-gap check, every Lemma 4.2 numeric input for the
intermediate composition, and the exact successor equations for the active
degree/dimension recurrences used by the independent stopping theorem.

The theorem below is the §4.7 recurrence-construction theorem: it derives this datum
from the paper's `β,c₁,c₂`,
`|F| = 2^{Θ(log^β n)}`, `d = Θ(log^{1-β} n)`,
`s ≤ |F|^{c₁}`, and `r ≥ |F|^{c₂}` assumptions. -/
structure PaperCRSection47RecursiveScheduleData
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    (powerRoundCount : ℕ)
    (A₀ Cp C c : ℝ)
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c) where
  powerRoundCount_eq :
    powerRoundCount = GapQSBaseline.paperCRSection47PowerRoundCount hasymp.beta
  A₀_eq : A₀ = C + 7
  Cp_eq : Cp = C + 7
  A₀_pos : 0 < A₀
  Cp_nonneg : 0 ≤ Cp
  rounds : (i : Fin (powerRoundCount + 1)) →
    PaperClaim34CRRound F hcard baseline A₀ Cp i.1
  roundZero_eq :
    rounds ⟨0, Nat.succ_pos powerRoundCount⟩ =
      paperClaim34CRRound_zero_cast_of_spBase
        F hcard baseline (hregime.toSPThresholds hconstants) A₀_eq Cp_eq hconstants
  powerBase : Fin powerRoundCount → ℕ
  powerHeight : Fin powerRoundCount → ℕ
  /-- The power-substitution digit height is always within the product-check
  dimension budget.  This is the rounded finite version of Proposition 4.19's
  `t = log^b(s+1)` after §4.6 chooses the base from the product-check
  dimension budget. -/
  powerHeight_le_dim : ∀ i : Fin powerRoundCount,
    powerHeight i ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  /-- The exact Proposition 4.19 digit height for the §4.6 base chosen from
  the product-check dimension budget. -/
  powerHeight_eq : ∀ i : Fin powerRoundCount,
    powerHeight i =
      GapQSBaseline.paperCRSection47PowerDigitHeight
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  /-- The §4.6 rounded base
  `max{(s_*(R_i)+1)^(1/log^{1-β} n),2}`, formalized as the least integer base
  whose exact digit height fits in the product-check dimension budget. -/
  powerBase_eq : ∀ i : Fin powerRoundCount,
    powerBase i =
      GapQSBaseline.paperCRSection47PowerBaseForDim
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  powerBase_ge_two : ∀ i : Fin powerRoundCount, 2 ≤ powerBase i
  powerHeight_pos : ∀ i : Fin powerRoundCount, 0 < powerHeight i
  powerDigits : ∀ i : Fin powerRoundCount,
    ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg + 1) ≤
      powerBase i ^ powerHeight i
  powerGap : ∀ i : Fin powerRoundCount,
    (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        powerHeight i * (powerBase i - 1) ≤
      (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        powerBase i ^ (powerHeight i - 1)
  powerInnerDim : ∀ i : Fin powerRoundCount,
    3 ≤ (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
      powerHeight i
  powerInnerRho_le_one : ∀ i : Fin powerRoundCount,
    (crErrorConst A₀ Cp i.1 *
        (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
      ((3 : ℝ) / 4) ≤ 1
  powerThreshold : ∀ i : Fin powerRoundCount,
    C * RazSafra.rs97ErrorScalePlus (F := F)
      ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        powerHeight i)
      ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        powerBase i ^ (powerHeight i - 1)) c <
    (crErrorConst A₀ Cp i.1 *
        (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
      ((3 : ℝ) / 4)
  powerRawLoss : ∀ i : Fin powerRoundCount,
    1 / (Fintype.card F : ℝ) ≤
      ((crErrorConst A₀ Cp i.1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
        ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)
  powerField : ∀ i : Fin powerRoundCount,
    ((((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
            powerBase i ^ (powerHeight i - 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) ≤
      ((crErrorConst A₀ Cp i.1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
        ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4
  powerBudget : ∀ i : Fin powerRoundCount,
    C *
        ((crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
        SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
      Cp *
        ((crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)
  roundSucc_eq : ∀ i : Fin powerRoundCount,
    rounds (paperClaim34CRPowerRoundSuccIndex powerRoundCount i) =
      paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i))
        A₀_pos Cp_nonneg (powerBase_ge_two i) (powerHeight_pos i)
        (powerDigits i) (powerGap i) hconstants (powerInnerDim i)
        (by simpa using powerInnerRho_le_one i)
        (by simpa using powerThreshold i)
        (by simpa using powerRawLoss i)
        (by simpa using powerField i)
        (by simpa using powerBudget i)

namespace PaperCRSection47RecursiveScheduleData

/-- Source-level active-dimension recurrence after one
power-substitution/composition transition. -/
theorem powerSucc_ADom_dim_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin powerRoundCount) :
    (data.rounds
      (paperClaim34CRPowerRoundSuccIndex powerRoundCount i)).ADom.dim =
      (data.rounds
        (paperClaim34CRPowerRoundIndex powerRoundCount i)).localTupleDimension := by
  rw [data.roundSucc_eq i]
  simp

/-- Source-level lower-degree recurrence:
`s_*(R_{i+1}) = d_*(R_i) t_i (b_i - 1)`. -/
theorem powerSucc_ADom_lowerDeg_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin powerRoundCount) :
    (data.rounds
      (paperClaim34CRPowerRoundSuccIndex powerRoundCount i)).ADom.lowerDeg =
      (data.rounds
        (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        data.powerHeight i * (data.powerBase i - 1) := by
  rw [data.roundSucc_eq i]
  simp

/-- Source-level lower-degree recurrence with the exact §4.6
base/height substituted in. -/
theorem powerSucc_ADom_lowerDeg_eq_powerDigit
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin powerRoundCount) :
    (data.rounds
      (paperClaim34CRPowerRoundSuccIndex powerRoundCount i)).ADom.lowerDeg =
      (data.rounds
        (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        GapQSBaseline.paperCRSection47PowerDigitHeight
          (data.rounds
            (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
        (GapQSBaseline.paperCRSection47PowerBaseForDim
          (data.rounds
            (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  rw [data.powerSucc_ADom_lowerDeg_eq i, data.powerBase_eq i,
    data.powerHeight_eq i]

/-- Source-level upper-degree recurrence:
`r_*(R_{i+1}) = r_*(R_i) / b_i^(t_i-1)`. -/
theorem powerSucc_ADom_upperDeg_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin powerRoundCount) :
    (data.rounds
      (paperClaim34CRPowerRoundSuccIndex powerRoundCount i)).ADom.upperDeg =
      (data.rounds
        (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        data.powerBase i ^ (data.powerHeight i - 1) := by
  rw [data.roundSucc_eq i]
  simp

/-- Source-level upper-degree recurrence with the exact §4.6
base/height substituted in. -/
theorem powerSucc_ADom_upperDeg_eq_powerDigit
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin powerRoundCount) :
    (data.rounds
      (paperClaim34CRPowerRoundSuccIndex powerRoundCount i)).ADom.upperDeg =
      (data.rounds
        (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        (GapQSBaseline.paperCRSection47PowerBaseForDim
          (data.rounds
            (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
          (GapQSBaseline.paperCRSection47PowerDigitHeight
            (data.rounds
              (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  rw [data.powerSucc_ADom_upperDeg_eq i, data.powerBase_eq i,
    data.powerHeight_eq i]

/-- The lower-degree sequence of the finite recursive CR prefix, viewed as an
ordinary natural-indexed sequence for the §4.7 recurrence lemmas. Values past
the stored prefix are irrelevant and set to `0`. -/
def activeLowerDegSeq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : ℕ) : ℕ :=
  if h : i < powerRoundCount + 1 then
    (data.rounds ⟨i, h⟩).ADom.lowerDeg
  else
    0

/-- The active-dimension sequence of the finite recursive CR prefix. -/
def activeDimSeq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : ℕ) : ℕ :=
  if h : i < powerRoundCount + 1 then
    (data.rounds ⟨i, h⟩).ADom.dim
  else
    0

/-- The active upper-degree sequence of the finite recursive CR prefix. -/
def activeUpperDegSeq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : ℕ) : ℕ :=
  if h : i < powerRoundCount + 1 then
    (data.rounds ⟨i, h⟩).ADom.upperDeg
  else
    0

/-- The recursive prefix starts at the product-check lower-degree window. -/
theorem activeLowerDegSeq_zero
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants) :
    data.activeLowerDegSeq 0 =
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg := by
  unfold activeLowerDegSeq
  rw [dite_eq_left (Nat.succ_pos powerRoundCount), data.roundZero_eq]
  simp

/-- The recursive prefix starts at the product-check upper-degree window. -/
theorem activeUpperDegSeq_zero
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants) :
    data.activeUpperDegSeq 0 =
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  unfold activeUpperDegSeq
  rw [dite_eq_left (Nat.succ_pos powerRoundCount), data.roundZero_eq]
  simp

/-- Natural-indexed lower-degree recurrence for the recursive prefix, using
the exact §4.6 base and Proposition 4.19 digit height. -/
theorem activeLowerDegSeq_succ_eq_powerDigit
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    {i : ℕ} (hi : i < powerRoundCount) :
    data.activeLowerDegSeq (i + 1) =
      data.activeDimSeq i *
        GapQSBaseline.paperCRSection47PowerDigitHeight
          (data.activeLowerDegSeq i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
        (GapQSBaseline.paperCRSection47PowerBaseForDim
          (data.activeLowerDegSeq i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  let idx : Fin powerRoundCount := ⟨i, hi⟩
  have hsuccIdx :
      (⟨i + 1, by omega⟩ : Fin (powerRoundCount + 1)) =
        paperClaim34CRPowerRoundSuccIndex powerRoundCount idx := by
    ext
    rfl
  have hprevIdx :
      (⟨i, by omega⟩ : Fin (powerRoundCount + 1)) =
        paperClaim34CRPowerRoundIndex powerRoundCount idx := by
    ext
    rfl
  unfold activeLowerDegSeq activeDimSeq
  rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
  rw [hsuccIdx, hprevIdx]
  rw [data.roundSucc_eq idx]
  simp [data.powerBase_eq idx, data.powerHeight_eq idx, idx]

/-- Natural-indexed upper-degree recurrence for the recursive prefix, using
the exact §4.6 base and Proposition 4.19 digit height. -/
theorem activeUpperDegSeq_succ_eq_powerDigit
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    {i : ℕ} (hi : i < powerRoundCount) :
    data.activeUpperDegSeq (i + 1) =
      data.activeUpperDegSeq i /
        (GapQSBaseline.paperCRSection47PowerBaseForDim
          (data.activeLowerDegSeq i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
          (GapQSBaseline.paperCRSection47PowerDigitHeight
            (data.activeLowerDegSeq i)
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  let idx : Fin powerRoundCount := ⟨i, hi⟩
  have hsuccIdx :
      (⟨i + 1, by omega⟩ : Fin (powerRoundCount + 1)) =
        paperClaim34CRPowerRoundSuccIndex powerRoundCount idx := by
    ext
    rfl
  have hprevIdx :
      (⟨i, by omega⟩ : Fin (powerRoundCount + 1)) =
        paperClaim34CRPowerRoundIndex powerRoundCount idx := by
    ext
    rfl
  unfold activeUpperDegSeq activeLowerDegSeq
  rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
  rw [hsuccIdx, hprevIdx]
  rw [data.roundSucc_eq idx]
  simp [data.powerBase_eq idx, data.powerHeight_eq idx, idx]

/-- Every active upper degree in the recursive prefix is bounded by the
initial product-check upper-degree window. This is the finite formal version
of the monotonic part of §4.7's ratio calculation:
`r_*(R_{i+1}) = r_*(R_i)/b_i^{t_i-1}`. -/
theorem activeUpperDegSeq_le_prodCheckUpper
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants) :
    ∀ i : ℕ, i ≤ powerRoundCount →
      data.activeUpperDegSeq i ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  let denom : ℕ → ℕ := fun i =>
    (GapQSBaseline.paperCRSection47PowerBaseForDim
      (data.activeLowerDegSeq i)
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
      (GapQSBaseline.paperCRSection47PowerDigitHeight
        (data.activeLowerDegSeq i)
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1)
  apply GapQSBaseline.nat_sequence_le_initial_of_div_succ
    (upper := data.activeUpperDegSeq) (denom := denom)
  · exact data.activeUpperDegSeq_zero
  · intro i hi
    simpa [denom] using data.activeUpperDegSeq_succ_eq_powerDigit hi

/-- Constant local-syntax growth along the recursive CR prefix.

This is the recursive-datum version of the first paragraph of DFKRS §4.7:
after a constant number of composition rounds, the number of local
conjunctions and the active read support touched by one sampled local reader
remain bounded by constants depending only on the round index and the original
query arity. -/
theorem localSyntaxBounds
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants) :
    ∀ n (hn : n < powerRoundCount + 1),
      (data.rounds ⟨n, hn⟩).localTestCountBound ≤ n + 1 ∧
      (data.rounds ⟨n, hn⟩).localReadSupportBound ≤ 2 := by
  intro n
  induction n with
  | zero =>
      intro hn
      have hzeroIdx :
          (⟨0, hn⟩ : Fin (powerRoundCount + 1)) =
            ⟨0, Nat.succ_pos powerRoundCount⟩ := by
        ext
        rfl
      rw [hzeroIdx, data.roundZero_eq]
      constructor
      · rw [paperClaim34CRRound_zero_cast_localTestCountBound]
      · rw [paperClaim34CRRound_zero_cast_localReadSupportBound]
  | succ n ih =>
      intro hn
      have hnPower : n < powerRoundCount := by
        omega
      have hnPrev : n < powerRoundCount + 1 := by
        omega
      let j : Fin powerRoundCount := ⟨n, hnPower⟩
      have hsuccIdx :
          (⟨n + 1, hn⟩ : Fin (powerRoundCount + 1)) =
            paperClaim34CRPowerRoundSuccIndex powerRoundCount j := by
        ext
        rfl
      have hprevIdx :
          (⟨n, hnPrev⟩ : Fin (powerRoundCount + 1)) =
            paperClaim34CRPowerRoundIndex powerRoundCount j := by
        ext
        rfl
      have hprev := ih hnPrev
      rw [hsuccIdx, data.roundSucc_eq j]
      constructor
      · rw [paperClaim34CRRound_succ_localTestCountBound]
        have hprevTest :
            (data.rounds
              (paperClaim34CRPowerRoundIndex powerRoundCount j)).localTestCountBound ≤
              n + 1 := by
          rw [← hprevIdx]
          exact hprev.1
        omega
      · rw [paperClaim34CRRound_succ_localReadSupportBound]
        have hprevSupport :
            (data.rounds
              (paperClaim34CRPowerRoundIndex powerRoundCount j)).localReadSupportBound ≤
              2 := by
          rw [← hprevIdx]
          exact hprev.2
        exact Nat.max_le.mpr ⟨le_rfl, hprevSupport⟩

/-- Exact local-syntax recurrence along the recursive CR prefix.

The paper only needs the constant bound, but the recursive constructor can use
the stronger deterministic form: `R₀` has one local equation and read support
two; each §4.6 composition adds exactly one local equation and keeps support
two. -/
theorem localSyntaxBounds_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants) :
    ∀ n (hn : n < powerRoundCount + 1),
      (data.rounds ⟨n, hn⟩).localTestCountBound = n + 1 ∧
      (data.rounds ⟨n, hn⟩).localReadSupportBound = 2 := by
  intro n
  induction n with
  | zero =>
      intro hn
      have hzeroIdx :
          (⟨0, hn⟩ : Fin (powerRoundCount + 1)) =
            ⟨0, Nat.succ_pos powerRoundCount⟩ := by
        ext
        rfl
      rw [hzeroIdx, data.roundZero_eq]
      constructor
      · rw [paperClaim34CRRound_zero_cast_localTestCountBound]
      · rw [paperClaim34CRRound_zero_cast_localReadSupportBound]
  | succ n ih =>
      intro hn
      have hnPower : n < powerRoundCount := by
        omega
      have hnPrev : n < powerRoundCount + 1 := by
        omega
      let j : Fin powerRoundCount := ⟨n, hnPower⟩
      have hsuccIdx :
          (⟨n + 1, hn⟩ : Fin (powerRoundCount + 1)) =
            paperClaim34CRPowerRoundSuccIndex powerRoundCount j := by
        ext
        rfl
      have hprevIdx :
          (⟨n, hnPrev⟩ : Fin (powerRoundCount + 1)) =
            paperClaim34CRPowerRoundIndex powerRoundCount j := by
        ext
        rfl
      have hprev := ih hnPrev
      rw [hsuccIdx, data.roundSucc_eq j]
      constructor
      · rw [paperClaim34CRRound_succ_localTestCountBound]
        have hprevTest :
            (data.rounds
              (paperClaim34CRPowerRoundIndex powerRoundCount j)).localTestCountBound =
              n + 1 := by
          rw [← hprevIdx]
          exact hprev.1
        rw [hprevTest]
        omega
      · rw [paperClaim34CRRound_succ_localReadSupportBound]
        have hprevSupport :
            (data.rounds
              (paperClaim34CRPowerRoundIndex powerRoundCount j)).localReadSupportBound =
              2 := by
          rw [← hprevIdx]
          exact hprev.2
        rw [hprevSupport]
        rfl

/-- Exact tuple dimension touched by one sampled local reader in round `n`.

This turns the §4.7 constant-local-reader accounting into a closed formula:
after `n` power-composition steps the sampled reader has `n+1` local
equations, read support two, and therefore touches
`2 * (n+1+k)` active read positions, padded by two coordinates for the
positive-arity SubSp composition. -/
theorem roundLocalTupleDimension_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin (powerRoundCount + 1)) :
    (data.rounds i).localTupleDimension =
      ((i.1 + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2 := by
  have hsyntax := data.localSyntaxBounds_eq i.1 i.2
  rw [PaperClaim34CRRound.localTupleDimension_eq_add_two]
  unfold PaperClaim34CRRound.positiveLocalTouchedReadBound
  unfold PaperClaim34CRRound.localTouchedReadBound
  rw [hsyntax.1, hsyntax.2]
  rw [Nat.max_eq_right]
  omega

/-- The base active dimension of the recursive prefix is the SP active
subspace dimension from Lemma 4.2. -/
theorem activeDimSeq_zero_eq_spBaseDim
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants) :
    data.activeDimSeq 0 = (productCheckQueryArity baseline.queryArity - 1) + 3 := by
  unfold activeDimSeq
  rw [dite_eq_left (Nat.succ_pos powerRoundCount), data.roundZero_eq]
  simp

/-- Closed active-dimension recurrence for successor rounds.

Combining the §4.6 composition identity
`d_*(R_{i+1}) = localTupleDimension(R_i)` with the exact local-syntax
recurrence shows that the successor active dimension is a deterministic
function of the round index and the original product-check query arity. -/
theorem activeDimSeq_succ_eq_tupleFormula
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    {i : ℕ} (hi : i < powerRoundCount) :
    data.activeDimSeq (i + 1) =
      ((i + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2 := by
  let idx : Fin powerRoundCount := ⟨i, hi⟩
  have hsuccIdx :
      (⟨i + 1, by omega⟩ : Fin (powerRoundCount + 1)) =
        paperClaim34CRPowerRoundSuccIndex powerRoundCount idx := by
    ext
    rfl
  unfold activeDimSeq
  rw [dite_eq_left (by omega), hsuccIdx, data.powerSucc_ADom_dim_eq idx]
  simpa [paperClaim34CRPowerRoundIndex, idx] using
    data.roundLocalTupleDimension_eq
      (paperClaim34CRPowerRoundIndex powerRoundCount idx)

/-- Fixed tuple-dimension budget for every stored recursive round.

This turns the paper's “for every constant `i`” local-size observation into
the exact finite bound used by the SubSp composition and the §4.7
threshold transfer. -/
theorem roundLocalTupleDimension_le_tupleBudget
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin (powerRoundCount + 1)) :
    (data.rounds i).localTupleDimension ≤
      ((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2 := by
  have hi := data.localSyntaxBounds i.1 i.2
  have htest :
      (data.rounds i).localTestCountBound ≤ powerRoundCount + 1 := by
    have hidx : i.1 + 1 ≤ powerRoundCount + 1 := by
      omega
    exact hi.1.trans hidx
  apply PaperClaim34CRRound.localTupleDimension_le_of_bounds
    (Btests := powerRoundCount + 1) (Bsupport := 2)
    (B := (powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2)
  · omega
  · exact htest
  · exact hi.2
  · rfl

/-- The natural active-dimension sequence is bounded by the fixed tuple
budget throughout the stored recursive prefix. -/
theorem activeDimSeq_le_tupleBudget
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants) :
    ∀ i : ℕ, i ≤ powerRoundCount →
      data.activeDimSeq i ≤
        ((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2 := by
  intro i hi
  cases i with
  | zero =>
      unfold activeDimSeq
      rw [dite_eq_left (Nat.succ_pos powerRoundCount), data.roundZero_eq]
      rw [paperClaim34CRRound_zero_cast_ADom_dim]
      omega
  | succ j =>
      have hjPower : j < powerRoundCount := by
        omega
      let idx : Fin powerRoundCount := ⟨j, hjPower⟩
      have hround : j + 1 < powerRoundCount + 1 := by
        omega
      have hsuccIdx :
          (⟨j + 1, hround⟩ : Fin (powerRoundCount + 1)) =
            paperClaim34CRPowerRoundSuccIndex powerRoundCount idx := by
        ext
        rfl
      unfold activeDimSeq
      rw [dite_eq_left hround, hsuccIdx, data.powerSucc_ADom_dim_eq idx]
      exact
        data.roundLocalTupleDimension_le_tupleBudget
          (paperClaim34CRPowerRoundIndex powerRoundCount idx)

/-- Fin-indexed active-dimension bound for every stored recursive round. -/
theorem roundADom_dim_le_tupleBudget
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin (powerRoundCount + 1)) :
    (data.rounds i).ADom.dim ≤
      ((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2 := by
  have h :=
    data.activeDimSeq_le_tupleBudget i.1 (by omega)
  unfold activeDimSeq at h
  rw [dite_eq_left i.2] at h
  exact h

/-- Fin-indexed upper-degree bound for every stored recursive round. -/
theorem roundADom_upperDeg_le_prodCheckUpper
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin (powerRoundCount + 1)) :
    (data.rounds i).ADom.upperDeg ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  have h :=
    data.activeUpperDegSeq_le_prodCheckUpper i.1 (by omega)
  unfold activeUpperDegSeq at h
  rw [dite_eq_left i.2] at h
  exact h

/-- The inner SubSp dimension of every power-composition round is bounded by
the fixed local tuple budget times the product-check dimension. This is the
formal constant-factor version of the §4.7 observation that every intermediate
composition still has `O(log^{1-β} n)` variables. -/
theorem powerInnerDim_le_tupleBudget_mul_prodCheckDim
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin powerRoundCount) :
    (data.rounds
        (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        data.powerHeight i ≤
      (((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2) *
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  exact Nat.mul_le_mul
    (data.roundADom_dim_le_tupleBudget
      (paperClaim34CRPowerRoundIndex powerRoundCount i))
    (data.powerHeight_le_dim i)

/-- The active upper degree passed to each inner SubSp composition is still
bounded by the original product-check upper-degree window. -/
theorem powerOutputUpperDeg_le_prodCheckUpper
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    {powerRoundCount : ℕ} {A₀ Cp C c : ℝ}
    {hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c}
    (data :
      PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
        powerRoundCount A₀ Cp C c hconstants)
    (i : Fin powerRoundCount) :
    (data.rounds
        (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        data.powerBase i ^ (data.powerHeight i - 1) ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  exact
    (Nat.div_le_self
      (data.rounds
        (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg
      (data.powerBase i ^ (data.powerHeight i - 1))).trans
      (data.roundADom_upperDeg_le_prodCheckUpper
        (paperClaim34CRPowerRoundIndex powerRoundCount i))

/-- Large-field threshold transfer for every power-composition round of a
recursive prefix.

This is the Lemma 4.2 applicability check of DFKRS §4.7, in the form used by the
constructor: after the prefix has the paper's constant-size local readers and
monotone upper-degree recurrence, the base product-check threshold implies
all round thresholds above one finite field-size cutoff. -/
theorem exists_powerThresholds_of_recursivePrefix_bounds
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    {A₀ Cp C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hA₀ : 1 ≤ A₀) (hCp : 0 ≤ Cp)
    (powerRoundCount : ℕ) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ∀ {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
      (data :
        PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
          powerRoundCount A₀ Cp C c hconstants),
      ∀ i : Fin powerRoundCount,
        C * RazSafra.rs97ErrorScalePlus (F := F)
          ((data.rounds
              (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
            data.powerHeight i)
          ((data.rounds
              (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
            data.powerBase i ^ (data.powerHeight i - 1)) c <
        (crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4) := by
  let B : ℕ :=
    ((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2
  have hB : 0 < B := by
    dsimp [B]
    omega
  rcases
      GapQSBaseline.exists_crRoundInnerThreshold_of_spBaseThreshold_nat_mul_upto
        F baseline hregime hconstants hA₀ hCp (B := B) hB powerRoundCount with
    ⟨qThreshold, hqThreshold⟩
  refine ⟨qThreshold, ?_⟩
  intro hlarge hasymp data i
  have hi : i.1 ≤ powerRoundCount := by
    omega
  have hdim :
      (data.rounds
          (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
          data.powerHeight i ≤
        B *
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
    simpa [B] using data.powerInnerDim_le_tupleBudget_mul_prodCheckDim i
  have hupper :
      (data.rounds
          (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
          data.powerBase i ^ (data.powerHeight i - 1) ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg :=
    data.powerOutputUpperDeg_le_prodCheckUpper i
  simpa [GapQSBaseline.claim34ReaderRho] using
    hqThreshold hlarge i.1 hi hdim hupper

end PaperCRSection47RecursiveScheduleData

/-- **DFKRS §4.7 recursive schedule theorem.**

This is the asymptotic arithmetic theorem of Lemma 3.3: above a
finite field-size threshold, the rounded CR recurrence of §4.7 produces the
recursive reader schedule with its rounded bases, heights, per-round
degree-gap checks, and Lemma 4.2 numeric inputs. The final stopping binomial is
proved from these recurrences by
`exists_uniform_finalStoppingBinomial_threshold_of_powerDigitSequences` in the
schedule-numerics constructor below, so it is not a field of
this recursive datum. -/
theorem exists_paperCRSection47RecursiveScheduleData_of_lemma33AsymptoticRegime
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard)
    {A₀ Cp C c : ℝ}
    (hconstants :
      SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
        F C c)
    (hA₀_eq : A₀ = C + 7) (hCp_eq : Cp = C + 7)
    (hA₀ : 0 < A₀) (hCp : 0 ≤ Cp)
    (powerRoundCount : ℕ)
    (hpowerRoundCount_eq :
      powerRoundCount = GapQSBaseline.paperCRSection47PowerRoundCount hasymp.beta) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      Nonempty
        (PaperCRSection47RecursiveScheduleData F hcard baseline hregime hasymp
          powerRoundCount A₀ Cp C c hconstants) := by
  classical
  let D :=
    prodCheckDomain F baseline.Ψ.d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  let tupleBudgetConst : ℕ :=
    ((powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2) + 2
  have hA₀_one : 1 ≤ A₀ := by
    rw [hA₀_eq]
    linarith [hconstants.1]
  have htupleBudget_pos : 0 < tupleBudgetConst := by
    dsimp [tupleBudgetConst]
    omega
  rcases
      GapQSBaseline.exists_crRoundLemma42Inputs_of_bounds_upto
        F baseline hregime hconstants hA₀_one hCp hCp_eq
        (B := tupleBudgetConst) htupleBudget_pos powerRoundCount with
    ⟨qInputs, hqInputs⟩
  rcases hasymp.exists_prodCheckDim_ge_const_threshold tupleBudgetConst with
    ⟨qTupleBudget, hqTupleBudget⟩
  rcases
      exists_paperCRSection47RecursiveRoundSkeleton_of_lemma33AsymptoticRegime
        F hcard baseline hregime hasymp hconstants hA₀_eq hCp_eq hA₀ hCp
        powerRoundCount hpowerRoundCount_eq with
    ⟨qSkeleton, hqSkeleton⟩
  refine
    ⟨max qSkeleton (max qInputs qTupleBudget), ?_⟩
  intro hlarge
  have hlargeSkeleton : qSkeleton ≤ (Fintype.card F : ℝ) :=
    (le_max_left qSkeleton (max qInputs qTupleBudget)).trans hlarge
  have hlargeTail : max qInputs qTupleBudget ≤ (Fintype.card F : ℝ) :=
    (le_max_right qSkeleton (max qInputs qTupleBudget)).trans hlarge
  have hlargeInputs : qInputs ≤ (Fintype.card F : ℝ) :=
    (le_max_left qInputs qTupleBudget).trans hlargeTail
  have hlargeTupleBudget : qTupleBudget ≤ (Fintype.card F : ℝ) :=
    (le_max_right qInputs qTupleBudget).trans hlargeTail
  have htupleBudget :
      tupleBudgetConst ≤ D.dim := by
    simpa [D, tupleBudgetConst] using hqTupleBudget hlargeTupleBudget
  have hlemma42Inputs :
      ∀ K : ℕ, K ≤ powerRoundCount →
      ∀ {dInner rInner : ℕ},
        dInner ≤ tupleBudgetConst * D.dim →
        rInner ≤ D.upperDeg →
        let inner :=
          (crErrorConst A₀ Cp K *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent K) ^
            ((3 : ℝ) / 4)
        inner ≤ 1 ∧
          C * RazSafra.rs97ErrorScalePlus (F := F) dInner rInner c < inner ∧
          1 / (Fintype.card F : ℝ) ≤ inner ^ ((1 : ℝ) / 3) ∧
          ((rInner : ℝ) / (Fintype.card F : ℝ)) ≤
            inner ^ (2 : ℕ) / 4 ∧
          C * inner ^ ((1 : ℝ) / 3) +
              SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
            Cp * inner ^ ((1 : ℝ) / 3) := by
    intro K hK dInner rInner hdim hr
    simpa [D, GapQSBaseline.claim34ReaderRho] using
      hqInputs hlargeInputs K hK hdim hr
  rcases hqSkeleton hlargeSkeleton with ⟨skel⟩
  let rounds := skel.rounds
  let powerBase := skel.powerBase
  let powerHeight := skel.powerHeight
  have hinputs : ∀ i : Fin powerRoundCount,
      let inner :=
        (crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)
      inner ≤ 1 ∧
        C * RazSafra.rs97ErrorScalePlus (F := F)
          ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
            powerHeight i)
          ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
            powerBase i ^ (powerHeight i - 1)) c < inner ∧
        1 / (Fintype.card F : ℝ) ≤ inner ^ ((1 : ℝ) / 3) ∧
        ((((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
                powerBase i ^ (powerHeight i - 1) : ℕ) : ℝ) /
            (Fintype.card F : ℝ)) ≤
          inner ^ (2 : ℕ) / 4 ∧
        C * inner ^ ((1 : ℝ) / 3) +
            SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
          Cp * inner ^ ((1 : ℝ) / 3) := by
    intro i
    have hi : i.1 ≤ powerRoundCount := by omega
    exact
      hlemma42Inputs i.1 hi
        (by
          simpa [D, tupleBudgetConst, rounds, powerHeight] using
            skel.powerInnerDim_le_tupleBudget_mul_prodCheckDim i)
        (by
          simpa [D, rounds, powerBase, powerHeight] using
            skel.powerOutputUpperDeg_le_prodCheckUpper i)
  have hpowerInnerRho_le_one : ∀ i : Fin powerRoundCount,
      (crErrorConst A₀ Cp i.1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
        ((3 : ℝ) / 4) ≤ 1 := by
    intro i
    exact (hinputs i).1
  have hpowerThreshold : ∀ i : Fin powerRoundCount,
      C * RazSafra.rs97ErrorScalePlus (F := F)
        ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
          powerHeight i)
        ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
          powerBase i ^ (powerHeight i - 1)) c <
      (crErrorConst A₀ Cp i.1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
        ((3 : ℝ) / 4) := by
    intro i
    exact (hinputs i).2.1
  have hpowerRawLoss : ∀ i : Fin powerRoundCount,
      1 / (Fintype.card F : ℝ) ≤
        ((crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) := by
    intro i
    exact (hinputs i).2.2.1
  have hpowerField : ∀ i : Fin powerRoundCount,
      ((((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
              powerBase i ^ (powerHeight i - 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤
        ((crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4 := by
    intro i
    exact (hinputs i).2.2.2.1
  have hpowerBudget : ∀ i : Fin powerRoundCount,
      C *
          ((crErrorConst A₀ Cp i.1 *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
          SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
        Cp *
          ((crErrorConst A₀ Cp i.1 *
              (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
            ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) := by
    intro i
    exact (hinputs i).2.2.2.2
  exact ⟨
    { powerRoundCount_eq := skel.powerRoundCount_eq
      A₀_eq := hA₀_eq
      Cp_eq := hCp_eq
      A₀_pos := hA₀
      Cp_nonneg := hCp
      rounds := rounds
      roundZero_eq := by
        simpa [rounds] using skel.roundZero_eq
      powerBase := powerBase
      powerHeight := powerHeight
      powerHeight_le_dim := by
        intro i
        simpa [powerHeight] using skel.powerHeight_le_dim i
      powerHeight_eq := by
        intro i
        simpa [D, rounds, powerHeight] using skel.powerHeight_eq i
      powerBase_eq := by
        intro i
        simpa [D, rounds, powerBase] using skel.powerBase_eq i
      powerBase_ge_two := by
        intro i
        simpa [powerBase] using skel.powerBase_ge_two i
      powerHeight_pos := by
        intro i
        simpa [powerHeight] using skel.powerHeight_pos i
      powerDigits := by
        intro i
        simpa [rounds, powerBase, powerHeight] using skel.powerDigits i
      powerGap := by
        intro i
        simpa [rounds, powerBase, powerHeight] using skel.powerGap i
      powerInnerDim := by
        intro i
        simpa [rounds, powerHeight] using skel.powerInnerDim i
      powerInnerRho_le_one := hpowerInnerRho_le_one
      powerThreshold := hpowerThreshold
      powerRawLoss := hpowerRawLoss
      powerField := hpowerField
      powerBudget := hpowerBudget
      roundSucc_eq := by
        intro i
        exact
          skel.roundSucc_eq_of i
            (hpowerInnerRho_le_one i) (hpowerThreshold i)
            (hpowerRawLoss i) (hpowerField i) (hpowerBudget i) }⟩

/-- The finite §4.7 numerical and reader-schedule witness extracted from the
paper's asymptotic Lemma 3.3 regime.

This is an output of the recurrence theorem, not a hypothesis.
It records the paper's finite conditions after choosing the rounded
constant number of CR rounds:

* the Lemma 4.2 constants used throughout the constructor;
* the typed restricted-reader prefix `R₀, ..., R_{K-1}`;
* the rounded power-substitution bases and heights;
* the Proposition 4.19 digit and degree-gap checks for every power round;
* the Lemma 4.2 / Lemma 4.21 threshold, raw-loss, square-gap, and budget checks
  for every composition step;
* the Proposition 4.20 stopping binomial and final linearization checks.

The witness is constructed from `PaperCRLemma33AsymptoticRegime`; from it, the
reader constructors below assemble the Lemma 3.3 output without any additional
mathematical assumption. -/
structure PaperCRSection47ScheduleNumerics
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hregime : baseline.paperCRThresholdRegime hcard)
    (hasymp : baseline.paperCRLemma33AsymptoticRegime hcard) where
  powerRoundCount : ℕ
  /-- The paper's rounded choice `K = i₀ + 2`, with the formal prefix length
  `powerRoundCount = K - 1 = i₀ + 1`. -/
  powerRoundCount_eq :
    powerRoundCount = GapQSBaseline.paperCRSection47PowerRoundCount hasymp.beta
  /-- The rounded count is still `O(1/(1-β))`; this is the explicit finite
  constant-round estimate used for later local-syntax accounting. -/
  restrictedRoundCount_bound :
    ((powerRoundCount + 1 : ℕ) : ℝ) < 3 / (1 - hasymp.beta)
  A₀ : ℝ
  Cp : ℝ
  C : ℝ
  c : ℝ
  A₀_eq : A₀ = C + 7
  Cp_eq : Cp = C + 7
  hconstants :
    SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
      F C c
  A₀_pos : 0 < A₀
  Cp_nonneg : 0 ≤ Cp
  rounds : (i : Fin (powerRoundCount + 1)) →
    PaperClaim34CRRound F hcard baseline A₀ Cp i.1
  /-- The schedule starts from the concrete SP-base restricted reader `R₀`. -/
  roundZero_eq :
    rounds ⟨0, Nat.succ_pos powerRoundCount⟩ =
      paperClaim34CRRound_zero_cast_of_spBase
        F hcard baseline (hregime.toSPThresholds hconstants) A₀_eq Cp_eq hconstants
  powerBase : Fin powerRoundCount → ℕ
  powerHeight : Fin powerRoundCount → ℕ
  /-- The formal rounded version of Proposition 4.19's
  `t_i = log^{b_i}(s_*(R_i)+1)`, bounded by the product-check dimension budget
  used in §4.6 to choose `b_i`. -/
  powerHeight_le_dim : ∀ i : Fin powerRoundCount,
    powerHeight i ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  /-- The exact finite digit height for the §4.6 power-substitution base. -/
  powerHeight_eq : ∀ i : Fin powerRoundCount,
    powerHeight i =
      GapQSBaseline.paperCRSection47PowerDigitHeight
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  /-- The formal rounded version of the paper's
  `b_i = max{(s_*(R_i)+1)^{1/t_i}, 2}`. -/
  powerBase_eq : ∀ i : Fin powerRoundCount,
    powerBase i =
      GapQSBaseline.paperCRSection47PowerBaseForDim
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  powerBase_ge_two : ∀ i : Fin powerRoundCount, 2 ≤ powerBase i
  powerHeight_pos : ∀ i : Fin powerRoundCount, 0 < powerHeight i
  /-- Proposition 4.19 digit-expansion check:
  `s_*(R_i)+1 ≤ b_i^{t_i}`. -/
  powerDigits : ∀ i : Fin powerRoundCount,
    ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg + 1) ≤
      powerBase i ^ powerHeight i
  /-- Proposition 4.19 degree-gap check:
  `d_i t_i (b_i-1) ≤ r_i / b_i^{t_i-1}`. -/
  powerGap : ∀ i : Fin powerRoundCount,
    (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        powerHeight i * (powerBase i - 1) ≤
      (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        powerBase i ^ (powerHeight i - 1)
  /-- Lemma 4.2 dimension side condition for every intermediate composition. -/
  powerInnerDim : ∀ i : Fin powerRoundCount,
    3 ≤ (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
      powerHeight i
  /-- The inner threshold `ε_i^{3/4}` is at most one in every intermediate
  composition round. -/
  powerInnerRho_le_one : ∀ i : Fin powerRoundCount,
    (crErrorConst A₀ Cp i.1 *
        (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
      ((3 : ℝ) / 4) ≤ 1
  /-- Raz--Safra/MR threshold input for every intermediate SubSp composition. -/
  powerThreshold : ∀ i : Fin powerRoundCount,
    C * RazSafra.rs97ErrorScalePlus (F := F)
      ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        powerHeight i)
      ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        powerBase i ^ (powerHeight i - 1)) c <
    (crErrorConst A₀ Cp i.1 *
        (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
      ((3 : ℝ) / 4)
  /-- Raw chart-loss input for every intermediate SubSp composition. -/
  powerRawLoss : ∀ i : Fin powerRoundCount,
    1 / (Fintype.card F : ℝ) ≤
      ((crErrorConst A₀ Cp i.1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
        ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)
  /-- Square field-gap input for every intermediate SubSp composition. -/
  powerField : ∀ i : Fin powerRoundCount,
    ((((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
            powerBase i ^ (powerHeight i - 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) ≤
      ((crErrorConst A₀ Cp i.1 *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
        ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4
  /-- Claim 4.13 slack budget for every intermediate SubSp composition. -/
  powerBudget : ∀ i : Fin powerRoundCount,
    C *
        ((crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
        SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
      Cp *
        ((crErrorConst A₀ Cp i.1 *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent i.1) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)
  /-- Every restricted-reader transition before the final stopping round is
  exactly the paper's Proposition 4.19 power-substitution extension followed by
  the Lemma 4.21/§4.5 composition step. -/
  roundSucc_eq : ∀ i : Fin powerRoundCount,
    rounds (paperClaim34CRPowerRoundSuccIndex powerRoundCount i) =
      paperClaim34CRRound_succ_of_powerSubstitutionComposition
        F hcard baseline
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i))
        A₀_pos Cp_nonneg (powerBase_ge_two i) (powerHeight_pos i)
        (powerDigits i) (powerGap i) hconstants (powerInnerDim i)
        (by simpa using powerInnerRho_le_one i)
        (by simpa using powerThreshold i)
        (by simpa using powerRawLoss i)
        (by simpa using powerField i)
        (by simpa using powerBudget i)
  /-- Proposition 4.20 plus the §4.7 stopping inequality:
  `binom(s_*(R_{K-1})+d_*(R_{K-1}),d_*(R_{K-1})) ≤ log^{1-β} n`, expressed in
  the concrete product-check dimension budget. -/
  finalStoppingBinomial :
    Extensions.linDim
        (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.lowerDeg
        (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.dim ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  /-- The final inner threshold is at most one. -/
  finalInnerRho_le_one :
    (crErrorConst A₀ Cp powerRoundCount *
        (GapQSBaseline.claim34ReaderRho F) ^ crExponent powerRoundCount) ^
      ((3 : ℝ) / 4) ≤ 1
  /-- Final-round Raz--Safra/MR threshold after Proposition 4.20
  linearization, stated against the output dimension
  `binom(s_*(R_{K-1})+d_*(R_{K-1}),d_*(R_{K-1}))`. -/
  finalThreshold :
    C * RazSafra.rs97ErrorScalePlus (F := F)
      (Extensions.linDim
        (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.lowerDeg
        (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.dim)
      1 c <
    (crErrorConst A₀ Cp powerRoundCount *
        (GapQSBaseline.claim34ReaderRho F) ^ crExponent powerRoundCount) ^
      ((3 : ℝ) / 4)
  /-- Final-round raw chart-loss input. -/
  finalRawLoss :
    1 / (Fintype.card F : ℝ) ≤
      ((crErrorConst A₀ Cp powerRoundCount *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent powerRoundCount) ^
        ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)
  /-- Final-round square field-gap input for the linearized degree-one active
  domain. -/
  finalField :
    (1 / (Fintype.card F : ℝ)) ≤
      ((crErrorConst A₀ Cp powerRoundCount *
          (GapQSBaseline.claim34ReaderRho F) ^ crExponent powerRoundCount) ^
        ((3 : ℝ) / 4)) ^ (2 : ℕ) / 4
  /-- Final-round Claim 4.13 slack budget. -/
  finalBudget :
    C *
        ((crErrorConst A₀ Cp powerRoundCount *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent powerRoundCount) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3) +
        SubspaceVsPoint.Claims.claim413PlaneSlack F ≤
      Cp *
        ((crErrorConst A₀ Cp powerRoundCount *
            (GapQSBaseline.claim34ReaderRho F) ^ crExponent powerRoundCount) ^
          ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 3)
  /-- Every finite local-reader tuple used by a restricted round fits in the
  product-check dimension budget; this is the finite form of the paper's
  "constant local reader" accounting. -/
  roundLocalTupleDimBound : ∀ i : Fin (powerRoundCount + 1),
    (rounds i).localTupleDimension ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim

namespace PaperCRSection47ScheduleNumerics

/-- The §4.7 schedule always has at least one power-substitution transition:
`powerRoundCount = i₀ + 1`. -/
theorem powerRoundCount_pos
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    0 < num.powerRoundCount := by
  rw [num.powerRoundCount_eq]
  simp [GapQSBaseline.paperCRSection47PowerRoundCount]

/-- The last power-substitution transition before the final linearization
source.  The formal schedule stores `R₀,...,R_N`; this is the index `N-1` of
the transition whose successor is `R_N`. -/
def finalPowerRoundIndex
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    Fin num.powerRoundCount :=
  ⟨num.powerRoundCount - 1,
    Nat.sub_lt num.powerRoundCount_pos (Nat.succ_pos 0)⟩

/-- The last power-substitution transition is exactly the rounded critical
index `i₀ = ceil(β/(1-β))` from §4.7.  Since the stored power transitions are
indexed `0, ..., i₀`, the final pre-linearization source is their successor
`R_{i₀+1}`. -/
theorem finalPowerRoundIndex_val_eq_critical
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    (num.finalPowerRoundIndex : ℕ) =
      GapQSBaseline.paperCRSection47CriticalIndex hasymp.beta := by
  dsimp [finalPowerRoundIndex]
  rw [num.powerRoundCount_eq]
  simp [GapQSBaseline.paperCRSection47PowerRoundCount]

/-- The final linearization source is the successor of the last
power-substitution transition. -/
theorem linearizationSourceIndex_eq_powerRoundSucc_final
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    paperClaim34CRLinearizationSourceIndex num.powerRoundCount =
      paperClaim34CRPowerRoundSuccIndex num.powerRoundCount
        num.finalPowerRoundIndex := by
  ext
  dsimp [paperClaim34CRLinearizationSourceIndex,
    paperClaim34CRPowerRoundSuccIndex, finalPowerRoundIndex]
  have hNpos : 0 < num.powerRoundCount := num.powerRoundCount_pos
  omega

/-- Every stored §4.7 power-substitution height fits inside the product-check
dimension budget.  As in the paper, equality holds during
the large-degree phase, while the final base-`2` phase uses a smaller binary
digit height. -/
theorem powerHeight_le_prodCheckDim
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    (i : Fin num.powerRoundCount) :
    num.powerHeight i ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  exact num.powerHeight_le_dim i

/-- The lower-degree sequence of the finite heterogeneous CR schedule,
viewed as an ordinary natural-indexed sequence for the §4.7 recurrence
lemmas.  Values past the stored finite prefix are irrelevant and set to `0`. -/
def activeLowerDegSeq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    (i : ℕ) : ℕ :=
  if h : i < num.powerRoundCount + 1 then
    (num.rounds ⟨i, h⟩).ADom.lowerDeg
  else
    0

/-- The active-dimension sequence of the finite heterogeneous CR schedule,
viewed as an ordinary natural-indexed sequence for the §4.7 recurrence
lemmas. -/
def activeDimSeq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    (i : ℕ) : ℕ :=
  if h : i < num.powerRoundCount + 1 then
    (num.rounds ⟨i, h⟩).ADom.dim
  else
    0

/-- The schedule lower-degree sequence starts at the product-check lower
degree, because `R₀` is exactly the SP base reader. -/
theorem activeLowerDegSeq_zero
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    num.activeLowerDegSeq 0 =
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg := by
  unfold activeLowerDegSeq
  rw [dite_eq_left (Nat.succ_pos num.powerRoundCount), num.roundZero_eq]
  simp

/-- The natural-indexed lower-degree sequence obeys the exact §4.6
power-substitution recurrence for every stored transition. -/
theorem activeLowerDegSeq_succ_eq_powerDigit
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {i : ℕ} (hi : i < num.powerRoundCount) :
    num.activeLowerDegSeq (i + 1) =
      num.activeDimSeq i *
        GapQSBaseline.paperCRSection47PowerDigitHeight
          (num.activeLowerDegSeq i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
        (GapQSBaseline.paperCRSection47PowerBaseForDim
          (num.activeLowerDegSeq i)
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  let idx : Fin num.powerRoundCount := ⟨i, hi⟩
  have hsuccIdx :
      (⟨i + 1, by omega⟩ : Fin (num.powerRoundCount + 1)) =
        paperClaim34CRPowerRoundSuccIndex num.powerRoundCount idx := by
    ext
    rfl
  have hprevIdx :
      (⟨i, by omega⟩ : Fin (num.powerRoundCount + 1)) =
        paperClaim34CRPowerRoundIndex num.powerRoundCount idx := by
    ext
    rfl
  unfold activeLowerDegSeq activeDimSeq
  rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
  rw [hsuccIdx, hprevIdx]
  rw [num.roundSucc_eq idx]
  simp [num.powerBase_eq idx, num.powerHeight_eq idx, idx]

/-- Schedule-level active-dimension recurrence after one
power-substitution/composition transition.  This is the formal version of the
paper's statement that composition returns to a constant active dimension:
the new active dimension is the finite tuple dimension read by the previous
restricted reader. -/
theorem powerSucc_ADom_dim_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    (i : Fin num.powerRoundCount) :
    (num.rounds
      (paperClaim34CRPowerRoundSuccIndex num.powerRoundCount i)).ADom.dim =
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).localTupleDimension := by
  rw [num.roundSucc_eq i]
  simp

/-- Schedule-level lower-degree recurrence:
`s_*(R_{i+1}) = d_*(R_i) t_i (b_i - 1)`. -/
theorem powerSucc_ADom_lowerDeg_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    (i : Fin num.powerRoundCount) :
    (num.rounds
      (paperClaim34CRPowerRoundSuccIndex num.powerRoundCount i)).ADom.lowerDeg =
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).ADom.dim *
        num.powerHeight i * (num.powerBase i - 1) := by
  rw [num.roundSucc_eq i]
  simp

/-- Schedule-level lower-degree recurrence after substituting the exact §4.6
base and Proposition 4.19 digit height. -/
theorem powerSucc_ADom_lowerDeg_eq_powerDigit
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    (i : Fin num.powerRoundCount) :
    (num.rounds
      (paperClaim34CRPowerRoundSuccIndex num.powerRoundCount i)).ADom.lowerDeg =
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).ADom.dim *
        GapQSBaseline.paperCRSection47PowerDigitHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).ADom.lowerDeg
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
        (GapQSBaseline.paperCRSection47PowerBaseForDim
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).ADom.lowerDeg
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  rw [num.powerSucc_ADom_lowerDeg_eq i, num.powerBase_eq i,
    num.powerHeight_eq i]

/-- Schedule-level upper-degree recurrence:
`r_*(R_{i+1}) = r_*(R_i) / b_i^(t_i-1)`. -/
theorem powerSucc_ADom_upperDeg_eq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    (i : Fin num.powerRoundCount) :
    (num.rounds
      (paperClaim34CRPowerRoundSuccIndex num.powerRoundCount i)).ADom.upperDeg =
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).ADom.upperDeg /
        num.powerBase i ^ (num.powerHeight i - 1) := by
  rw [num.roundSucc_eq i]
  simp

/-- Schedule-level upper-degree recurrence after substituting the exact §4.6
base and Proposition 4.19 digit height. -/
theorem powerSucc_ADom_upperDeg_eq_powerDigit
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    (i : Fin num.powerRoundCount) :
    (num.rounds
      (paperClaim34CRPowerRoundSuccIndex num.powerRoundCount i)).ADom.upperDeg =
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).ADom.upperDeg /
        (GapQSBaseline.paperCRSection47PowerBaseForDim
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).ADom.lowerDeg
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) ^
          (GapQSBaseline.paperCRSection47PowerDigitHeight
            (num.rounds
              (paperClaim34CRPowerRoundIndex num.powerRoundCount i)).ADom.lowerDeg
            (prodCheckDomain F baseline.Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
  rw [num.powerSucc_ADom_upperDeg_eq i, num.powerBase_eq i,
    num.powerHeight_eq i]

/-- The final pre-linearization source dimension is exactly the local tuple
dimension of the last power-substitution predecessor. -/
theorem finalSourceADom_dim_eq_lastLocalTupleDimension
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim =
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).localTupleDimension := by
  rw [num.linearizationSourceIndex_eq_powerRoundSucc_final]
  exact num.powerSucc_ADom_dim_eq num.finalPowerRoundIndex

/-- Bound form of `finalSourceADom_dim_eq_lastLocalTupleDimension`, used by
the finite stopping-binomial estimate. -/
theorem finalSourceADom_dim_le_of_lastLocalTupleDimension_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B : ℕ}
    (hB :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).localTupleDimension ≤ B) :
    (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤ B := by
  rw [num.finalSourceADom_dim_eq_lastLocalTupleDimension]
  exact hB

/-- The final pre-linearization source lower degree is the product-substitution
lower-degree output of the last power round:
`s_*(R_{i₀+1}) = d_*(R_{i₀}) t_{i₀} (b_{i₀}-1)`. -/
theorem finalSourceADom_lowerDeg_eq_lastPowerProduct
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg =
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim *
        num.powerHeight num.finalPowerRoundIndex *
        (num.powerBase num.finalPowerRoundIndex - 1) := by
  rw [num.linearizationSourceIndex_eq_powerRoundSucc_final]
  exact num.powerSucc_ADom_lowerDeg_eq num.finalPowerRoundIndex

/-- Bound form of the final-source lower-degree recurrence.  When the last
predecessor has constant active dimension `≤ B`, the final digit height is
`≤ T`, and the last base has clipped to `2`, the final lower degree is at most
`B*T`. -/
theorem finalSourceADom_lowerDeg_le_of_lastPowerRound_bounds
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B T : ℕ}
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hheight : num.powerHeight num.finalPowerRoundIndex ≤ T)
    (hbase : num.powerBase num.finalPowerRoundIndex = 2) :
    (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg ≤
      B * T := by
  rw [num.finalSourceADom_lowerDeg_eq_lastPowerProduct, hbase]
  simp
  exact Nat.mul_le_mul hprevDim hheight

/-- Final binary-height specialization of
`finalSourceADom_lowerDeg_le_of_lastPowerRound_bounds`. -/
theorem finalSourceADom_lowerDeg_le_of_finalBinaryHeight_bounds
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B T : ℕ}
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hheight_eq :
      num.powerHeight num.finalPowerRoundIndex =
        GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg)
    (hbinaryHeight :
      GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg ≤ T) :
    (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg ≤
      B * T := by
  let last := num.finalPowerRoundIndex
  have hheight : num.powerHeight last ≤ T := by
    simpa [last, hheight_eq] using hbinaryHeight
  have hbase : num.powerBase last = 2 := by
    have hbinary_le_dim :
        GapQSBaseline.paperCRSection47BinaryHeight
            (num.rounds
              (paperClaim34CRPowerRoundIndex num.powerRoundCount last)).ADom.lowerDeg ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
      have hle := num.powerHeight_le_dim last
      simpa [last, hheight_eq] using hle
    rw [num.powerBase_eq last]
    exact
      GapQSBaseline.paperCRSection47PowerBaseForDim_eq_two_of_binaryHeight_le_dim
        (by simpa using hasymp.prodCheckDim_pos)
        hbinary_le_dim
  exact num.finalSourceADom_lowerDeg_le_of_lastPowerRound_bounds
    hprevDim hheight hbase

/-- Variant of the final binary-height bound where the current lower degree is
first compared with an external polylogarithmic envelope `S`.  This is the
formal hook for §4.7's statement that `s_*(R_{i₀})` is already
polylogarithmic before the final base-`2` round. -/
theorem finalSourceADom_lowerDeg_le_of_finalBinaryHeight_mono
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B S : ℕ}
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hheight_eq :
      num.powerHeight num.finalPowerRoundIndex =
        GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg)
    (hlower :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.lowerDeg ≤ S) :
    (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg ≤
      B * GapQSBaseline.paperCRSection47BinaryHeight S := by
  have hbinaryHeight :
      GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg ≤
        GapQSBaseline.paperCRSection47BinaryHeight S :=
    GapQSBaseline.paperCRSection47BinaryHeight_mono hlower
  exact num.finalSourceADom_lowerDeg_le_of_finalBinaryHeight_bounds
    hprevDim hheight_eq hbinaryHeight

/-- The final pre-linearization source has positive lower degree.  This is not
an independent §4.7 assumption: it follows from the last power-substitution
round because `d_i ≥ 3`, `t_i > 0`, and `b_i ≥ 2`. -/
theorem finalSourceADom_lowerDeg_ge_one
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    1 ≤ (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg := by
  have hNpos : 0 < num.powerRoundCount := num.powerRoundCount_pos
  let last : Fin num.powerRoundCount :=
    ⟨num.powerRoundCount - 1, Nat.sub_lt hNpos (Nat.succ_pos 0)⟩
  have hidx :
      paperClaim34CRLinearizationSourceIndex num.powerRoundCount =
        paperClaim34CRPowerRoundSuccIndex num.powerRoundCount last := by
    ext
    dsimp [paperClaim34CRLinearizationSourceIndex,
      paperClaim34CRPowerRoundSuccIndex, last]
    omega
  rw [hidx, num.roundSucc_eq last]
  simp
  have hdim_pos :
      0 <
        (num.rounds
          (paperClaim34CRPowerRoundIndex num.powerRoundCount last)).ADom.dim := by
    have hdim :=
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount last)).ADom_dim_ge_three
    omega
  have hbase_minus_pos : 0 < num.powerBase last - 1 := by
    have hb := num.powerBase_ge_two last
    omega
  exact Nat.succ_le_of_lt
    (Nat.mul_pos (Nat.mul_pos hdim_pos (num.powerHeight_pos last)) hbase_minus_pos)

/-- The final pre-linearization source satisfies the lower/upper degree gap.
This is exactly the last Proposition 4.19 gap check after rewriting the last
successor round, so the final linearization applicability does not need to be
carried as a separate recurrence hypothesis. -/
theorem finalSourceADom_lowerDeg_le_upperDeg
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg ≤
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.upperDeg := by
  have hNpos : 0 < num.powerRoundCount := num.powerRoundCount_pos
  let last : Fin num.powerRoundCount :=
    ⟨num.powerRoundCount - 1, Nat.sub_lt hNpos (Nat.succ_pos 0)⟩
  have hidx :
      paperClaim34CRLinearizationSourceIndex num.powerRoundCount =
        paperClaim34CRPowerRoundSuccIndex num.powerRoundCount last := by
    ext
    dsimp [paperClaim34CRLinearizationSourceIndex,
      paperClaim34CRPowerRoundSuccIndex, last]
    omega
  rw [hidx, num.roundSucc_eq last]
  simp
  exact num.powerGap last

/-- Finite stopping-binomial reduction for the final base-`2` §4.7 round.

If the last predecessor has constant active dimension `≤ B`, the last
base-`2` digit height is `≤ T`, the final source still has active dimension
`≤ B`, and the resulting polynomial envelope `(B*T+B)^d` fits inside the
product-check dimension budget, then Proposition 4.20's exact binomial
dimension fits in that budget.  This is the formal finite core of the paper's
"polylog-log lower degree plus constant active dimension" stopping argument. -/
theorem finalStoppingBinomial_of_lastPowerRound_bounds
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B T : ℕ}
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hheight : num.powerHeight num.finalPowerRoundIndex ≤ T)
    (hbase : num.powerBase num.finalPowerRoundIndex = 2)
    (hfinalDim :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤ B)
    (hpow :
      (B * T + B) ^
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) :
    Extensions.linDim
        (num.rounds
          (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg
        (num.rounds
          (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let last := num.finalPowerRoundIndex
  have hidx := num.linearizationSourceIndex_eq_powerRoundSucc_final
  have hfinalLower_le :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg ≤
        B * T := by
    have hprevDimLast :
        (num.rounds
          (paperClaim34CRPowerRoundIndex num.powerRoundCount last)).ADom.dim ≤ B := by
      simpa [last] using hprevDim
    have hheightLast : num.powerHeight last ≤ T := by
      simpa [last] using hheight
    have hbaseLast : num.powerBase last = 2 := by
      simpa [last] using hbase
    rw [hidx, num.powerSucc_ADom_lowerDeg_eq last]
    rw [hbaseLast]
    simp
    exact Nat.mul_le_mul hprevDimLast hheightLast
  have hadd :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg +
        (num.rounds
          (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        B * T + B := by
    exact Nat.add_le_add hfinalLower_le hfinalDim
  exact (Extensions.linDim_le_pow_of_add_le hadd).trans hpow

/-- Large-field version of the finite stopping-binomial reducer.

For fixed constants `B,T`, the Lemma 3.3 asymptotic regime eventually makes
the product-check dimension dominate the polynomial envelope
`(B*T+B)^B`.  Hence the final stopping binomial follows from the same concrete
last-round bounds as `finalStoppingBinomial_of_lastPowerRound_bounds`, without
an extra natural power inequality as hypothesis. -/
theorem exists_finalStoppingBinomial_threshold_of_lastPowerRound_bounds
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B T : ℕ} (hB : 1 ≤ B)
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hheight : num.powerHeight num.finalPowerRoundIndex ≤ T)
    (hbase : num.powerBase num.finalPowerRoundIndex = 2)
    (hfinalDim :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      Extensions.linDim
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  rcases hasymp.exists_prodCheckDim_ge_const_threshold ((B * T + B) ^ B) with
    ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  intro hlarge
  have hconst :
      (B * T + B) ^ B ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim :=
    hq₀ hlarge
  have hbase_ge_one : 1 ≤ B * T + B := by
    omega
  have hpow :
      (B * T + B) ^
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
    exact (pow_le_pow_right' hbase_ge_one hfinalDim).trans hconst
  exact num.finalStoppingBinomial_of_lastPowerRound_bounds
    hprevDim hheight hbase hfinalDim hpow

/-- Large-field stopping theorem for the paper's final binary-height choice.

The late §4.7 round chooses the digit height to be the binary height of the
current lower degree.  The rounded base is then forced to be `2`, so the
previous large-field stopping theorem applies after only bounding that binary
height by a fixed `T`. -/
theorem exists_finalStoppingBinomial_threshold_of_finalBinaryHeight_bounds
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B T : ℕ} (hB : 1 ≤ B)
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hheight_eq :
      num.powerHeight num.finalPowerRoundIndex =
        GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg)
    (hbinaryHeight :
      GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg ≤ T)
    (hfinalDim :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      Extensions.linDim
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let last := num.finalPowerRoundIndex
  have hheight : num.powerHeight last ≤ T := by
    simpa [last, hheight_eq] using hbinaryHeight
  have hbase : num.powerBase last = 2 := by
    have hbinary_le_dim :
        GapQSBaseline.paperCRSection47BinaryHeight
            (num.rounds
              (paperClaim34CRPowerRoundIndex num.powerRoundCount last)).ADom.lowerDeg ≤
          (prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
      have hle := num.powerHeight_le_dim last
      simpa [last, hheight_eq] using hle
    rw [num.powerBase_eq last]
    exact
      GapQSBaseline.paperCRSection47PowerBaseForDim_eq_two_of_binaryHeight_le_dim
        (by simpa using hasymp.prodCheckDim_pos)
        hbinary_le_dim
  exact num.exists_finalStoppingBinomial_threshold_of_lastPowerRound_bounds
    hB hprevDim hheight hbase hfinalDim

/-- Exact final stopping-binomial reducer from a polylogarithmic envelope for
the last pre-binary lower degree.

This is the finite form of the final paragraph of §4.7's stopping argument:
once `s_*(R_{i₀}) ≤ S`, the last base-`2` round gives
`s_*(R_{i₀+1}) ≤ B * binaryHeight(S)`.  If the corresponding fixed-dimension
polynomial envelope fits inside the product-check dimension budget, the
linearization binomial fits as well. -/
theorem finalStoppingBinomial_of_finalBinaryHeight_envelope
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B S : ℕ}
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hheight_eq :
      num.powerHeight num.finalPowerRoundIndex =
        GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg)
    (hlower :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.lowerDeg ≤ S)
    (hfinalDim :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤ B)
    (hpow :
      (B * GapQSBaseline.paperCRSection47BinaryHeight S + B) ^
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim) :
    Extensions.linDim
        (num.rounds
          (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg
        (num.rounds
          (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  have hfinalLower :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg ≤
        B * GapQSBaseline.paperCRSection47BinaryHeight S :=
    num.finalSourceADom_lowerDeg_le_of_finalBinaryHeight_mono
      hprevDim hheight_eq hlower
  have hadd :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg +
        (num.rounds
          (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        B * GapQSBaseline.paperCRSection47BinaryHeight S + B := by
    exact Nat.add_le_add hfinalLower hfinalDim
  exact (Extensions.linDim_le_pow_of_add_le hadd).trans hpow

/-- Large-field final stopping theorem from the paper's late polylogarithmic
lower-degree envelope.

This packages the last two analytic moves of §4.7:
* a polylogarithmic bound on the lower degree of the last predecessor round
  gives a poly-log-log bound on the binary height used in the final
  base-`2` power-substitution round;
* the product-check dimension `Θ(log^{1-β} n)` eventually dominates the
  resulting fixed-dimensional affine poly-log-log power. -/
theorem exists_finalStoppingBinomial_threshold_of_finalPowerRound_polylog_bound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B : ℕ} (hB : 1 ≤ B)
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hheight_eq :
      num.powerHeight num.finalPowerRoundIndex =
        GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg)
    (hfinalDim :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤ B)
    {A p : ℝ} (hA : 0 < A) (hp : 0 ≤ p) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      ((((num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.lowerDeg + 1 : ℕ) : ℝ)) ≤
        A * (Real.log (baseline.inputSize : ℝ)) ^ p →
      Extensions.linDim
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let x : ℝ := Real.log (baseline.inputSize : ℝ)
  let heightCoeff : ℝ := p / Real.log 2
  let heightConst : ℝ := 1 + |Real.logb 2 A|
  let stopCoeff : ℝ := (B : ℝ) * heightCoeff
  let stopConst : ℝ := (B : ℝ) * heightConst + (B : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hheightCoeff_nonneg : 0 ≤ heightCoeff := by
    dsimp [heightCoeff]
    exact div_nonneg hp hlog2_pos.le
  have hheightConst_nonneg : 0 ≤ heightConst := by
    dsimp [heightConst]
    positivity
  have hstopCoeff_nonneg : 0 ≤ stopCoeff := by
    dsimp [stopCoeff]
    positivity
  have hstopConst_nonneg : 0 ≤ stopConst := by
    dsimp [stopConst]
    positivity
  rcases hasymp.exists_affine_logLogInput_rpow_pow_le_prodCheckDim_threshold
      stopCoeff stopConst 1 B hstopCoeff_nonneg hstopConst_nonneg
      (by norm_num : (0 : ℝ) ≤ 1) with
    ⟨qStop, hqStop⟩
  let qHeight : ℝ :=
    Real.exp (hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta)
  let q₀ : ℝ := max qStop qHeight
  refine ⟨q₀, ?_⟩
  intro hlarge hlowerPoly
  have hqHeight_pos : 0 < qHeight := by
    dsimp [qHeight]
    positivity
  have hlog_large :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        Real.log (Fintype.card F : ℝ) := by
    have hlog :=
      Real.log_le_log hqHeight_pos ((le_max_right qStop qHeight).trans hlarge)
    simpa [qHeight] using hlog
  have hfield :
      hasymp.fieldLogUpperConst * (Real.exp 1) ^ hasymp.beta ≤
        hasymp.fieldLogUpperConst * x ^ hasymp.beta := by
    exact hlog_large.trans (by simpa [x] using hasymp.fieldLog_upper)
  have hexp_pow_le_xpow :
      (Real.exp 1) ^ hasymp.beta ≤ x ^ hasymp.beta := by
    nlinarith [hfield, hasymp.fieldLogUpperConst_pos]
  have hx_ge_exp : Real.exp 1 ≤ x := by
    exact
      (Real.rpow_le_rpow_iff (by positivity : 0 ≤ Real.exp 1)
        hasymp.log_inputSize_pos.le hasymp.beta_pos).mp hexp_pow_le_xpow
  have hx_ge_one : 1 ≤ x := by
    have hexp_one : (1 : ℝ) ≤ Real.exp 1 := by
      exact
        (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1)).mp
          (by norm_num)
    exact hexp_one.trans hx_ge_exp
  have hheightReal :
      ((GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg : ℕ) : ℝ) ≤
        heightCoeff * Real.log x + heightConst := by
    simpa [x, heightCoeff, heightConst] using
      GapQSBaseline.paperCRSection47BinaryHeight_cast_le_affine_log_of_rpow_bound
        (s :=
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg)
        (A := A) (p := p) (x := x) hA hx_ge_one hlowerPoly
  have hdimReal :
      (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst) ^ B ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) :=
    hqStop ((le_max_left qStop qHeight).trans hlarge)
  let H : ℕ :=
    GapQSBaseline.paperCRSection47BinaryHeight
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.lowerDeg
  have hbaseReal :
      (((B * H + B : ℕ) : ℝ)) ≤
        stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst := by
    have hmul :
        ((B : ℝ) * (H : ℝ)) ≤
          (B : ℝ) * (heightCoeff * Real.log x + heightConst) := by
      exact mul_le_mul_of_nonneg_left (by simpa [H] using hheightReal)
        (by positivity)
    calc
      (((B * H + B : ℕ) : ℝ)) = (B : ℝ) * (H : ℝ) + (B : ℝ) := by
        norm_num [Nat.cast_add, Nat.cast_mul]
      _ ≤ (B : ℝ) * (heightCoeff * Real.log x + heightConst) + (B : ℝ) := by
        exact add_le_add hmul le_rfl
      _ = stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst := by
        simp [x, stopCoeff, stopConst, heightCoeff, heightConst, mul_add]
        ring
  have hnatBase_ge_one : (1 : ℝ) ≤ (((B * H + B : ℕ) : ℝ)) := by
    have hnat : 1 ≤ B * H + B := by
      omega
    exact_mod_cast hnat
  have hstopBase_ge_one :
      (1 : ℝ) ≤
        stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
          stopConst :=
    hnatBase_ge_one.trans hbaseReal
  have hpowReal :
      (((B * H + B) ^
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim : ℕ) : ℝ) ≤
        ((prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) := by
    have hpow_base :
        (((B * H + B : ℕ) : ℝ)) ^
            (num.rounds
              (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
          (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^
            (num.rounds
              (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim :=
      pow_le_pow_left₀ (zero_le_one.trans hnatBase_ge_one) hbaseReal _
    have hpow_exp :
        (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^
            (num.rounds
              (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
          (stopCoeff * (Real.log (Real.log (baseline.inputSize : ℝ))) ^ (1 : ℝ) +
            stopConst) ^ B :=
      pow_le_pow_right₀ hstopBase_ge_one hfinalDim
    simpa [Nat.cast_pow] using hpow_base.trans (hpow_exp.trans hdimReal)
  have hpowNat :
      (B * GapQSBaseline.paperCRSection47BinaryHeight
          (num.rounds
            (paperClaim34CRPowerRoundIndex num.powerRoundCount
              num.finalPowerRoundIndex)).ADom.lowerDeg + B) ^
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
    have hpowRealCast :
        (((B * GapQSBaseline.paperCRSection47BinaryHeight
            (num.rounds
              (paperClaim34CRPowerRoundIndex num.powerRoundCount
                num.finalPowerRoundIndex)).ADom.lowerDeg + B) ^
            (num.rounds
              (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim : ℕ) : ℝ) ≤
          ((prodCheckDomain F baseline.Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul]
      simpa [H, Nat.cast_pow, Nat.cast_add, Nat.cast_mul] using hpowReal
    exact Nat.cast_le.mp hpowRealCast
  exact num.finalStoppingBinomial_of_finalBinaryHeight_envelope
    hprevDim hheight_eq le_rfl hfinalDim hpowNat

/-- Compose the stored §4.7 schedule recurrence with the paper's
critical-index analysis to obtain the final stopping binomial.

This is the direct schedule-level version of the §4.7 stopping paragraph:
the stored lower-degree sequence starts at the product-check lower degree,
obeys the exact §4.6 power-digit recurrence through the critical index, has
bounded active dimension throughout the positive-exponent prefix, and has
bounded dimension at the final base-`2` round.  Above a finite field
threshold, the final linearization binomial therefore fits inside the
product-check dimension. -/
theorem exists_finalStoppingBinomial_threshold_of_activeSchedule
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp)
    {B : ℕ} (hB : 1 ≤ B)
    (hdimPrefix :
      ∀ i : ℕ, i < GapQSBaseline.paperCRSection47CriticalIndex hasymp.beta →
        num.activeDimSeq i ≤ B)
    (hprevDim :
      (num.rounds
        (paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex)).ADom.dim ≤ B)
    (hfinalDim :
      (num.rounds
        (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤ B) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      Extensions.linDim
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let crit : ℕ := GapQSBaseline.paperCRSection47CriticalIndex hasymp.beta
  rcases
      hasymp.exists_uniform_finalStoppingBinomial_threshold_of_powerDigitSequences
        (B := B) hB with
    ⟨qStop, hqStop⟩
  refine ⟨qStop, ?_⟩
  intro hlarge
  have hcritRound : crit < num.powerRoundCount + 1 := by
    rw [num.powerRoundCount_eq]
    dsimp [GapQSBaseline.paperCRSection47PowerRoundCount]
    omega
  have hcritSuccRound : crit + 1 < num.powerRoundCount + 1 := by
    rw [num.powerRoundCount_eq]
    dsimp [GapQSBaseline.paperCRSection47PowerRoundCount]
    omega
  have hfinalVal :
      (num.finalPowerRoundIndex : ℕ) = crit := by
    simpa [crit] using num.finalPowerRoundIndex_val_eq_critical
  have hcritDimSeq :
      num.activeDimSeq crit ≤ B := by
    unfold activeDimSeq
    rw [dite_eq_left hcritRound]
    have hidx :
        (⟨crit, hcritRound⟩ : Fin (num.powerRoundCount + 1)) =
          paperClaim34CRPowerRoundIndex num.powerRoundCount
            num.finalPowerRoundIndex := by
      ext
      simp [paperClaim34CRPowerRoundIndex, hfinalVal]
    rw [hidx]
    exact hprevDim
  have hfinalDimSeq :
      num.activeDimSeq (crit + 1) ≤ B := by
    unfold activeDimSeq
    rw [dite_eq_left hcritSuccRound]
    have hidx :
        (⟨crit + 1, hcritSuccRound⟩ : Fin (num.powerRoundCount + 1)) =
          paperClaim34CRLinearizationSourceIndex num.powerRoundCount := by
      ext
      simp [paperClaim34CRLinearizationSourceIndex, num.powerRoundCount_eq,
        GapQSBaseline.paperCRSection47PowerRoundCount, crit]
    rw [hidx]
    exact hfinalDim
  have hsuccPower :
      ∀ i : ℕ, i ≤ crit →
        num.activeLowerDegSeq (i + 1) ≤
          num.activeDimSeq i *
            GapQSBaseline.paperCRSection47PowerDigitHeight
              (num.activeLowerDegSeq i)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim *
            (GapQSBaseline.paperCRSection47PowerBaseForDim
              (num.activeLowerDegSeq i)
              (prodCheckDomain F baseline.Ψ.d
                (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim - 1) := by
    intro i hi
    have hiPower : i < num.powerRoundCount := by
      rw [num.powerRoundCount_eq]
      dsimp [GapQSBaseline.paperCRSection47PowerRoundCount]
      simpa [crit] using Nat.lt_succ_of_le hi
    exact le_of_eq (num.activeLowerDegSeq_succ_eq_powerDigit (i := i) hiPower)
  have hstop :=
    hqStop hlarge
      (by simpa using num.activeLowerDegSeq_zero)
      hdimPrefix hcritDimSeq hfinalDimSeq hsuccPower
  have hsourceIdx :
      (⟨crit + 1, hcritSuccRound⟩ : Fin (num.powerRoundCount + 1)) =
        paperClaim34CRLinearizationSourceIndex num.powerRoundCount := by
    ext
    simp [paperClaim34CRLinearizationSourceIndex, num.powerRoundCount_eq,
      GapQSBaseline.paperCRSection47PowerRoundCount, crit]
  have hlowerFinal :
      num.activeLowerDegSeq (crit + 1) =
        (num.rounds
          (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg := by
    unfold activeLowerDegSeq
    rw [dite_eq_left hcritSuccRound, hsourceIdx]
  have hdimFinal :
      num.activeDimSeq (crit + 1) =
        (num.rounds
          (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim := by
    unfold activeDimSeq
    rw [dite_eq_left hcritSuccRound, hsourceIdx]
  simpa [crit, hlowerFinal, hdimFinal] using hstop

/-- The active dimensions before the critical index are bounded by the
product-check dimension once every concrete local-reader tuple fits inside
that budget.

For `R₀` this is exactly the SP-base dimension hypothesis
`k+2 ≤ D.dim`; for `R_{i+1}` it follows from the composition readout
`d_*(R_{i+1}) = localTupleDimension(R_i)`. -/
theorem activeDimSeq_le_prodCheckDim_of_roundLocalTupleDimBound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    ∀ i : ℕ, i < GapQSBaseline.paperCRSection47CriticalIndex hasymp.beta →
      num.activeDimSeq i ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  intro i hi
  cases i with
  | zero =>
      unfold activeDimSeq
      rw [dite_eq_left (Nat.succ_pos num.powerRoundCount)]
      have hzeroIdx :
          (⟨0, Nat.succ_pos num.powerRoundCount⟩ :
              Fin (num.powerRoundCount + 1)) =
            ⟨0, Nat.succ_pos num.powerRoundCount⟩ := by
        rfl
      rw [hzeroIdx, num.roundZero_eq]
      rw [paperClaim34CRRound_zero_cast_ADom_dim]
      rw [GapQSBaseline.productCheckFirstCompositionActiveDim_eq]
      exact hregime.firstCompositionDim
  | succ j =>
      have hjPower : j < num.powerRoundCount := by
        rw [num.powerRoundCount_eq]
        dsimp [GapQSBaseline.paperCRSection47PowerRoundCount]
        omega
      let idx : Fin num.powerRoundCount := ⟨j, hjPower⟩
      have hround : j + 1 < num.powerRoundCount + 1 := by omega
      have hsuccIdx :
          (⟨j + 1, hround⟩ : Fin (num.powerRoundCount + 1)) =
            paperClaim34CRPowerRoundSuccIndex num.powerRoundCount idx := by
        ext
        rfl
      unfold activeDimSeq
      rw [dite_eq_left hround, hsuccIdx, num.powerSucc_ADom_dim_eq idx]
      exact
        num.roundLocalTupleDimBound
          (paperClaim34CRPowerRoundIndex num.powerRoundCount idx)

/-- The final power-round predecessor `R_{i₀}` has active dimension bounded by
the product-check dimension, because `i₀ > 0` and hence it is the successor of
the previous stored restricted reader. -/
theorem finalPowerRoundADom_dim_le_prodCheckDim_of_roundLocalTupleDimBound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    (num.rounds
      (paperClaim34CRPowerRoundIndex num.powerRoundCount
        num.finalPowerRoundIndex)).ADom.dim ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  let crit : ℕ := GapQSBaseline.paperCRSection47CriticalIndex hasymp.beta
  have hcrit_pos : 0 < crit := by
    simpa [crit] using
      (GapQSBaseline.paperCRSection47CriticalIndex_pos
        hasymp.beta_pos hasymp.beta_lt_one)
  let prev : Fin num.powerRoundCount :=
    ⟨crit - 1, by
      rw [num.powerRoundCount_eq]
      dsimp [GapQSBaseline.paperCRSection47PowerRoundCount]
      omega⟩
  have hfinalVal : (num.finalPowerRoundIndex : ℕ) = crit := by
    simpa [crit] using num.finalPowerRoundIndex_val_eq_critical
  have hidx :
      paperClaim34CRPowerRoundIndex num.powerRoundCount
          num.finalPowerRoundIndex =
        paperClaim34CRPowerRoundSuccIndex num.powerRoundCount prev := by
    ext
    dsimp [paperClaim34CRPowerRoundIndex, paperClaim34CRPowerRoundSuccIndex, prev]
    rw [hfinalVal]
    omega
  rw [hidx, num.powerSucc_ADom_dim_eq prev]
  exact
    num.roundLocalTupleDimBound
      (paperClaim34CRPowerRoundIndex num.powerRoundCount prev)

/-- The final linearization source has bounded active dimension as soon as
the last power-round predecessor has a bounded local-reader tuple. -/
theorem finalSourceADom_dim_le_prodCheckDim_of_roundLocalTupleDimBound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim :=
  num.finalSourceADom_dim_le_of_lastLocalTupleDimension_le
    (num.roundLocalTupleDimBound
      (paperClaim34CRPowerRoundIndex num.powerRoundCount
        num.finalPowerRoundIndex))

/-- Final §4.7 stopping-binomial threshold derived from the stored recurrence
and the concrete local-tuple dimension bound.

This is the paper's stopping paragraph in schedule form: no
extra stopping assumption is needed once the round sequence obeys the
scheduled lower-degree recurrence and all active local-reader tuples remain
within the product-check dimension budget. -/
theorem exists_finalStoppingBinomial_threshold_of_roundLocalTupleDimBound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) →
      Extensions.linDim
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.lowerDeg
          (num.rounds
            (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  have hD :
      1 ≤
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
    exact Nat.succ_le_of_lt (by simpa using hasymp.prodCheckDim_pos)
  exact
    num.exists_finalStoppingBinomial_threshold_of_activeSchedule
      hD
      (num.activeDimSeq_le_prodCheckDim_of_roundLocalTupleDimBound)
      (num.finalPowerRoundADom_dim_le_prodCheckDim_of_roundLocalTupleDimBound)
      (num.finalSourceADom_dim_le_prodCheckDim_of_roundLocalTupleDimBound)

/-- The final pre-linearization restricted reader is the last stored
power-successor round, hence its active domain has the positive-arity
dimension needed by the final Proposition 4.20/SubSp composition step. -/
theorem finalSourceADom_dim_ge_three
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    {hregime : baseline.paperCRThresholdRegime hcard}
    {hasymp : baseline.paperCRLemma33AsymptoticRegime hcard}
    (num : PaperCRSection47ScheduleNumerics F hcard baseline hregime hasymp) :
    3 ≤ (num.rounds
      (paperClaim34CRLinearizationSourceIndex num.powerRoundCount)).ADom.dim := by
  have hNpos : 0 < num.powerRoundCount := num.powerRoundCount_pos
  let last : Fin num.powerRoundCount :=
    ⟨num.powerRoundCount - 1, Nat.sub_lt hNpos (Nat.succ_pos 0)⟩
  have hidx :
      paperClaim34CRLinearizationSourceIndex num.powerRoundCount =
        paperClaim34CRPowerRoundSuccIndex num.powerRoundCount last := by
    ext
    dsimp [paperClaim34CRLinearizationSourceIndex,
      paperClaim34CRPowerRoundSuccIndex, last]
    omega
  rw [hidx, num.roundSucc_eq last]
  exact
    paperClaim34CRRound_succ_ADom_dim_ge_three
      F hcard baseline
      (num.rounds (paperClaim34CRPowerRoundIndex num.powerRoundCount last))
      num.A₀_pos num.Cp_nonneg (num.powerBase_ge_two last)
      (num.powerHeight_pos last) (num.powerDigits last)
      (num.powerGap last) num.hconstants (num.powerInnerDim last)
      (num.powerInnerRho_le_one last) (num.powerThreshold last)
      (num.powerRawLoss last) (num.powerField last) (num.powerBudget last)

end PaperCRSection47ScheduleNumerics

/-- The paper's full §4.6 CR schedule, including the heterogeneous finite
reader sequence, the power-substitution parameters used before the stopping
round, and the final linearization applicability point.

If `powerRoundCount = N`, then `rounds` contains
`R_0, ..., R_N`.  The transitions `R_i -> R_{i+1}` for `i < N`
are the paper's power-substitution-plus-composition steps with parameters
`b_i,t_i`; the final transition out of `R_N` is generated by the
linearization extension-procedure and stored as `final`.

The final-source fields record the §4.7 stopping conditions.  The
linearization source must have positive lower degree, its active lower degree
must not exceed its active upper degree, and the paper's stopping binomial
`binom(s_*(R_{K-1}) + d_*(R_{K-1}), d_*(R_{K-1}))` must fit inside the
product-check/log-scale dimension budget.  Proposition 4.20 then identifies
this binomial with the number of monomial coordinates created by final
linearization.  The final field is the pre-coefficient-replacement linear
reader to which the §4.6 coefficient replacement applies. -/
structure PaperClaim34CRScheduleOutput
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F) where
  powerRoundCount : ℕ
  A₀ : ℝ
  Cp : ℝ
  C : ℝ
  c : ℝ
  hconstants :
    SubspaceVsPoint.concretePositiveAritySubSpFixedTupleSPLemma42AllDimThresholdSharedActiveSoundnessWithConstants
      F C c
  rounds : (i : Fin (powerRoundCount + 1)) →
    PaperClaim34CRRound F hcard baseline A₀ Cp i.1
  powerBase : Fin powerRoundCount → ℕ
  powerHeight : Fin powerRoundCount → ℕ
  /-- Every power-substitution round uses a digit height bounded
  by the product-check dimension budget. -/
  powerHeight_le_dim : ∀ i : Fin powerRoundCount,
    powerHeight i ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  /-- Every power-substitution round uses the exact Proposition 4.19 digit
  height for the §4.6 base chosen from the product-check dimension budget. -/
  powerHeight_eq : ∀ i : Fin powerRoundCount,
    powerHeight i =
      GapQSBaseline.paperCRSection47PowerDigitHeight
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  /-- Every power-substitution round uses the paper's rounded base determined
  by the current active lower degree. -/
  powerBase_eq : ∀ i : Fin powerRoundCount,
    powerBase i =
      GapQSBaseline.paperCRSection47PowerBaseForDim
        (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  powerBase_ge_two : ∀ i : Fin powerRoundCount, 2 ≤ powerBase i
  powerHeight_pos : ∀ i : Fin powerRoundCount, 0 < powerHeight i
  powerDigits : ∀ i : Fin powerRoundCount,
    ((rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.lowerDeg + 1) ≤
      powerBase i ^ powerHeight i
  powerGap : ∀ i : Fin powerRoundCount,
    (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.dim *
        powerHeight i * (powerBase i - 1) ≤
      (rounds (paperClaim34CRPowerRoundIndex powerRoundCount i)).ADom.upperDeg /
        powerBase i ^ (powerHeight i - 1)
  finalLinearizationLower :
    1 ≤ (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.lowerDeg
  finalLinearizationGap :
    (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.lowerDeg ≤
      (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.upperDeg
  finalStoppingBinomial :
    Extensions.linDim
        (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.lowerDeg
        (rounds (paperClaim34CRLinearizationSourceIndex powerRoundCount)).ADom.dim ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  /-- Paper §4.7 uses the constant number of active reads touched by one
  sampled local reader, not the cardinality of the whole shared read alphabet.
  This field records the finite "sufficiently large" extraction target needed
  by the bounded-tuple SubSp composition in every restricted round. -/
  roundLocalTupleDimBound : ∀ i : Fin (powerRoundCount + 1),
    (rounds i).localTupleDimension ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
  final : PaperClaim34SharedLinearActiveReadOutput F hcard baseline
  final_K_eq : final.K = powerRoundCount + 1
  final_A₀_eq : final.A₀ = A₀
  final_Cp_eq : final.Cp = Cp
  /-- The final composition adds one local test to the tests in the last round. -/
  final_testCount_eq : final.preLocalTestCountBound = powerRoundCount + 2
  /-- Before coefficient replacement the final linear forms have support at most two. -/
  final_supportBound_eq : final.preSupportBound = 2
  /-- The coefficient blocks use the last round's local tuple dimension. -/
  final_dim_eq : final.d =
    (powerRoundCount + 1 + productCheckQueryArity baseline.queryArity) * 2 + 2

namespace PaperClaim34CRScheduleOutput

/-- Proposition 4.20 turns the paper's §4.7 stopping binomial into the
dimension bound needed for the final linearization extension. -/
theorem finalLinearizationDimBound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (sched : PaperClaim34CRScheduleOutput F hcard baseline) :
    (Extensions.paperLinearizationExtension
        (sched.rounds (paperClaim34CRLinearizationSourceIndex sched.powerRoundCount)).ADom
        sched.finalLinearizationLower).dom_out.dim ≤
      (prodCheckDomain F baseline.Ψ.d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim := by
  simpa using sched.finalStoppingBinomial

/-- Claim 3.4 absorption threshold for the final reader produced by a concrete
§4.6--§4.7 schedule.  This is the schedule-level form of the large-field
absorption: after the schedule has fixed `K`, `A₀`, and `Cp`, sufficiently large
field size implies the exact absorption predicate used by coefficient
replacement. -/
theorem exists_finalAbsorptionCardThreshold
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {baseline : GapQSBaseline F}
    (sched : PaperClaim34CRScheduleOutput F hcard baseline) :
    ∃ q₀ : ℝ, q₀ ≤ (Fintype.card F : ℝ) → sched.final.IsAbsorbed :=
  sched.final.exists_absorptionCardThreshold

end PaperClaim34CRScheduleOutput

/-- **DFKRS Lemma 3.3, concrete product-check tuple form.**

This follows from the pre-final active-read constructor output by the
final §4.6 coefficient replacement, support accounting, and Claim 3.4
numerical bookkeeping. -/
theorem exists_paperClaim34GeneratedReaderOutput_of_absorbedConstructor
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (hout : PaperClaim34AbsorbedSharedLinearActiveReadOutput F hcard baseline) :
    Nonempty (PaperClaim34GeneratedReaderOutput F hcard baseline) := by
  classical
  rcases hout with ⟨out, hAbs⟩
  exact ⟨out.toGeneratedReaderOutput hAbs⟩

/-- **DFKRS Lemma 3.3 + Claim 3.4, aggregate concrete product-check form for
the Lemma 3.1 / Section 5 baseline.**

The final §3.2 plugging step constructs the concrete reader and its
substituted product-check predicate. Coefficient replacement preserves the
test count and expands each support by at most one coefficient block. -/
theorem exists_paperClaim34ConcreteProductCheckData_of_generatedReader
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (out : PaperClaim34GeneratedReaderOutput F hcard baseline) :
    ∃ data : PaperClaim34ConcreteProductCheckData hcard baseline.Ψ,
      data.localTestCountBound = out.localTestCountBound ∧
      data.localReadSupportBound = out.localReadSupportBound ∧
      data.α = out.α := by
  classical
  let _ : Fintype out.Local := out.localFintype
  let : Nonempty out.Local := out.localNonempty
  let : DecidableEq out.Var := out.varDecidableEq
  have hEqNonempty :
      Nonempty (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx := by
    exact Fintype.card_pos_iff.mp
      (Nat.pos_of_ne_zero
        (prodCheckSystem_card_ne_zero baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)))
  let : Nonempty (prodCheckSystem baseline.Ψ
    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx := hEqNonempty
  let R :
      ConcreteTargetReader
        (prodCheckDomain F baseline.Ψ.d
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard))
        ((prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx ×
          out.Local)
        (productCheckQueryArity baseline.queryArity) :=
    ConcreteTupleReader.targetOfTupleFamily
      out.reader out.domainVar out.varEmb out.varEmb_domain
      out.encoding out.encoding_emb
  let ψ' :
      ((prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx ×
        out.Local) → (R.Var → F) → Prop :=
    fun ω A =>
      prodCheckPluggedEvalFin baseline.Ψ ω.1 (fun i => R.evaluator ω A i) = 0
  have hxs : ∀
      (e : (prodCheckSystem baseline.Ψ
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx)
      (l : out.Local) (i : Fin (productCheckQueryArity baseline.queryArity)),
        R.xs (e, l) i = prodCheckFinQueryPoint baseline.Ψ e i := by
    intro e l i
    change (out.reader e).xs i = prodCheckFinQueryPoint baseline.Ψ e i
    exact out.hxs e i
  have hfiber :
      ∀ (A : R.Var → F)
        (e : (prodCheckSystem baseline.Ψ
          (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx),
          Probability.eventProb (fun l : out.Local => R.isErroneous (e, l) out.ρ A) ≤
            out.ε := by
    exact ConcreteTupleReader.targetOfTupleFamily_fiberSound
      out.reader out.domainVar out.varEmb out.varEmb_domain
      out.encoding out.encoding_emb out.readerSound
  have hsound : R.isSound out.ρ out.ε :=
    concreteTargetReader_isSound_prod_of_fiberwise R hfiber
  refine ⟨paperClaim34ConcreteProductCheckData_of_reader
    (F := F) (hcard := hcard) (Ψ := baseline.Ψ)
    R ψ' hxs ?_ out.localTestCountBound ?_ out.localReadSupportBound ?_ ?_
    out.ρ_pos out.ρ_le_one hsound out.squareGap out.threshold out.α_pos out.α_lt58, ?_⟩
  · intro e l A
    rfl
  · intro e l
    change
      ((ConcreteTupleReader.targetOfTupleFamily
        out.reader out.domainVar out.varEmb out.varEmb_domain
        out.encoding out.encoding_emb).localTests (e, l)).length ≤
          out.localTestCountBound
    rw [ConcreteTupleReader.targetOfTupleFamily_localTests_length]
    exact out.localTestCountBound_spec e l
  · intro e l L hL
    exact
      ConcreteTupleReader.targetOfTupleFamily_localTest_support_card_le
        out.reader out.domainVar out.varEmb out.varEmb_domain
        out.encoding out.encoding_emb out.localTestSupportBound hL
  · intro e l i
    exact
      ConcreteTupleReader.targetOfTupleFamily_evaluator_support_card_le
        out.reader out.domainVar out.varEmb out.varEmb_domain
        out.encoding out.encoding_emb out.evaluatorSupportBound e l i
  · exact ⟨rfl, rfl, rfl⟩

/-- The aggregate Claim 3.4 data for an absorbed reader at the original rate. -/
theorem exists_paperClaim34ConcreteProductCheckData_of_absorbedConstructor
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (baseline : GapQSBaseline F)
    (prefinal : PaperClaim34SharedLinearActiveReadOutput F hcard baseline)
    (hAbs : prefinal.IsAbsorbed) :
    ∃ data : PaperClaim34ConcreteProductCheckData hcard baseline.Ψ,
      data.localTestCountBound = prefinal.preLocalTestCountBound ∧
      data.localReadSupportBound = prefinal.preSupportBound * (prefinal.d + 1) ∧
      data.α = crClaim34Alpha prefinal.K :=
  exists_paperClaim34ConcreteProductCheckData_of_generatedReader
    F hcard baseline (prefinal.toGeneratedReaderOutput hAbs)

/-- The paper's direct all-coefficients conjunction-replacement output, fed by
the aggregate concrete Claim 3.4 data. -/
def reductionOutput_paperClaim34_fullCoeff
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ) :
    ConjOut F :=
  { Sys₀ := fullCoeffVvSystem (concreteTargetClaim34System data.R data.ψ')
      ⌈1 / data.α⌉₊
    eqIdxFintype := fullCoeffVvSystem_eqIdxFintype
      (concreteTargetClaim34System data.R data.ψ') ⌈1 / data.α⌉₊ }

/-- The final paper Claim 3.4 tail has no active-domain dependencies: after
plugging concrete CR readers, all representation variables are core variables,
and full-coefficient replacement does not introduce active domains. -/
theorem reductionOutput_paperClaim34_fullCoeff_activeDep_eq_zero
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (ec : (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.EqIdx) :
    (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.activeDep ec = 0 := by
  apply Nat.eq_zero_of_le_zero
  change
    (fullCoeffVvSystem (concreteTargetClaim34System data.R data.ψ')
      ⌈1 / data.α⌉₊).activeDep ec ≤ 0
  rw [show 0 = ⌈1 / data.α⌉₊ * 0 by simp]
  exact fullCoeffVvSystem_activeDep_le
    (concreteTargetClaim34System data.R data.ψ') ⌈1 / data.α⌉₊
    (B := 0) (by intro ω; rfl) ec

/-- The final paper Claim 3.4 tail has a concrete core-dependency bound coming
from Lemma 3.3's local-reader syntax: each generated reader touches at most
`(localTestCountBound + queryArity) * localReadSupportBound` variables, and the
paper's amplification/full-coefficient step takes `⌈1 / α⌉₊` such readers. -/
theorem reductionOutput_paperClaim34_fullCoeff_coreDep_le
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (ec : (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.EqIdx) :
    (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.coreDep ec ≤
      ⌈1 / data.α⌉₊ *
        ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
          data.localReadSupportBound) := by
  change
    (fullCoeffVvSystem (concreteTargetClaim34System data.R data.ψ')
      ⌈1 / data.α⌉₊).coreDep ec ≤
        ⌈1 / data.α⌉₊ *
          ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
            data.localReadSupportBound)
  exact fullCoeffVvSystem_coreDep_le
    (concreteTargetClaim34System data.R data.ψ') ⌈1 / data.α⌉₊
    (fun ω => data.concreteTargetClaim34System_coreDep_le ω) ec

/-- Completeness for the aggregate Claim 3.4 full-coefficient
tail from a fully satisfiable plugged Claim 3.4 system. -/
theorem reductionOutput_paperClaim34_fullCoeff_complete_of_claim34
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (hclaim34 :
      ∃ a' : (concreteTargetClaim34System data.R data.ψ').Assignment,
        a'.satFrac = 1) :
    letI : Fintype (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.EqIdx :=
      (reductionOutput_paperClaim34_fullCoeff F data).eqIdxFintype
    ∃ a₀ : (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.Assignment,
      a₀.satFrac = 1 := by
  classical
  rcases hclaim34 with ⟨a', ha'⟩
  let _ : Fintype (concreteTargetClaim34System data.R data.ψ').EqIdx :=
    concreteTargetClaim34System_eqIdxFintype data.R data.ψ'
  let iN : Nonempty (concreteTargetClaim34System data.R data.ψ').EqIdx :=
    data.randNonempty
  obtain ⟨hne, hfull⟩ :=
    satFrac_eq_one_elim (Sys := concreteTargetClaim34System data.R data.ψ') a' ha'
  let aAmp : (ampSystem (concreteTargetClaim34System data.R data.ψ')
      ⌈1 / data.α⌉₊).Assignment :=
    { active := a'.active, core := a'.core }
  have hAmp : aAmp.satFrac = 1 :=
    ampSystem_complete (concreteTargetClaim34System data.R data.ψ') ⌈1 / data.α⌉₊
      hne aAmp hfull
  dsimp [reductionOutput_paperClaim34_fullCoeff]
  exact fullCoeffVvSystem_complete_of_ampSystem_satFrac_eq_one
    (concreteTargetClaim34System data.R data.ψ') ⌈1 / data.α⌉₊ aAmp hAmp

/-- Completeness for the aggregate Claim 3.4 tail from the
low-degree product-check table produced by the paper's YES-side construction. -/
theorem reductionOutput_paperClaim34_fullCoeff_complete_of_lowDegreeProductCheck
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (hcomplete :
      ∃ g : LDF F
          (prodCheckDomain F Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
          (prodCheckDomain F Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg,
        ∀ e :
          (prodCheckSystem Ψ
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
          (prodCheckSystem Ψ
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
            (fun _ : Unit =>
              g.ofLE
                (prodCheckDomain F Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
            (fun _ => 0) = 0) :
    letI : Fintype (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.EqIdx :=
      (reductionOutput_paperClaim34_fullCoeff F data).eqIdxFintype
    ∃ a₀ : (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.Assignment,
      a₀.satFrac = 1 := by
  classical
  obtain ⟨g, hg⟩ := hcomplete
  exact reductionOutput_paperClaim34_fullCoeff_complete_of_claim34 F data
    (data.complete_at_lowDegreeProductCheck hg)

/-- Structured Theorem 2.2 tail with the paper's full-coefficient Proposition
3.7, from the aggregate Claim 3.4 data. -/
theorem Theorem_2_2_genuine_paperClaim34_fullCoeff
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (baseline_far : ∀ a : (prodCheckInputSystem Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) :
    letI : Fintype (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.EqIdx :=
      (reductionOutput_paperClaim34_fullCoeff F data).eqIdxFintype
    (∀ a₀ : (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.Assignment,
        a₀.satFrac ≤ 2 / (Fintype.card F : ℝ))
    ∧
    ((∃ g : LDF F
          (prodCheckDomain F Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
          (prodCheckDomain F Ψ.d
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg,
        ∀ e :
          (prodCheckSystem Ψ
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
          (prodCheckSystem Ψ
            (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
            (fun _ : Unit =>
              g.ofLE
                (prodCheckDomain F Ψ.d
                  (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
            (fun _ => 0) = 0) →
      ∃ a₀ : (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.Assignment,
        a₀.satFrac = 1)
    ∧ (data.α < 5 / 8) := by
  classical
  let iC : Fintype (concreteTargetClaim34System data.R data.ψ').EqIdx :=
    concreteTargetClaim34System_eqIdxFintype data.R data.ψ'
  let iN : Nonempty (concreteTargetClaim34System data.R data.ψ').EqIdx :=
    data.randNonempty
  let iF : Fintype (reductionOutput_paperClaim34_fullCoeff F data).Sys₀.EqIdx :=
    (reductionOutput_paperClaim34_fullCoeff F data).eqIdxFintype
  refine ⟨?_, ?_, data.hα58⟩
  · intro a₀
    have h2 : ∀ a' : (concreteTargetClaim34System data.R data.ψ').Assignment,
        @RestrictedEqSystem.Assignment.satFrac _ _ _ _ iC a'
          ≤ (Fintype.card F : ℝ) ^ (-data.α) :=
      data.soundness_at_baseline baseline_far
    have h3 : ∀ a'' : (ampSystem (concreteTargetClaim34System data.R data.ψ')
          ⌈1 / data.α⌉₊).Assignment,
        a''.satFrac ≤ 1 / (Fintype.card F : ℝ) :=
      ampSystem_soundness (concreteTargetClaim34System data.R data.ψ') data.α
        data.α_pos h2
    have hsound := fullCoeffVvSystem_soundness_of_amp_bound
      (concreteTargetClaim34System data.R data.ψ') ⌈1 / data.α⌉₊ h3 a₀
    have htwo : (2 : ℝ) / (Fintype.card F : ℝ)
        = 1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
      ring
    rw [htwo]
    exact hsound
  · intro hcomplete
    exact reductionOutput_paperClaim34_fullCoeff_complete_of_lowDegreeProductCheck
      F data hcomplete

/-- The aggregate full-coefficient endpoint stated as an
existential. -/
theorem theorem_2_2_of_paperClaim34_fullCoeff
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (baseline_far : ∀ a : (prodCheckInputSystem Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) :
    ∃ (Sys₀ : RestrictedEqSystem F) (_ : Fintype Sys₀.EqIdx),
      (∀ a₀ : Sys₀.Assignment, a₀.satFrac ≤ 2 / (Fintype.card F : ℝ))
      ∧
      ((∃ g : LDF F
            (prodCheckDomain F Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
            (prodCheckDomain F Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg,
          ∀ e :
            (prodCheckSystem Ψ
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
            (prodCheckSystem Ψ
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
              (fun _ : Unit =>
                g.ofLE
                  (prodCheckDomain F Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
              (fun _ => 0) = 0) →
        ∃ a₀ : Sys₀.Assignment, a₀.satFrac = 1)
      ∧ (data.α < 5 / 8) := by
  classical
  let out := reductionOutput_paperClaim34_fullCoeff F data
  let _ : Fintype out.Sys₀.EqIdx := out.eqIdxFintype
  have h := Theorem_2_2_genuine_paperClaim34_fullCoeff F data baseline_far
  exact ⟨out.Sys₀, out.eqIdxFintype, h⟩

/-- The aggregate full-coefficient endpoint, with the
constant-dependency witness made explicit. This is the dependency-accurate
version of `theorem_2_2_of_paperClaim34_fullCoeff`: the bound `B` is determined
by the generated CR reader's local-test/evaluator syntax and the amplification
length `⌈1 / α⌉₊`. -/
theorem theorem_2_2_of_paperClaim34_fullCoeff_with_dependency
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)}
    {n : ℕ} {Ψ : ProductCheckInput F n}
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (data : PaperClaim34ConcreteProductCheckData hcard Ψ)
    (baseline_far : ∀ a : (prodCheckInputSystem Ψ).Assignment,
      a.satFrac ≤ 2 / (Fintype.card F : ℝ)) :
    ∃ (Sys₀ : RestrictedEqSystem F) (_ : Fintype Sys₀.EqIdx) (B : ℕ),
      (∀ e : Sys₀.EqIdx, Sys₀.activeDep e = 0)
      ∧
      (∀ e : Sys₀.EqIdx, Sys₀.coreDep e ≤ B)
      ∧
      (∀ a₀ : Sys₀.Assignment, a₀.satFrac ≤ 2 / (Fintype.card F : ℝ))
      ∧
      ((∃ g : LDF F
            (prodCheckDomain F Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).dim
            (prodCheckDomain F Ψ.d
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg,
          ∀ e :
            (prodCheckSystem Ψ
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).EqIdx,
            (prodCheckSystem Ψ
              (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).evalEq e
              (fun _ : Unit =>
                g.ofLE
                  (prodCheckDomain F Ψ.d
                    (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lower_le_upper)
              (fun _ => 0) = 0) →
        ∃ a₀ : Sys₀.Assignment, a₀.satFrac = 1)
      ∧ (data.α < 5 / 8) := by
  classical
  let out := reductionOutput_paperClaim34_fullCoeff F data
  let B :=
    ⌈1 / data.α⌉₊ *
      ((data.localTestCountBound + productCheckQueryArity Ψ.queryArity) *
        data.localReadSupportBound)
  let _ : Fintype out.Sys₀.EqIdx := out.eqIdxFintype
  have h := Theorem_2_2_genuine_paperClaim34_fullCoeff F data baseline_far
  refine ⟨out.Sys₀, out.eqIdxFintype, B, ?_, ?_, h.1, h.2.1, h.2.2⟩
  · intro e
    exact reductionOutput_paperClaim34_fullCoeff_activeDep_eq_zero F data e
  · intro e
    exact reductionOutput_paperClaim34_fullCoeff_coreDep_le F data e

end

end
end PCP.DFKRS
