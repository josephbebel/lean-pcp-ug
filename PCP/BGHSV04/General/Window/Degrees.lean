import PCP.BGHSV04.General.Window.QueryCount
import PCP.BGHSV04.General.Parameters.WindowFieldTooSmall

/-!
# The general-`m` window verifier with its degree parameters chosen

`exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep` (module
`PCP.BGHSV04.General.Window.PCPP`) takes five degree parameters (`dA`, `dP`, `gateDegree`,
`psiDegree`, `degreeBound`) and thirteen side conditions on them. This file chooses

* `dA = gateDegree = m · 2^h` (the §6.2 interpolation degree: `m` variables of individual
  degree `< 2^h`);
* `psiDegree = 116 = (|ConstantGateType| - 1) + 3·(|Fin 4 → ZMod 2| - 1)`;
* `dP = 118 · (m + 1) · 2^h`, which covers the case `b = 1` of `hconstraint`, `116 · m · 2^h`,
  plus its term `j·(2^h - 1)` with `j ≤ m + 1`;
* `degreeBound = 118 · m · (m + 1) · 2^h = m · dP`,

and proves all thirteen conditions from the single field-size hypothesis

`(118 · m · (m + 1) + 1) · 2^h ≤ ε · |F|`,

which is `hrootZero` written out, together with `ε ≤ 1/100`. Two of the thirteen are facts about
polynomials rather than arithmetic: `hgate` follows from
`totalDegree_structuredInterpolation_le_card` and `hpsi` from `totalDegree_gateRuleInterpolate_le`.

The resulting verifier is `exists_generalWindowVerifier_atDegrees`, the analogue for ambient
dimension `m = n + 1` of `exists_mainConstructVerifier`. It is stated for one Circuit Value
instance `X : CircuitValueInput inputN` (input type `Unit`; the circuit-uniform form is in
`PCP.BGHSV04.General.Window.Uniform`) and over an abstract field.

The field is abstract because `blockMainConstructField_generalWindow_rootZero_infeasible` shows that
the size hypothesis fails over the §6.2 field `blockMainConstructField m n` for every
`ε ≤ 29m/8192`, so at `ε = 1/100` for every `m ≥ 3`. The theorem is therefore applied at the
enlarged field of exponent `blockWindowFieldExponent m ε`, whose numerics are in
`PCP.BGHSV04.General.Parameters.EnlargedNumerics`.

The query count of this verifier is at least `|F|!` (`generalWindowBinaryQueryCount_ge_factorial`),
because the arity uniformization of `PCP.BGHSV04.Verifier.ArityReindex` costs a factorial. The
`n^{1/m}` saving holds only for the query positions of the local view before that uniformization
(`bundledPhysicalGeneralFullQueryCountRep_pow_lt_of_blockHeight`), so this verifier does not give
the query bound needed by `exists_theorem26_basicIngredients`; the balanced verifiers of
`PCP.BGHSV04.General.Window.BalancedPCPP` avoid the factorial.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-! ### 1. The degree parameters -/

/-- The §6.2 assignment degree at ambient dimension `m` over a name block of height `h`. -/
def generalWindowAssignmentDegree (m h : ℕ) : ℕ := m * 2 ^ h

/-- The §6.2 constraint degree `118·(m + 1)·2^h`: the case `b = 1` of `hconstraint`, `116·m·2^h`,
plus its `j`-term. -/
def generalWindowConstraintDegree (m h : ℕ) : ℕ := 118 * (m + 1) * 2 ^ h

/-- The degree of the gate interpolants, `m · 2^h`, the same interpolation bound as the
assignment degree. -/
def generalWindowGateDegree (m h : ℕ) : ℕ := m * 2 ^ h

/-- The gate-rule degree `(|ConstantGateType| - 1) + 3·(|Fin 4 → ZMod 2| - 1) = 71 + 45`. -/
def generalWindowPsiDegree : ℕ := 116

/-- The degree bound `118 · m · (m + 1) · 2^h = m · dP`. -/
def generalWindowDegreeBound (m h : ℕ) : ℕ := 118 * m * (m + 1) * 2 ^ h

theorem generalWindowDegreeBound_eq (m h : ℕ) :
    generalWindowDegreeBound m h = m * generalWindowConstraintDegree m h := by
  unfold generalWindowDegreeBound generalWindowConstraintDegree
  ring

/-! ### 2. The two polynomial-degree facts -/

/-- **`hgate`.**  A gate interpolant is a `structuredInterpolation`, so its total degree is at most
`m · |Fin h → ZMod 2|`. -/
theorem totalDegree_structuredGateInterpolants_le
    {F Gate : Type*} [Field F] [Algebra (ZMod 2) F] {f h m l : ℕ}
    (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (gateNodes : Gate → F) (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate) (j : Fin l) :
    (structuredGateInterpolants b hhf gateNodes gateTable j).totalDegree ≤
      m * Fintype.card (Fin h → ZMod 2) :=
  totalDegree_structuredInterpolation_le_card b hhf _

/-- **`hpsi`.**  The constant-gate rule interpolant has total degree at most `116`. -/
theorem totalDegree_constantGateRuleInterpolate_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F) :
    (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
      (fun v : Fin 4 → ZMod 2 => structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := F))).totalDegree ≤ generalWindowPsiDegree := by
  have h := totalDegree_gateRuleInterpolate_le (canonicalConstantGateNodesOf hGateCard)
    (fun v : Fin 4 → ZMod 2 => structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
    (constantGateRule (F := F))
  have h4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
  rw [constantGateType_card_eq, h4] at h
  simpa [generalWindowPsiDegree] using h

/-- **`hgate` at the chosen `gateDegree`.** -/
theorem generalWindow_hgate
    {F Gate : Type*} [Field F] [Algebra (ZMod 2) F] {f h m l : ℕ}
    (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (gateNodes : Gate → F) (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate) (j : Fin l) :
    (structuredGateInterpolants b hhf gateNodes gateTable j).totalDegree ≤
      generalWindowGateDegree m h := by
  have hcard : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by simp
  have hbound := totalDegree_structuredGateInterpolants_le b hhf gateNodes gateTable j
  rw [hcard] at hbound
  simpa [generalWindowGateDegree] using hbound

/-! ### 3. The arithmetic side conditions -/

variable {m h : ℕ}

theorem generalWindow_hassignment (m h : ℕ) :
    m * Fintype.card (Fin h → ZMod 2) ≤ generalWindowAssignmentDegree m h := by
  have hcard : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by simp
  rw [hcard]
  unfold generalWindowAssignmentDegree
  omega

/-- **`hconstraint`.** For `j ≤ m + 1` and either value of `b`, the constraint degree
`generalWindowConstraintDegree m h` covers the case bound plus `j·(2^h - 1)`. -/
theorem generalWindow_hconstraint (m h : ℕ) {j : ℕ} (hj : j ≤ m + 1) (b : Fin 2) :
    (if b = 0 then
        Fintype.card (Fin 4 → ZMod 2) * (m * Fintype.card (Fin h → ZMod 2))
      else
        ((Fintype.card ConstantGateType - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
          (m * Fintype.card (Fin h → ZMod 2))) +
      j * (Fintype.card (Fin h → ZMod 2) - 1) ≤ generalWindowConstraintDegree m h := by
  have hcard : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by simp
  have h4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
  have hone : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  rw [hcard, h4, constantGateType_card_eq]
  unfold generalWindowConstraintDegree
  have hstage : j * (2 ^ h - 1) ≤ (m + 1) * 2 ^ h := by
    have h1 : j * (2 ^ h - 1) ≤ (m + 1) * (2 ^ h - 1) := Nat.mul_le_mul_right _ hj
    have h2 : (m + 1) * (2 ^ h - 1) ≤ (m + 1) * 2 ^ h := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmain : (116 : ℕ) * (m * 2 ^ h) + (m + 1) * 2 ^ h ≤ 118 * (m + 1) * 2 ^ h := by
    have hexp : (118 : ℕ) * (m + 1) * 2 ^ h = 116 * (m * 2 ^ h) + (2 * m + 118) * 2 ^ h := by
      ring
    have hcmp : (m + 1) * 2 ^ h ≤ (2 * m + 118) * 2 ^ h :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hsmall : (16 : ℕ) * (m * 2 ^ h) ≤ 116 * (m * 2 ^ h) := by
    exact Nat.mul_le_mul_right _ (by omega)
  split_ifs <;> omega

theorem generalWindow_hresDegree₀ (m h : ℕ) :
    max (m * generalWindowConstraintDegree m h)
      (Fintype.card (Fin 4 → ZMod 2) * (m * generalWindowAssignmentDegree m h)) ≤
      generalWindowDegreeBound m h := by
  have h4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
  rw [h4, generalWindowDegreeBound_eq]
  refine max_le le_rfl ?_
  unfold generalWindowAssignmentDegree generalWindowConstraintDegree
  have hexp : 16 * (m * (m * 2 ^ h)) = (16 * m) * (m * 2 ^ h) := by ring
  have hexp' : m * (118 * (m + 1) * 2 ^ h) = (118 * (m + 1)) * (m * 2 ^ h) := by ring
  have hcmp : (16 : ℕ) * m ≤ 118 * (m + 1) := by omega
  calc 16 * (m * (m * 2 ^ h)) = (16 * m) * (m * 2 ^ h) := hexp
    _ ≤ (118 * (m + 1)) * (m * 2 ^ h) := Nat.mul_le_mul_right _ hcmp
    _ = m * (118 * (m + 1) * 2 ^ h) := hexp'.symm

theorem generalWindow_hresDegree₁ (m h : ℕ) :
    max (m * generalWindowConstraintDegree m h)
      (generalWindowPsiDegree *
        max (generalWindowGateDegree m h) (m * generalWindowAssignmentDegree m h)) ≤
      generalWindowDegreeBound m h := by
  rw [generalWindowDegreeBound_eq]
  refine max_le le_rfl ?_
  unfold generalWindowPsiDegree generalWindowGateDegree generalWindowAssignmentDegree
    generalWindowConstraintDegree
  have hmax : max (m * 2 ^ h) (m * (m * 2 ^ h)) = m * (m * 2 ^ h) := by
    refine max_eq_right ?_
    have : (1 : ℕ) * (m * 2 ^ h) ≤ m * (m * 2 ^ h) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact Nat.mul_le_mul_right _ hm
    omega
  rw [hmax]
  have hexp : (116 : ℕ) * (m * (m * 2 ^ h)) = (116 * m) * (m * 2 ^ h) := by ring
  have hexp' : m * (118 * (m + 1) * 2 ^ h) = (118 * (m + 1)) * (m * 2 ^ h) := by ring
  have hcmp : (116 : ℕ) * m ≤ 118 * (m + 1) := by omega
  calc 116 * (m * (m * 2 ^ h)) = (116 * m) * (m * 2 ^ h) := hexp
    _ ≤ (118 * (m + 1)) * (m * 2 ^ h) := Nat.mul_le_mul_right _ hcmp
    _ = m * (118 * (m + 1) * 2 ^ h) := hexp'.symm

theorem generalWindow_hdegree (m h : ℕ) :
    m * Fintype.card (Fin h → ZMod 2) ≤ generalWindowDegreeBound m h := by
  have hcard : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by simp
  rw [hcard]
  unfold generalWindowDegreeBound
  have hcmp : m ≤ 118 * m * (m + 1) := by nlinarith
  exact Nat.mul_le_mul_right _ hcmp

/-- The quantity every root condition is measured against: `(118 · m · (m + 1) + 1) · 2^h`, that
is, `m · dP + 2^h`. -/
def generalWindowRootNumerator (m h : ℕ) : ℕ := (118 * m * (m + 1) + 1) * 2 ^ h

theorem generalWindowRootNumerator_eq (m h : ℕ) :
    generalWindowRootNumerator m h =
      m * generalWindowConstraintDegree m h + Fintype.card (Fin h → ZMod 2) := by
  have hcard : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by simp
  rw [hcard]
  unfold generalWindowRootNumerator generalWindowConstraintDegree
  ring

theorem generalWindowDegreeBound_succ_le (m h : ℕ) :
    generalWindowDegreeBound m h + 1 ≤ generalWindowRootNumerator m h := by
  have hone : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  unfold generalWindowDegreeBound generalWindowRootNumerator
  have hexp : (118 * m * (m + 1) + 1) * 2 ^ h = 118 * m * (m + 1) * 2 ^ h + 2 ^ h := by ring
  omega

/-! ### 4. The field-size hypothesis, and what it buys -/

/-- `5·dA ≤ 100·(m·dP + 2^h)`. -/
theorem generalWindowAssignmentDegree_le (m h : ℕ) :
    5 * generalWindowAssignmentDegree m h ≤ 100 * generalWindowRootNumerator m h := by
  unfold generalWindowAssignmentDegree generalWindowRootNumerator
  have hexp₀ : 5 * (m * 2 ^ h) = (5 * m) * 2 ^ h := by ring
  have hexp₁ : 100 * ((118 * m * (m + 1) + 1) * 2 ^ h) =
      (100 * (118 * m * (m + 1) + 1)) * 2 ^ h := by ring
  have hcoef : 5 * m ≤ 100 * (118 * m * (m + 1) + 1) := by nlinarith
  calc 5 * (m * 2 ^ h) = (5 * m) * 2 ^ h := hexp₀
    _ ≤ (100 * (118 * m * (m + 1) + 1)) * 2 ^ h := Nat.mul_le_mul_right _ hcoef
    _ = 100 * ((118 * m * (m + 1) + 1) * 2 ^ h) := hexp₁.symm

/-- `5·dP ≤ 100·(m·dP + 2^h)` for `m ≥ 1`. This is the condition that needs the factor `100`, that
is, the hypothesis `ε ≤ 1/100`. -/
theorem generalWindowConstraintDegree_le {m : ℕ} (hm : 0 < m) (h : ℕ) :
    5 * generalWindowConstraintDegree m h ≤ 100 * generalWindowRootNumerator m h := by
  unfold generalWindowConstraintDegree generalWindowRootNumerator
  have hexp₀ : 5 * (118 * (m + 1) * 2 ^ h) = (590 * (m + 1)) * 2 ^ h := by ring
  have hexp₁ : 100 * ((118 * m * (m + 1) + 1) * 2 ^ h) =
      (100 * (118 * m * (m + 1) + 1)) * 2 ^ h := by ring
  have hcoef : 590 * (m + 1) ≤ 100 * (118 * m * (m + 1) + 1) := by nlinarith
  calc 5 * (118 * (m + 1) * 2 ^ h) = (590 * (m + 1)) * 2 ^ h := hexp₀
    _ ≤ (100 * (118 * m * (m + 1) + 1)) * 2 ^ h := Nat.mul_le_mul_right _ hcoef
    _ = 100 * ((118 * m * (m + 1) + 1) * 2 ^ h) := hexp₁.symm

/-- The `ℕ`-level form of the field-size hypothesis: `100 · (m·dP + 2^h) ≤ |F|`. -/
theorem generalWindow_card_ge {F : Type*} [Fintype F] {m h : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 100)
    (hFsize : ((generalWindowRootNumerator m h : ℕ) : ℝ) ≤ ε * (Fintype.card F : ℝ)) :
    100 * generalWindowRootNumerator m h ≤ Fintype.card F := by
  have hC : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  have hcast : ((100 * generalWindowRootNumerator m h : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- **`hrootZero`** from the field-size hypothesis. -/
theorem generalWindow_hrootZero {F : Type*} [Fintype F] {m h : ℕ} {ε : ℝ}
    (hFpos : (0 : ℝ) < (Fintype.card F : ℝ))
    (hFsize : ((generalWindowRootNumerator m h : ℕ) : ℝ) ≤ ε * (Fintype.card F : ℝ)) :
    ((m * generalWindowConstraintDegree m h + Fintype.card (Fin h → ZMod 2) : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ ε := by
  rw [← generalWindowRootNumerator_eq, div_le_iff₀ hFpos]
  linarith

/-- **`hrootEdge`** from the field-size hypothesis. -/
theorem generalWindow_hrootEdge {F : Type*} [Fintype F] {m h : ℕ} {ε : ℝ}
    (hFpos : (0 : ℝ) < (Fintype.card F : ℝ))
    (hFsize : ((generalWindowRootNumerator m h : ℕ) : ℝ) ≤ ε * (Fintype.card F : ℝ)) :
    (generalWindowDegreeBound m h : ℝ) / (Fintype.card F : ℝ) ≤ ε := by
  have hle : ((generalWindowDegreeBound m h : ℕ) : ℝ) ≤
      ((generalWindowRootNumerator m h : ℕ) : ℝ) := by
    have := generalWindowDegreeBound_succ_le m h
    exact_mod_cast Nat.le_of_succ_le this
  rw [div_le_iff₀ hFpos]
  linarith

/-- **`hdegree_param`** from the field-size hypothesis and `ε ≤ 1/6`. -/
theorem generalWindow_hdegreeParam {F : Type*} [Fintype F] {m h : ℕ} {ε : ℝ}
    (hFpos : (0 : ℝ) < (Fintype.card F : ℝ)) (hε : ε ≤ 1 / 6)
    (hFsize : ((generalWindowRootNumerator m h : ℕ) : ℝ) ≤ ε * (Fintype.card F : ℝ)) :
    ((generalWindowDegreeBound m h + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6 := by
  have hle : ((generalWindowDegreeBound m h + 1 : ℕ) : ℝ) ≤
      ((generalWindowRootNumerator m h : ℕ) : ℝ) := by
    exact_mod_cast generalWindowDegreeBound_succ_le m h
  rw [div_le_iff₀ hFpos]
  nlinarith

/-! ### 5. The verifier -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 4000000 in
/-- **The general-`m` window verifier, with its degree parameters chosen.**

`exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep` with `dA`, `dP`, `gateDegree`,
`psiDegree`, `degreeBound` set to the values of §1 and all thirteen of its degree side
conditions derived from the single field-size hypothesis

`hFsize : (118·m·(m+1) + 1)·2^h ≤ ε · |F|`   (`m = n + 1`),

together with `ε ≤ 1/100`. It is the analogue for `m = n + 1 ≥ 1` of
`exists_mainConstructVerifier`, stated for one Circuit Value instance `X`: the input type is `Unit`
and the language is `fun _ W => circuitValueLanguage inputN X W`. The circuit-uniform form is in
`PCP.BGHSV04.General.Window.Uniform`. The conclusion states the query count explicitly;
`generalWindowBinaryQueryCount_ge_factorial` bounds it below by `|F|!`. -/
theorem exists_generalWindowVerifier_atDegrees
    (rep : ℕ) (hrep : 0 < rep) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) ≤
            2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) =
            2 ^ bundleBits)
        (hn : 0 < inputN)
        (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (hlambda : 0 ≤ lambda)
        (hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (hεpos : 0 < ε)
        (hε100 : ε ≤ 1 / 100)
        (hεα : ε / 2 ^ 28 ≤ α)
        (hFsize : ((generalWindowRootNumerator (n + 1) h : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ))
        (hbits : 2 ≤ 2 ^ bundleBits)
        (hInput : 0 < inputRepeat)
        (hProof : 0 < proofRepeat)
        (hA : 0 < bundleBits)
        (hsampling0 : 0 < samplingDelta)
        (hsampling1 : samplingDelta ≤ 1)
        (hinput_lt : samplingDelta < inputFarDelta)
        (hinput_le_one : inputFarDelta ≤ 1)
        (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (hτ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (hthreshold : rho ≤ bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat
          proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits inputN n F ε
          samplingDelta inputFarDelta),
        ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand),
          queryCount = binaryQueryCount bundleBits
              (weightedQueryCount
                (factorialQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin h → ZMod 2))))
                inputRepeat proofRepeat) ∧
            ∃ V : PCPPVerifier Unit inputN proofLen 1 queryCount Rand
                (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
              V.RobustSoundness rho := by
  classical
  obtain ⟨α, hα, hV⟩ :=
    exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep rep hrep
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ _ Y _ _ inputN f n h bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X hmh hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ
    hthreshold
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  have hnat := generalWindow_card_ge (F := F) (m := n + 1) (h := h) hε100 hFsize
  have hres := hV F Y inputN f n h
    (generalWindowAssignmentDegree (n + 1) h) (generalWindowConstraintDegree (n + 1) h)
    (generalWindowGateDegree (n + 1) h) generalWindowPsiDegree
    (generalWindowDegreeBound (n + 1) h) bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X hmh hGateCard direction hdirY
    (fun _ _ => 0) (fun _ _ _ _ => 0) hcard hcardEq hn
    (le_trans (generalWindowAssignmentDegree_le (n + 1) h) hnat)
    (le_trans (generalWindowConstraintDegree_le (Nat.succ_pos n) h) hnat)
    hdim hlambda hsmall hlambdaBound hcardY hεpos hεα
    (fun j => generalWindow_hgate basis hhf _ _ j)
    (totalDegree_constantGateRuleInterpolate_le basis hh4 hGateCard)
    (generalWindow_hresDegree₀ (n + 1) h) (generalWindow_hresDegree₁ (n + 1) h)
    (generalWindow_hrootZero (F := F) hFpos hFsize)
    (generalWindow_hrootEdge (F := F) hFpos hFsize)
    hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one (by linarith)
    (generalWindow_hdegreeParam (F := F) hFpos (by linarith) hFsize)
    (by
      have := generalWindowDegreeBound_succ_le (n + 1) h
      omega)
    hparam hproof_param hτ (generalWindow_hassignment (n + 1) h)
    (fun _i j b => generalWindow_hconstraint (n + 1) h (by omega) b)
    (generalWindow_hdegree (n + 1) h) hthreshold
  obtain ⟨V, hsound⟩ := hres
  exact ⟨_, _, _, inferInstance, rfl, V, hsound⟩

end

end
end PCP.BGHSV04
