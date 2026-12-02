import PCP.HPS.FrontierVerifier
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! The dense coefficient-table encoding of the HPS circuit gadget. -/

namespace PCP.HPS.QuadEq.EncodedReduction

open MvPolynomial

/-- The coefficient vector of the constant monomial `1`. -/
def hpsConstantCoefficient {N : ℕ} (slot : QS3Slot N) : ZMod 3 :=
  if slot = .constant then 1 else 0

/-- The coefficient vector of the linear monomial `X_v`. -/
def hpsLinearCoefficient {N : ℕ} (v : Fin N) (slot : QS3Slot N) : ZMod 3 :=
  if slot = .linear v then 1 else 0

/-- The coefficient vector of the product `X_j X_k` for `j ≠ k`, placed at the oriented
quadratic slot; zero when `j = k`. -/
def hpsProductCoefficient {N : ℕ} (j k : Fin N) (slot : QS3Slot N) : ZMod 3 :=
  if h : j < k then
    if slot = .quadratic j k h then 1 else 0
  else if h : k < j then
    if slot = .quadratic k j h then 1 else 0
  else 0

/-- The coefficients of each HPS gadget equation, computed directly from the gate rather than by
extracting them from the polynomial: `X_out − X_j X_k` for an AND gate, `X_out + X_j − 1` for a
NOT gate, `X_out − 1` for the output, `Z_i − X_i` and `X_i − X_i Z_i` for the two equations of
variable `i`. -/
def hpsEquationCoefficient {n : ℕ} (C : Circuit n) (index : GadgetIndex C)
    (slot : QS3Slot (2 * C.m)) : ZMod 3 :=
  match index with
  | .gate t =>
      match C.gate t with
      | .andGate j k =>
          hpsLinearCoefficient (C.xVar (C.gateOut t)) slot -
            hpsProductCoefficient (C.xVar j) (C.xVar k) slot
      | .notGate j =>
          hpsLinearCoefficient (C.xVar (C.gateOut t)) slot +
            hpsLinearCoefficient (C.xVar j) slot - hpsConstantCoefficient slot
  | .output =>
      hpsLinearCoefficient (C.xVar C.output) slot - hpsConstantCoefficient slot
  | .zeq i =>
      hpsLinearCoefficient (C.zVar i) slot - hpsLinearCoefficient (C.xVar i) slot
  | .oneeq i =>
      hpsLinearCoefficient (C.xVar i) slot -
        hpsProductCoefficient (C.xVar i) (C.zVar i) slot

def hpsProductAddressAt (width left right : ℕ) : Option ℕ :=
  if left < right then some (1 + width + left * width + right)
  else if right < left then some (1 + width + right * width + left)
  else none

def hpsProductAddress {N : ℕ} (j k : Fin N) : Option ℕ :=
  hpsProductAddressAt N j.val k.val

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem hpsProductAddressAt_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => hpsProductAddressAt p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encOption encUnary) := by
  have hw := fst encUnary (encPair encUnary encUnary)
  have hpair := snd encUnary (encPair encUnary encUnary)
  have hleft := hpair.fst'
  have hright := hpair.snd'
  have hoffset := unary_add' (const 1) hw
  have hforward := (optionSome encUnary).comp
    (unary_add' (unary_add' hoffset (unary_mul' hleft hw)) hright)
  have hreverse := (optionSome encUnary).comp
    (unary_add' (unary_add' hoffset (unary_mul' hright hw)) hleft)
  have h := ite' (unary_lt' hleft hright) hforward
    (ite' (unary_lt' hright hleft) hreverse (const none))
  apply h.of_enc_eq
  intro p
  simp [hpsProductAddressAt, Function.comp_apply]

/-- Each gadget has one positive term, at most one additional positive term,
and at most one negative term. Store their flat coefficient addresses. -/
def hpsEquationAddresses {n : ℕ} (C : Circuit n) (index : GadgetIndex C) :
    ℕ × Option ℕ × Option ℕ :=
  let linear := fun v : Fin (2 * C.m) => (QS3Slot.linear v).flatOffset
  match index with
  | .gate t =>
    let out := linear (C.xVar (C.gateOut t))
    match C.gate t with
    | .andGate j k => (out, none, hpsProductAddress (C.xVar j) (C.xVar k))
    | .notGate j => (out, some (linear (C.xVar j)), some 0)
  | .output => (linear (C.xVar C.output), none, some 0)
  | .zeq i => (linear (C.zVar i), none, some (linear (C.xVar i)))
  | .oneeq i => (linear (C.xVar i), none, hpsProductAddress (C.xVar i) (C.zVar i))

/-- If multiple terms have the same address, sum their signed contributions. -/
def hpsAddressCoefficient (addresses : ℕ × Option ℕ × Option ℕ) (column : ℕ) :
    ZMod 3 :=
  (if addresses.1 = column then 1 else 0) +
    (if addresses.2.1 = some column then 1 else 0) -
    (if addresses.2.2 = some column then 1 else 0)

theorem hpsSlotOffset_injective (N : ℕ) :
    Function.Injective (QS3Slot.flatOffset (n := N)) := by
  intro a b h
  cases a <;> cases b <;> simp only [QS3Slot.flatOffset, qs3QuadraticOffset] at h
  all_goals try rfl
  all_goals try (exfalso; omega)
  · congr 1
    exact Fin.ext (by omega)
  · rename_i i j hij k l hkl
    have hs : i.val * N + j.val = k.val * N + l.val := by omega
    have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
    rw [Nat.mul_comm i.val N, Nat.mul_comm k.val N] at hs
    have h₁ := congrArg (fun x => x / N) hs
    have h₂ := congrArg (fun x => x % N) hs
    simp only [Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt l.isLt,
      Nat.add_zero] at h₁
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] at h₂
    cases Fin.ext h₁
    cases Fin.ext h₂
    rfl

theorem hpsAddressCoefficient_slot {n : ℕ} (C : Circuit n) (index : GadgetIndex C)
    (slot : QS3Slot (2 * C.m)) :
    hpsAddressCoefficient (hpsEquationAddresses C index) slot.flatOffset =
      hpsEquationCoefficient C index slot := by
  have hpos (a : QS3Slot (2 * C.m)) :
      (if a.flatOffset = slot.flatOffset then (1 : ZMod 3) else 0) =
        if slot = a then 1 else 0 := by
    by_cases h : slot = a
    · subst a
      simp
    · have hn : a.flatOffset ≠ slot.flatOffset :=
        fun he => h ((hpsSlotOffset_injective _ he).symm)
      simp [h, hn]
  have hproduct (j k : Fin (2 * C.m)) :
      (if hpsProductAddress j k = some slot.flatOffset then (1 : ZMod 3) else 0) =
        hpsProductCoefficient j k slot := by
    by_cases hj : j < k
    · have he : qs3QuadraticOffset (2 * C.m) j k = slot.flatOffset ↔
          slot = .quadratic j k hj := by
        change (QS3Slot.quadratic j k hj).flatOffset = slot.flatOffset ↔ _
        exact (hpsSlotOffset_injective _).eq_iff.trans eq_comm
      by_cases hs : slot = .quadratic j k hj
      · simp [hpsProductAddress, hpsProductAddressAt, qs3QuadraticOffset,
          hpsProductCoefficient, hj, hs, QS3Slot.flatOffset]
      · have hn : 1 + 2 * C.m + j.val * (2 * C.m) + k.val ≠ slot.flatOffset :=
          fun h => hs (he.mp h)
        simp [hpsProductAddress, hpsProductAddressAt, hpsProductCoefficient, hj, hs, hn]
    · by_cases hk : k < j
      · have he : qs3QuadraticOffset (2 * C.m) k j = slot.flatOffset ↔
            slot = .quadratic k j hk := by
          change (QS3Slot.quadratic k j hk).flatOffset = slot.flatOffset ↔ _
          exact (hpsSlotOffset_injective _).eq_iff.trans eq_comm
        by_cases hs : slot = .quadratic k j hk
        · simp [hpsProductAddress, hpsProductAddressAt, qs3QuadraticOffset,
            hpsProductCoefficient, hj, hk, hs, QS3Slot.flatOffset]
        · have hn : 1 + 2 * C.m + k.val * (2 * C.m) + j.val ≠ slot.flatOffset :=
            fun h => hs (he.mp h)
          simp [hpsProductAddress, hpsProductAddressAt, hpsProductCoefficient, hj, hk, hs, hn]
      · simp [hpsProductAddress, hpsProductAddressAt, hpsProductCoefficient, hj, hk]
  have hlinear (v : Fin (2 * C.m)) :
      (if (QS3Slot.linear v).flatOffset = slot.flatOffset then (1 : ZMod 3) else 0) =
        hpsLinearCoefficient v slot := hpos (.linear v)
  have hconst : (if 0 = slot.flatOffset then (1 : ZMod 3) else 0) =
      hpsConstantCoefficient slot := hpos .constant
  cases index with
  | gate t =>
    cases h : C.gate t <;>
      simp only [hpsEquationAddresses, hpsAddressCoefficient, hpsEquationCoefficient, h,
        Option.some.injEq, reduceCtorEq, ite_false, hlinear, hproduct, hconst, add_zero]
  | output =>
    simp only [hpsEquationAddresses, hpsAddressCoefficient, hpsEquationCoefficient,
      Option.some.injEq, reduceCtorEq, ite_false, hconst, add_zero]
    exact congrArg (fun a => a - hpsConstantCoefficient slot) (hlinear _)
  | zeq i =>
    simp only [hpsEquationAddresses, hpsAddressCoefficient, hpsEquationCoefficient,
      Option.some.injEq, reduceCtorEq, ite_false, hlinear, add_zero]
    exact congrArg (fun a => a - hpsLinearCoefficient (C.xVar i) slot) (hlinear _)
  | oneeq i =>
    simp only [hpsEquationAddresses, hpsAddressCoefficient, hpsEquationCoefficient,
      reduceCtorEq, ite_false, add_zero]
    exact congrArg₂ (· - ·) (hlinear _) (hproduct _ _)

theorem hpsQuadraticOffset_eq {N : ℕ} {a b i j : Fin N}
    (h : qs3QuadraticOffset N a b = qs3QuadraticOffset N i j) : a = i ∧ b = j := by
  unfold qs3QuadraticOffset at h
  have hs : N * a.val + b.val = N * i.val + j.val := by
    rw [Nat.mul_comm N a.val, Nat.mul_comm N i.val]
    omega
  have hN : 0 < N := Nat.zero_lt_of_lt a.isLt
  have ha := congrArg (fun x => x / N) hs
  have hb := congrArg (fun x => x % N) hs
  simp only [Nat.mul_add_div hN, Nat.div_eq_of_lt b.isLt, Nat.div_eq_of_lt j.isLt,
    Nat.add_zero] at ha
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt j.isLt] at hb
  exact ⟨Fin.ext ha, Fin.ext hb⟩

theorem hpsProductAddress_ne_padding {N : ℕ} (a b i j : Fin N) (hij : ¬ i < j) :
    hpsProductAddress a b ≠ some (qs3QuadraticOffset N i j) := by
  intro he
  unfold hpsProductAddress hpsProductAddressAt at he
  by_cases hab : a.val < b.val
  · rw [ite_eq_left hab] at he
    obtain ⟨rfl, rfl⟩ := hpsQuadraticOffset_eq (Option.some.inj he)
    exact hij hab
  · by_cases hba : b.val < a.val
    · rw [ite_eq_right hab, ite_eq_left hba] at he
      obtain ⟨rfl, rfl⟩ := hpsQuadraticOffset_eq (Option.some.inj he)
      exact hij hba
    · simp [hab, hba] at he

theorem hpsAddressCoefficient_padding {n : ℕ} (C : Circuit n) (index : GadgetIndex C)
    (i j : Fin (2 * C.m)) (hij : ¬ i < j) :
    hpsAddressCoefficient (hpsEquationAddresses C index)
      (qs3QuadraticOffset (2 * C.m) i j) = 0 := by
  have hlinear (v : Fin (2 * C.m)) :
      (QS3Slot.linear v).flatOffset ≠ qs3QuadraticOffset (2 * C.m) i j := by
    have hv := v.isLt
    simp only [QS3Slot.flatOffset, qs3QuadraticOffset]
    omega
  have hzero : 0 ≠ qs3QuadraticOffset (2 * C.m) i j := by
    unfold qs3QuadraticOffset
    omega
  have hprod (a b : Fin (2 * C.m)) := hpsProductAddress_ne_padding a b i j hij
  cases index with
  | gate t =>
    cases h : C.gate t <;>
      simp [hpsAddressCoefficient, hpsEquationAddresses, h, hlinear, hzero, hprod]
  | output => simp [hpsAddressCoefficient, hpsEquationAddresses, hlinear, hzero]
  | zeq v => simp [hpsAddressCoefficient, hpsEquationAddresses, hlinear]
  | oneeq v => simp [hpsAddressCoefficient, hpsEquationAddresses, hlinear, hprod]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem hpsAddressCoefficient_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (ℕ × Option ℕ × Option ℕ) × ℕ => hpsAddressCoefficient p.1 p.2)
      (encPair (encPair encUnary (encPair (encOption encUnary) (encOption encUnary)))
        encUnary) (encZMod 3) := by
  let addressEncoding := encPair encUnary (encPair (encOption encUnary) (encOption encUnary))
  have ha := fst addressEncoding encUnary
  have hc := snd addressEncoding encUnary
  have hsome := (optionSome encUnary).comp hc
  let indicator := fun {f : (ℕ × Option ℕ × Option ℕ) × ℕ → Bool}
      (hf : ComputableInPolyTime f (encPair addressEncoding encUnary) encBool) =>
    ite' hf (const (encOut := encZMod 3) 1) (const 0)
  have h₁ := indicator (decide_eq' ha.fst' hc)
  have h₂ := indicator (decide_eq' ha.snd'.fst' hsome)
  have h₃ := indicator (decide_eq' ha.snd'.snd' hsome)
  have step : ComputableInPolyTime (fun p : ZMod 3 × ZMod 3 × ZMod 3 => p.1 + p.2.1 - p.2.2)
      (encPair (encZMod 3) (encPair (encZMod 3) (encZMod 3))) (encZMod 3) :=
    of_finite _
  apply (step.comp (h₁.prod (h₂.prod h₃))).of_enc_eq
  intro p
  simp [hpsAddressCoefficient, Function.comp_apply]

/-- Every emitted semantic slot has exactly the coefficient of its HPS equation. -/
theorem hpsEquationCoefficient_eq {n : ℕ} (C : Circuit n) (index : GadgetIndex C)
    (slot : QS3Slot (2 * C.m)) :
    hpsEquationCoefficient C index slot = (C.gadgetEq (p := 3) index).poly.coeff slot.exponent := by
  have hlinear (v : Fin (2 * C.m)) :
      (X v : MvPolynomial (Fin (2 * C.m)) (ZMod 3)).coeff slot.exponent =
        hpsLinearCoefficient v slot := by
    rw [coeff_X]
    have heq : Finsupp.single v 1 = slot.exponent ↔ slot = .linear v := by
      change (QS3Slot.linear v).exponent = slot.exponent ↔ slot = .linear v
      rw [QS3Slot.exponent_injective.eq_iff]
      exact eq_comm
    simp only [hpsLinearCoefficient, heq]
  have hconstant : (1 : MvPolynomial (Fin (2 * C.m)) (ZMod 3)).coeff slot.exponent =
      hpsConstantCoefficient slot := by
    rw [coeff_one]
    have heq : 0 = slot.exponent ↔ slot = .constant := by
      change (QS3Slot.constant : QS3Slot (2 * C.m)).exponent = slot.exponent ↔
        slot = .constant
      rw [QS3Slot.exponent_injective.eq_iff]
      exact eq_comm
    simp only [hpsConstantCoefficient, heq]
  have hproduct (j k : Fin (2 * C.m)) (hne : j ≠ k) :
      (X j * X k : MvPolynomial (Fin (2 * C.m)) (ZMod 3)).coeff slot.exponent =
        hpsProductCoefficient j k slot := by
    rw [X, X, monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases hjk : j < k
    · have heq : Finsupp.single j 1 + Finsupp.single k 1 = slot.exponent ↔
          slot = .quadratic j k hjk := by
        change (QS3Slot.quadratic j k hjk).exponent = slot.exponent ↔
          slot = .quadratic j k hjk
        rw [QS3Slot.exponent_injective.eq_iff]
        exact eq_comm
      simp only [hpsProductCoefficient, hjk, dite_true, heq]
    · have hkj : k < j := by omega
      rw [add_comm]
      have heq : Finsupp.single k 1 + Finsupp.single j 1 = slot.exponent ↔
          slot = .quadratic k j hkj := by
        change (QS3Slot.quadratic k j hkj).exponent = slot.exponent ↔
          slot = .quadratic k j hkj
        rw [QS3Slot.exponent_injective.eq_iff]
        exact eq_comm
      simp only [hpsProductCoefficient, hjk, dite_false, hkj, dite_true, heq]
  cases index with
  | gate t =>
    cases hg : C.gate t with
    | andGate j k =>
      have hne : C.xVar j ≠ C.xVar k := fun h => C.andDistinct t j k hg (C.xVar_injective h)
      rw [hpsEquationCoefficient, hg, Circuit.gadgetEq, C.gateEq_poly_andGate t j k hg,
        AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      rw [hlinear, hproduct _ _ hne]
    | notGate j =>
      rw [hpsEquationCoefficient, hg, Circuit.gadgetEq, C.gateEq_poly_notGate t j hg,
        AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
        Finsupp.add_apply, hlinear, hlinear, hconstant]
  | output =>
    simp only [hpsEquationCoefficient, Circuit.gadgetEq, Circuit.outputEq,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hlinear, hconstant]
  | zeq i =>
    simp only [hpsEquationCoefficient, Circuit.gadgetEq, Circuit.zEq,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hlinear]
  | oneeq i =>
    simp only [hpsEquationCoefficient, Circuit.gadgetEq, Circuit.oneEq,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hlinear, hproduct _ _ (C.xVar_ne_zVar i i)]

/-- Emit one gadget row with explicit zero diagonal and lower-grid padding. -/
def hpsCircuitRow {n : ℕ} (C : Circuit n) (e : Fin C.numEqs) : List (ZMod 3) :=
  let coefficient := hpsEquationCoefficient C (C.gadgetIndexEquiv.symm e)
  [coefficient .constant] ++
    ((List.finRange (2 * C.m)).map fun i => coefficient (.linear i)) ++
    ((List.finRange (2 * C.m)).flatMap fun i =>
      (List.finRange (2 * C.m)).map fun j =>
        if h : i < j then coefficient (.quadratic i j h) else 0)

theorem hpsCircuitRow_eq {n : ℕ} (C : Circuit n) (e : Fin C.numEqs) :
    hpsCircuitRow C e =
      ((QS3Table.ofQSystem (C.toQSystem (p := 3))).equations e).toFlatCoefficients := by
  simp only [hpsCircuitRow, QS3CoefficientRow.toFlatCoefficients, QS3Table.ofQSystem,
    QS3CoefficientRow.ofQuadEq, Circuit.toQSystem, hpsEquationCoefficient_eq, List.append_assoc]

/-- Emit rows in gadget order. -/
def hpsDenseCoefficients {n : ℕ} (C : Circuit n) : List (ZMod 3) :=
  (List.finRange C.numEqs).flatMap (hpsCircuitRow C)

/-- The emitted ordered list is exactly the HPS system's coefficient list. -/
theorem hpsDenseCoefficients_eq {n : ℕ} (C : Circuit n) :
    hpsDenseCoefficients C =
      (QS3Table.ofQSystem (C.toQSystem (p := 3))).toFlatCoefficients := by
  exact List.flatMap_congr (fun e _ => hpsCircuitRow_eq C e)

/-- The concrete dense emitter satisfies every canonical table invariant. -/
def hpsTable {n : ℕ} (C : Circuit n) : CoefficientTable where
  numVars := 2 * C.m
  numEqs := C.numEqs
  coefficients := hpsDenseCoefficients C
  coefficient_count := by
    rw [hpsDenseCoefficients_eq]
    exact QS3Table.toFlatCoefficients_length _
  padding_zero := by
    rw [hpsDenseCoefficients_eq]
    exact QS3Table.toFlatCoefficients_padding_zero _
  nonconstant_rows := by
    rw [hpsDenseCoefficients_eq]
    exact QS3Table.toFlatCoefficients_nonconstant_rows _

/-- Complete unary headers and two-bit coefficient payload for the circuit gadget. -/
def hpsEncodeCircuit {n : ℕ} (C : Circuit n) : List Bool :=
  encodeTable (hpsTable C)

theorem hpsEncodeCircuit_length {n : ℕ} (C : Circuit n) :
    (hpsEncodeCircuit C).length =
      2 * C.m + C.numEqs + 2 + 2 * (C.numEqs * qs3RowWidth (2 * C.m)) := by
  have h := encodeTable_length (hpsTable C)
  change (hpsEncodeCircuit C).length =
    2 * C.m + 1 + (C.numEqs + 1) + 2 * (C.numEqs * qs3RowWidth (2 * C.m)) at h
  omega

theorem hpsCoeffBits_length (a : ZMod 3) : (coeffBits a).length = 2 := by
  unfold coeffBits
  split_ifs <;> rfl

theorem hpsCoeffsBits_eq_flatMap (xs : List (ZMod 3)) :
    coeffsBits xs = xs.flatMap coeffBits := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [coeffsBits, ih]

/-- The serialized table starts with both unary dimensions, including their
false delimiters. -/
theorem encodeTable_header_profile (t : CoefficientTable) (k : ℕ)
    (hk : k ≤ t.numVars + t.numEqs + 1) :
    (encodeTable t).getD k false =
      if k < t.numVars then true
      else if k = t.numVars then false
      else if k < t.numVars + t.numEqs + 1 then true else false := by
  have hunary (n i : ℕ) (hi : i ≤ n) :
      (unaryBits n).getD i false = if i < n then true else false := by
    unfold unaryBits
    by_cases hit : i < n
    · rw [List.getD_append (List.replicate n true) [false] false i
        (by simpa using hit)]
      rw [List.getD_replicate true hit]
      simp [hit]
    · have hieq : i = n := by omega
      rw [hieq]
      rw [List.getD_append_right (List.replicate n true) [false]
        false n (by simp)]
      simp
  change ((unaryBits t.numVars ++ unaryBits t.numEqs) ++
    coeffsBits t.coefficients).getD k false = _
  have hprefix : k < (unaryBits t.numVars ++ unaryBits t.numEqs).length := by
    simp [unaryBits]
    omega
  rw [List.getD_append _ _ _ _ hprefix]
  by_cases hfirst : k < t.numVars+1
  · rw [List.getD_append _ _ _ _ (by simp [unaryBits]; omega)]
    have hkN : k ≤ t.numVars := by omega
    rw [hunary t.numVars k hkN]
    by_cases hlt : k<t.numVars
    · simp [hlt]
    · have heq : k=t.numVars := by omega
      simp [heq]
  · have hfirstLen : t.numVars+1 ≤ k := by omega
    rw [List.getD_append_right (unaryBits t.numVars) (unaryBits t.numEqs)
      false k (by simp [unaryBits]; omega)]
    have hlen : (unaryBits t.numVars).length = t.numVars+1 := by simp [unaryBits]
    rw [hlen]
    have hj : k-(t.numVars+1) ≤ t.numEqs := by omega
    rw [hunary t.numEqs (k-(t.numVars+1)) hj]
    have hlt : ¬ k<t.numVars := by omega
    have heq : k≠t.numVars := by omega
    have hsecond : k-(t.numVars+1)<t.numEqs ↔ k<t.numVars+t.numEqs+1 := by omega
    simp [hlt,heq,hsecond]

/-- A payload bit after the two unary headers reads the corresponding bit of
the selected coefficient symbol. -/
theorem encodeTable_payloadBit (t : CoefficientTable) (cell : ℕ)
    (side : Fin 2) (hcell : cell < t.coefficients.length) :
    (encodeTable t).getD
        ((unaryBits t.numVars ++ unaryBits t.numEqs).length + (2*cell + side.val)) false =
      (coeffBits (t.coefficients.getD cell 0)).getD side.val false := by
  have hprefix : (unaryBits t.numVars ++ unaryBits t.numEqs).length ≤
      (unaryBits t.numVars ++ unaryBits t.numEqs).length + (2*cell + side.val) :=
    Nat.le_add_right _ _
  have hget :
      ((unaryBits t.numVars ++ unaryBits t.numEqs) ++ coeffsBits t.coefficients).getD
          ((unaryBits t.numVars ++ unaryBits t.numEqs).length + (2*cell + side.val)) false =
        (coeffsBits t.coefficients).getD (2*cell + side.val) false := by
    unfold List.getD
    rw [List.getElem?_append_right hprefix]
    simp
  rw [encodeTable, hget, hpsCoeffsBits_eq_flatMap, Nat.mul_comm 2 cell]
  have hsegment := QS3CoefficientRow.getD_flatMap_uniformSegments
    t.coefficients coeffBits 2 false
    (by intro a ha; exact hpsCoeffBits_length a)
    cell side.val hcell side.isLt
  rw [List.getD_eq_getElem t.coefficients 0 hcell]
  exact hsegment

/-- One payload bit of the serialized table is the corresponding bit of its
dense coefficient. The two header blocks are skipped by their unary
lengths, and each coefficient occupies one fixed two-bit segment. -/
theorem hpsEncodeCircuit_payloadBit {n : ℕ} (C : Circuit n)
    (e : Fin C.numEqs) (cell : Fin (qs3RowWidth (2 * C.m))) (side : Fin 2) :
    (hpsEncodeCircuit C).getD
        ((unaryBits (2 * C.m) ++ unaryBits C.numEqs).length +
          (2 * (e.val * qs3RowWidth (2 * C.m) + cell.val) + side.val)) false =
      (coeffBits ((hpsDenseCoefficients C).getD
        (e.val * qs3RowWidth (2 * C.m) + cell.val) 0)).getD side.val false := by
  have hstepBase : e.val * qs3RowWidth (2 * C.m) + cell.val <
      e.val * qs3RowWidth (2 * C.m) + qs3RowWidth (2 * C.m) :=
    Nat.add_lt_add_left cell.isLt _
  have hmul : (e.val + 1) * qs3RowWidth (2 * C.m) =
      e.val * qs3RowWidth (2 * C.m) + qs3RowWidth (2 * C.m) := by
    rw [Nat.succ_mul]
  have hstep := hstepBase.trans_eq hmul.symm
  have hle : (e.val + 1) * qs3RowWidth (2 * C.m) ≤
      C.numEqs * qs3RowWidth (2 * C.m) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt e.isLt)
  have hcellrow : e.val * qs3RowWidth (2 * C.m) + cell.val <
      C.numEqs * qs3RowWidth (2 * C.m) :=
    Nat.lt_of_lt_of_le hstep hle
  have htable : (hpsTable C).coefficients.length =
      C.numEqs * qs3RowWidth (2 * C.m) := by
    exact (hpsTable C).coefficient_count
  have hcell' : e.val * qs3RowWidth (2 * C.m) + cell.val <
      (hpsTable C).coefficients.length := by
    rw [htable]
    exact hcellrow
  have hpayload := encodeTable_payloadBit (hpsTable C)
    (e.val * qs3RowWidth (2 * C.m) + cell.val) side hcell'
  simpa [hpsEncodeCircuit, hpsTable] using hpayload

/-- The flattened HPS emitter reads a payload bit from the matching
mathematical equation row in the exact gadget order. -/
theorem hpsEncodeCircuit_payloadBit_row {n : ℕ} (C : Circuit n)
    (e : Fin C.numEqs) (cell : Fin (qs3RowWidth (2 * C.m))) (side : Fin 2) :
    (hpsEncodeCircuit C).getD
        ((unaryBits (2 * C.m) ++ unaryBits C.numEqs).length +
          (2 * (e.val * qs3RowWidth (2 * C.m) + cell.val) + side.val)) false =
      (coeffBits
        (List.getD (QS3CoefficientRow.toFlatCoefficients
          ((QS3Table.ofQSystem (C.toQSystem (p := 3))).equations e))
          cell.val 0)).getD side.val false := by
  rw [hpsEncodeCircuit_payloadBit]
  rw [hpsDenseCoefficients_eq]
  exact congrArg (fun c => (coeffBits c).getD side.val false)
    (QS3Table.toFlatCoefficients_getD_rowOffset
      (QS3Table.ofQSystem (C.toQSystem (p := 3))) e cell.val cell.isLt)

/-- Every emitted row reconstructs precisely its source HPS equation. -/
theorem hpsTable_poly {n : ℕ} (C : Circuit n) (e : Fin C.numEqs) :
    ((hpsTable C).toQSystem.eqs e).poly = ((C.toQSystem (p := 3)).eqs e).poly := by
  have href := (QS3Table.toCoefficientTable_toQSystem_poly
    (QS3Table.ofQSystem (C.toQSystem (p := 3))) e).trans
    (QS3Table.ofQSystem_toQSystem _ e)
  simp only [hpsTable, QS3Table.toCoefficientTable, CoefficientTable.toQSystem,
    CoefficientTable.row, QS3CoefficientRow.toQuadEq, QS3CoefficientRow.toPolynomial] at href ⊢
  rw [hpsDenseCoefficients_eq]
  exact href

/-- The emitted word represents exactly the common-root problem of the HPS system. -/
theorem hpsEncodeCircuit_mem_iff {n : ℕ} (C : Circuit n) :
    hpsEncodeCircuit C ∈ encodedQS3Language ↔
      ∃ a, (C.toQSystem (p := 3)).fullySat a := by
  constructor
  · rintro ⟨table, hdecode, a, hsat⟩
    rw [hpsEncodeCircuit, decodeTable_encodeTable] at hdecode
    cases Option.some.inj hdecode
    refine ⟨a, ?_⟩
    intro e
    change MvPolynomial.eval a ((C.toQSystem (p := 3)).eqs e).poly = 0
    rw [← hpsTable_poly C e]
    exact hsat e
  · rintro ⟨a, hsat⟩
    refine ⟨hpsTable C, decodeTable_encodeTable _, a, ?_⟩
    intro e
    change MvPolynomial.eval a ((hpsTable C).toQSystem.eqs e).poly = 0
    rw [hpsTable_poly C e]
    exact hsat e

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem coeffsBits_computableInPolyTime :
    ComputableInPolyTime coeffsBits (encList (encZMod 3)) encBits := by
  have hcoeff : ComputableInPolyTime (fun p : List (ZMod 3) × ZMod 3 => coeffBits p.2)
      (encPair (encList (encZMod 3)) (encZMod 3)) encBits :=
    (of_finite coeffBits).comp (snd (encList (encZMod 3)) (encZMod 3))
  have h := flatMapToBitsWithInput (f := fun _ a => coeffBits a) id' hcoeff
  exact h.of_enc_eq fun xs => congrArg encBits (hpsCoeffsBits_eq_flatMap xs)

/-- The writer shares the decoder's unary headers and two-bit coefficient format. -/
def encodeQS3Fields (fields : QS3Fields) : List Bool :=
  unaryBits fields.1 ++ unaryBits fields.2.1 ++ coeffsBits fields.2.2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodeQS3Fields_computableInPolyTime :
    ComputableInPolyTime encodeQS3Fields encQS3Fields encBits := by
  have hunary : ComputableInPolyTime unaryBits encUnary encBits :=
    bitsAppend (bitsReplicate true) (const [false])
  let tail := encPair encUnary (encList (encZMod 3))
  have htail := snd encUnary tail
  have hn := hunary.comp (fst encUnary tail)
  have hs := hunary.comp htail.fst'
  have hp := coeffsBits_computableInPolyTime.comp htail.snd'
  have h := bitsAppend (bitsAppend hn hs) hp
  exact h.of_enc_eq fun _ => rfl

/-- Emit a dense QS₃ table from dimensions and a coefficient function on row and column indices. -/
def encodeQS3Rows {α : Type} (variableCount equations : α → ℕ)
    (coefficient : α → ℕ → ℕ → ZMod 3) (x : α) : List Bool :=
  encodeQS3Fields (variableCount x, equations x,
    (List.range (equations x)).flatMap fun row =>
      (List.range (qs3RowWidth (variableCount x))).map (coefficient x row))

/-- Decode a flat column into a gadget coefficient, including all padding cases. -/
def hpsCircuitCoefficient {n : ℕ} (C : Circuit n) (e : Fin C.numEqs) (column : ℕ) :
    ZMod 3 :=
  let addresses := hpsEquationAddresses C (C.gadgetIndexEquiv.symm e)
  let coefficient := fun slot : QS3Slot (2 * C.m) =>
    hpsAddressCoefficient addresses slot.flatOffset
  let N := 2 * C.m
  if h0 : column = 0 then coefficient .constant
  else if hl : column < 1 + N then coefficient (.linear ⟨column - 1, by omega⟩)
  else if hg : column < qs3RowWidth N then
    let grid := column - (1 + N)
    have hgrid : grid < N * N := by unfold qs3RowWidth at hg; omega
    have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hgrid
    let i : Fin N := ⟨grid / N, (Nat.div_lt_iff_lt_mul hN).mpr hgrid⟩
    let j : Fin N := ⟨grid % N, Nat.mod_lt _ hN⟩
    if h : i < j then coefficient (.quadratic i j h) else 0
  else 0

theorem hpsCircuitCoefficient_eq {n : ℕ} (C : Circuit n) (e : Fin C.numEqs) (column : ℕ) :
    hpsCircuitCoefficient C e column = (hpsCircuitRow C e).getD column 0 := by
  rw [hpsCircuitRow_eq]
  simp only [hpsCircuitCoefficient, hpsAddressCoefficient_slot]
  split
  · rename_i h
    subst column
    rw [QS3CoefficientRow.toFlatCoefficients_getD_constant]
    exact hpsEquationCoefficient_eq _ _ _
  split
  · rename_i h0 hl
    let i : Fin (2 * C.m) := ⟨column - 1, by omega⟩
    conv_rhs =>
      rw [show column = 1 + i.val by dsimp [i]; omega,
        QS3CoefficientRow.toFlatCoefficients_getD_linear]
    exact hpsEquationCoefficient_eq _ _ _
  split
  · rename_i h0 hl hg
    let N := 2 * C.m
    let grid := column - (1 + N)
    have hgrid : grid < N * N := by
      unfold qs3RowWidth at hg
      dsimp [grid, N]
      omega
    have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hgrid
    let i : Fin N := ⟨grid / N, (Nat.div_lt_iff_lt_mul hN).mpr hgrid⟩
    let j : Fin N := ⟨grid % N, Nat.mod_lt _ hN⟩
    have hoffset : qs3QuadraticOffset N i j = column := by
      unfold qs3QuadraticOffset
      have he := Nat.div_add_mod grid N
      dsimp [i, j]
      rw [Nat.mul_comm (grid / N) N]
      dsimp [grid, N] at *
      omega
    conv_rhs => rw [← hoffset, QS3CoefficientRow.toFlatCoefficients_getD_quadratic]
    change (if h : i < j then hpsEquationCoefficient C (C.gadgetIndexEquiv.symm e)
      (.quadratic i j h) else 0) = _
    split
    · exact hpsEquationCoefficient_eq _ _ _
    · rfl
  · rename_i hg
    symm
    apply List.getD_eq_default
    rw [QS3CoefficientRow.toFlatCoefficients_length]
    exact Nat.le_of_not_gt hg

theorem hpsAddressCoefficient_column {n : ℕ} (C : Circuit n) (e : Fin C.numEqs)
    (column : ℕ) (hc : column < qs3RowWidth (2 * C.m)) :
    hpsAddressCoefficient (hpsEquationAddresses C (C.gadgetIndexEquiv.symm e)) column =
      (hpsCircuitRow C e).getD column 0 := by
  rw [← hpsCircuitCoefficient_eq]
  simp only [hpsCircuitCoefficient, dite_eq_left hc]
  split
  · rename_i h
    rw [h]
    rfl
  split
  · rename_i h0 hl
    have he : 1 + (column - 1) = column := by omega
    simp only [QS3Slot.flatOffset, he]
  · rename_i h0 hl
    let N := 2 * C.m
    let grid := column - (1 + N)
    have hgrid : grid < N * N := by
      unfold qs3RowWidth at hc
      dsimp [grid, N]
      omega
    have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hgrid
    let i : Fin N := ⟨grid / N, (Nat.div_lt_iff_lt_mul hN).mpr hgrid⟩
    let j : Fin N := ⟨grid % N, Nat.mod_lt _ hN⟩
    have hoffset : qs3QuadraticOffset N i j = column := by
      unfold qs3QuadraticOffset
      have he := Nat.div_add_mod grid N
      dsimp [i, j]
      rw [Nat.mul_comm (grid / N) N]
      dsimp [grid, N] at *
      omega
    change _ = if h : i < j then
      hpsAddressCoefficient (hpsEquationAddresses C (C.gadgetIndexEquiv.symm e))
        (QS3Slot.quadratic i j h).flatOffset else 0
    split
    · simp only [QS3Slot.flatOffset, hoffset]
    · rename_i hij
      rw [← hoffset]
      exact hpsAddressCoefficient_padding C _ i j hij

/-- The coefficient at an indexed row and column, with zero outside the table. -/
def hpsRowCoefficient {n : ℕ} (C : Circuit n) (row column : ℕ) : ZMod 3 :=
  if h : row < C.numEqs then hpsCircuitCoefficient C ⟨row, h⟩ column else 0

theorem encodeQS3Rows_circuit_eq {n : ℕ} (C : Circuit n) :
    encodeQS3Rows (fun D : Circuit n => 2 * D.m) Circuit.numEqs hpsRowCoefficient C =
      hpsEncodeCircuit C := by
  unfold encodeQS3Rows encodeQS3Fields hpsEncodeCircuit encodeTable
  change unaryBits (2 * C.m) ++ unaryBits C.numEqs ++ coeffsBits _ = _
  rw [show (hpsTable C).coefficients =
      (QS3Table.ofQSystem (C.toQSystem (p := 3))).toFlatCoefficients from hpsDenseCoefficients_eq C]
  change unaryBits (2 * C.m) ++ unaryBits C.numEqs ++ coeffsBits _ =
    unaryBits (2 * C.m) ++ unaryBits C.numEqs ++ coeffsBits _
  congr 1
  congr 1
  unfold QS3Table.toFlatCoefficients
  have hrange : (List.finRange C.numEqs).map Fin.val = List.range C.numEqs := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  change (List.range C.numEqs).flatMap _ = _
  rw [← hrange]
  simp only [List.flatMap_map]
  apply List.flatMap_congr
  intro e _
  rw [show hpsRowCoefficient C e.val =
      (fun column => (((QS3Table.ofQSystem
        (C.toQSystem (p := 3))).equations e).toFlatCoefficients).getD column 0) by
    funext column
    simp only [hpsRowCoefficient, dite_eq_left e.isLt, hpsCircuitCoefficient_eq, hpsCircuitRow_eq]]
  unfold qs3RowWidth
  rw [← QS3CoefficientRow.toFlatCoefficients_length, List.map_getD_range]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem encodeQS3Rows_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {variableCount equations : α → ℕ} {coefficient : α → ℕ → ℕ → ZMod 3}
    (hv : ComputableInPolyTime variableCount enc encUnary)
    (he : ComputableInPolyTime equations enc encUnary)
    (hc : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => coefficient p.1.1 p.1.2 p.2)
      (encPair (encPair enc encUnary) encUnary) (encZMod 3)) :
    ComputableInPolyTime (encodeQS3Rows variableCount equations coefficient) enc encBits := by
  have hw := qs3RowWidth_computableInPolyTime.comp (hv.comp (fst enc encUnary))
  have hrow := mapWithInput (f := fun p column => coefficient p.1 p.2 column)
    (unary_range' hw) hc
  have hp := flatMapWithInput
    (f := fun x row => (List.range (qs3RowWidth (variableCount x))).map (coefficient x row))
    (unary_range' he) hrow
  have h := encodeQS3Fields_computableInPolyTime.comp (hv.prod (he.prod hp))
  exact h.of_enc_eq fun _ => rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem hpsEncodeCircuit_computableInPolyTime {n : ℕ} {enc : Circuit n ↪ List Bool}
    (hv : ComputableInPolyTime (fun C : Circuit n => 2 * C.m) enc encUnary)
    (he : ComputableInPolyTime Circuit.numEqs enc encUnary)
    (hc : ComputableInPolyTime
      (fun p : (Circuit n × ℕ) × ℕ => hpsRowCoefficient p.1.1 p.1.2 p.2)
      (encPair (encPair enc encUnary) encUnary) (encZMod 3)) :
    ComputableInPolyTime hpsEncodeCircuit enc encBits :=
  (encodeQS3Rows_computableInPolyTime hv he hc).of_enc_eq fun C =>
    congrArg encBits (encodeQS3Rows_circuit_eq C).symm

/-- Canonical unsatisfiable output for malformed source words. -/
abbrev rejectingTable : CoefficientTable where
  numVars := 1
  numEqs := 2
  coefficients := [0, 1, 0, 2, 1, 0]
  coefficient_count := by decide
  padding_zero := by decide
  nonconstant_rows := by decide

theorem rejectingTable_not_fullySat
    (a : Fin rejectingTable.numVars → ZMod 3) :
    ¬ rejectingTable.toQSystem.fullySat a := by
  intro hsat
  have hrow (e : Fin 2) :
      MvPolynomial.eval a (rejectingTable.row e).toPolynomial =
        if e.val = 0 then a 0 else 2 + a 0 := by
    rw [← qs3EvalRow_eq_eval rejectingTable a e]
    fin_cases e <;>
      simp [rejectingTable, qs3EvalRow, qs3EvalLinearTerm, qs3LinearCoeff, qs3EvalQuadraticLine,
        qs3EvalQuadraticTerm, qs3QuadraticCoeff, qs3Get, qs3RowWidth]
  have hzero := hsat (0 : Fin 2)
  have hone := hsat (1 : Fin 2)
  change MvPolynomial.eval a (rejectingTable.row 0).toPolynomial = 0 at hzero
  change MvPolynomial.eval a (rejectingTable.row 1).toPolynomial = 0 at hone
  rw [hrow] at hzero
  simp only [Fin.val_zero, ite_true] at hzero
  rw [hrow] at hone
  simp only [Fin.val_one, Nat.one_ne_zero, ite_false, hzero, add_zero] at hone
  exact (by decide : (2 : ZMod 3) ≠ 0) hone

/-- The bit encoding of `rejectingTable`, the output on malformed source words. -/
def rejectingEncoding : List Bool := encodeTable rejectingTable

theorem rejectingEncoding_not_mem :
    rejectingEncoding ∉ encodedQS3Language := by
  rintro ⟨table, hdecode, a, hsat⟩
  rw [rejectingEncoding, decodeTable_encodeTable] at hdecode
  cases Option.some.inj hdecode
  exact rejectingTable_not_fullySat a hsat

/-- Canonical satisfiable output for the valid empty source formula. -/
abbrev emptyFormulaTable : CoefficientTable where
  numVars := 0
  numEqs := 0
  coefficients := []
  coefficient_count := by decide
  padding_zero := by decide
  nonconstant_rows := by decide

/-- The bit encoding of `emptyFormulaTable`, the output on the empty CNF. -/
def emptyFormulaEncoding : List Bool := encodeTable emptyFormulaTable

theorem emptyFormulaEncoding_mem :
    emptyFormulaEncoding ∈ encodedQS3Language := by
  refine ⟨emptyFormulaTable, decodeTable_encodeTable _, fun i => Fin.elim0 i, ?_⟩
  intro e
  exact Fin.elim0 e

end PCP.HPS.QuadEq.EncodedReduction
