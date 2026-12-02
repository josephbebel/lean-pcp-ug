import PCP.BGHSV05.Theorem25.FrontierVerifyWord
import PCP.BGHSV05.Theorem25.FrontierSourcePrefix
import PCP.BGHSV05.Theorem25.HatTransport
import PCP.BGHSV05.Theorem25.ConstantSoundness
import PCP.BGHSV05.Theorem25.VerifierPadding
import PCP.BGHSV05.CSP.FrontierGuarded

/-! The normalized source verifier as a guarded algebraic CSP. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

/-- Put a fixed Boolean word machine into the guarded algebraic CSP, keeping its
length-dependent clock explicit in the dimension condition. -/
theorem exists_guardedWordCSP {V : List Bool → Bool} {budget : ℕ → ℕ} {S : List Bool → ℕ}
    (hV : ComputableInO V encBits encBool (fun w => budget w.length) S) :
    ∃ d cBits cW : ℕ, 0 < cBits ∧ 0 < cW ∧
      ∀ (K u : ℕ) (hK : K < 2 ^ u), 2 * K + 3 + d * (budget K + 1) ≤ 2 * 2 ^ u →
        ∃ P : UniAlgCSP u 18,
          (∀ w : Fin K → Bool, V (List.ofFn w) = true ↔ P.Accepts' K hK.le w) ∧
          P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽 ∧
          Module.finrank P.𝔹 P.𝔽 ≤ u + cW * (Nat.log 2 (u + 1) + 1) ∧
          (∀ i : Fin 18, P.slope i ≠ 0) ∧
          (∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
            ∃ z, P.inputConsistency K hK.le z (fun x => A.eval x)) ∧
          (∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
            (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) := by
  obtain ⟨d, ⟨k, State, hState, tm, htm⟩, _⟩ := hV
  let _ : Finite State := hState
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨cBits, cW, hb, hw, hCSP⟩ := exists_frontierGuardedUniAlgCSP tm
  refine ⟨d, cBits, cW, hb, hw, ?_⟩
  intro K u hK hbudget
  have hrun (w : Fin K → Bool) :=
    (htm (List.ofFn w)).runFrom_of_le
      (show d * (budget (List.ofFn w).length + 1) ≤ d * (budget K + 1) by simp)
  obtain ⟨P, hP, hslack, hwidth, hslopes, hinput, hdegree⟩ :=
    hCSP K u (d * (budget K + 1)) hK hbudget (fun w => (hrun w).1)
  refine ⟨P, fun w => ?_, hslack, hwidth, hslopes, hinput, hdegree⟩
  rw [← hP w]
  have hout := (hrun w).2
  simp only [encBits_apply] at hout
  rw [hout]
  cases V (List.ofFn w) <;> simp [encBool_apply]

/-- The normalized word verifier has a guarded univariate algebraic CSP with the
width and degree bounds of the native machine arithmetization. -/
theorem FrontierBinaryPairLanguageInNTIME.exists_wordVerifierCSP
    (L : FrontierBinaryPairLanguageInNTIME) :
    ∃ (V : List Bool → Bool) (c d cBits cW : ℕ), 0 < c ∧ 0 < cBits ∧ 0 < cW ∧
      (∀ (x : List Bool) (K T : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1),
        c * L.time (x.length + K) + c ≤ T →
        (L.language K x y ↔ ∃ z : Fin T → Bool,
          V (bghsv2Frame (x ++ List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))) ++
            List.ofFn z) = true)) ∧
      ∀ (K u : ℕ) (hK : K < 2 ^ u), 2 * K + 3 + d * (K + 1) ≤ 2 * 2 ^ u →
        ∃ P : UniAlgCSP u 18,
          (∀ w : Fin K → Bool, V (List.ofFn w) = true ↔ P.Accepts' K hK.le w) ∧
          P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽 ∧
          Module.finrank P.𝔹 P.𝔽 ≤ u + cW * (Nat.log 2 (u + 1) + 1) ∧
          (∀ i : Fin 18, P.slope i ≠ 0) ∧
          (∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
            ∃ z, P.inputConsistency K hK.le z (fun x => A.eval x)) ∧
          (∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
            (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) := by
  obtain ⟨V, c, hc, hV, hcorrect⟩ := L.exists_wordVerifier
  obtain ⟨d, cBits, cW, hb, hw, hCSP⟩ := exists_guardedWordCSP (budget := id) hV
  exact ⟨V, c, d, cBits, cW, hc, hb, hw, hcorrect, hCSP⟩

/-- Arithmetize the native prefix and verifier on the paper's original hat input. -/
theorem exists_frontierHatMachineCSP {V : List Bool → Bool} (hEmpty : V [] = false)
    (hV : ComputableInO V encBits encBool List.length List.length) :
    ∃ degree d cBits cW : ℕ, 0 < cBits ∧ 0 < cW ∧
      ∀ (t u : ℕ) (hK : 4 * t < 2 ^ u),
        2 * (4 * t) + 3 + d * ((4 * t + 1) * (Nat.log 2 (4 * t + 1) + 1) ^ degree + 1) ≤ 2 * 2 ^ u →
        ∃ P : UniAlgCSP u 18,
          (∀ w : Fin (4 * t) → Bool,
            bghsv2HatMachine
              (fun msg T _ y => T ≤ t ∧
                V (sourceEmitExplicit (bghsv2SimEncode T (bghsv2Frame msg ++ List.ofFn y))) = true)
              [] (400 * t) (4 * t) w ↔ P.Accepts' (4 * t) hK.le w) ∧
          P.h + cBits + 9 ≤ Module.finrank P.𝔹 P.𝔽 ∧
          Module.finrank P.𝔹 P.𝔽 ≤ u + cW * (Nat.log 2 (u + 1) + 1) ∧
          (∀ i : Fin 18, P.slope i ≠ 0) ∧
          (∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h → P.SatisfiesConstraint A →
            ∃ z, P.inputConsistency (4 * t) hK.le z (fun x => A.eval x)) ∧
          (∀ A : Polynomial P.𝔽, A.natDegree ≤ 2 ^ P.h →
            (P.constraintPolynomial A).natDegree ≤ 2 ^ (P.h + cBits + 6)) := by
  obtain ⟨degree, hp⟩ := computableInO_frontierSourcePrefix_quasilinear
  have h := hV.comp_linear hp
  obtain ⟨d, cBits, cW, hb, hw, hCSP⟩ := exists_guardedWordCSP
    (budget := fun n => (n + 1) * (Nat.log 2 (n + 1) + 1) ^ degree) h
  refine ⟨degree, d, cBits, cW, hb, hw, fun t u hK hbudget => ?_⟩
  obtain ⟨P, hP, hslack, hwidth, hslopes, hinput, hdegree⟩ := hCSP (4 * t) u hK hbudget
  exact ⟨P, fun w => (frontierSourcePrefix_accept_iff_hatMachine hEmpty t w).symm.trans (hP w),
    hslack, hwidth, hslopes, hinput, hdegree⟩

/-- A single CSP family handles all hat input widths within the time window. -/
theorem exists_frontierHatUniAlgCSP {V : List Bool → Bool} (hEmpty : V [] = false)
    (hV : ComputableInO V encBits encBool List.length List.length) :
    ∃ (arity : ℕ) (R : (u : ℕ) → UniAlgCSP u arity) (cBits degree d : ℕ),
      (∀ (t u : ℕ) (w : Fin (4 * t) → Bool) (hK : 4 * t < 2 ^ u),
        2 * (4 * t) + 3 + d * ((4 * t + 1) * (Nat.log 2 (4 * t + 1) + 1) ^ degree + 1) ≤ 2 * 2 ^ u →
        (bghsv2HatMachine
          (fun msg T _ y => T ≤ t ∧
            V (sourceEmitExplicit (bghsv2SimEncode T (bghsv2Frame msg ++ List.ofFn y))) = true)
          [] (400 * t) (4 * t) w ↔ (R u).Accepts' (4 * t) hK.le w)) ∧
      0 < cBits ∧
      (∀ u, (R u).h + cBits + 9 ≤ Module.finrank (R u).𝔹 (R u).𝔽) ∧
      (∀ (u : ℕ) (A : Polynomial (R u).𝔽), A.natDegree ≤ 2 ^ (R u).h →
        ((R u).constraintPolynomial A).natDegree ≤ 2 ^ ((R u).h + cBits + 6)) := by
  obtain ⟨degree, hp⟩ := computableInO_frontierSourcePrefix_quasilinear
  obtain ⟨d, ⟨k, State, hState, tm, htm⟩, _⟩ := hV.comp_linear hp
  let _ : Finite State := hState
  let _ : Fintype State := Fintype.ofFinite State
  let _ : NeZero (k + 2) := ⟨by omega⟩
  obtain ⟨arity, R, cBits, hR, hb, hs, hg⟩ := multiTheorem6_2 (frontierBHMachine tm)
  refine ⟨arity, R, cBits, degree, d, ?_, hb, hs, hg⟩
  intro t u w hK hbudget
  let B := d * ((4 * t + 1) * (Nat.log 2 (4 * t + 1) + 1) ^ degree + 1)
  have hrun := (htm (List.ofFn w)).runFrom_of_le (show
    d * (frontierSourceQuasilinearBudget degree (List.ofFn w) + 1) ≤ B by
      simp [B, frontierSourceQuasilinearBudget])
  have hout := hrun.2
  simp only [encBits_apply] at hout
  have hmachine := frontierBH_accepts_iff tm w u B hK hbudget hrun.1
  rw [hout] at hmachine
  have hbool : encBool (V (frontierSourcePrefix (List.ofFn w))) = [true] ↔
      V (frontierSourcePrefix (List.ofFn w)) = true := by
    cases V (frontierSourcePrefix (List.ofFn w)) <;> simp [encBool_apply]
  exact (frontierSourcePrefix_accept_iff_hatMachine hEmpty t w).symm.trans
    (hbool.symm.trans (hmachine.symm.trans (hR u (4 * t) w hK)))

theorem frontierHatArithmetizationBudget_le (degree d : ℕ) :
    ∃ c : ℕ, ∀ t : ℕ,
      2 * (4 * t) + 3 + d * ((4 * t + 1) * (Nat.log 2 (4 * t + 1) + 1) ^ degree + 1) ≤
        c * (t + 1) * (Nat.log 2 (t + 1) + 1) ^ c := by
  let C := 8 + d * (4 * 3 ^ degree + 1)
  let c := C + degree
  refine ⟨c, fun t => ?_⟩
  let lg := Nat.log 2 (t + 1)
  let L := lg + 1
  have ht : t + 1 < 2 ^ (lg + 1) := Nat.lt_pow_succ_log_self (b := 2) (by decide) _
  have hfour : 4 * t + 1 < 2 ^ (lg + 3) := by
    rw [show lg + 3 = lg + 1 + 2 by omega, pow_add]
    omega
  have hlog : Nat.log 2 (4 * t + 1) + 1 ≤ 3 * L := by
    have h := Nat.log_lt_of_lt_pow (b := 2) (by omega : 4 * t + 1 ≠ 0) hfour
    change _ ≤ 3 * (lg + 1)
    omega
  have hpow := Nat.pow_le_pow_left hlog degree
  rw [mul_pow] at hpow
  let Q := (t + 1) * L ^ degree
  have hQt : t + 1 ≤ Q := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hQ : 1 ≤ Q := (Nat.succ_le_succ (Nat.zero_le t)).trans hQt
  have hp : (4 * t + 1) * (Nat.log 2 (4 * t + 1) + 1) ^ degree ≤ (4 * 3 ^ degree) * Q := by
    calc
      _ ≤ (4 * (t + 1)) * (3 ^ degree * L ^ degree) := Nat.mul_le_mul (by omega) hpow
      _ = _ := by unfold Q; ring
  have hrun := Nat.mul_le_mul_left d (Nat.add_le_add hp hQ)
  have hinit : 2 * (4 * t) + 3 ≤ 8 * Q := by
    have := Nat.mul_le_mul_left 8 hQt
    omega
  have hb : 2 * (4 * t) + 3 + d * ((4 * t + 1) * (Nat.log 2 (4 * t + 1) + 1) ^ degree + 1) ≤ C * Q := by
    calc
      _ ≤ 8 * Q + d * ((4 * 3 ^ degree) * Q + Q) := Nat.add_le_add hinit hrun
      _ = _ := by unfold C; ring
  apply hb.trans
  change C * ((t + 1) * L ^ degree) ≤ c * (t + 1) * L ^ c
  calc
    _ ≤ c * ((t + 1) * L ^ c) := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos lg) (Nat.le_add_left _ _)))
    _ = _ := by ring

theorem FrontierBinaryPairLanguageInNTIME.exists_hatUniAlgCSP
    (L : FrontierBinaryPairLanguageInNTIME) :
    ∃ (V : List Bool → Bool) (c arity : ℕ) (R : (u : ℕ) → UniAlgCSP u arity) (cBits window : ℕ),
      0 < c ∧
      (∀ (x : List Bool) (K T : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1),
        c * L.time (x.length + K) + c ≤ T →
        (L.language K x y ↔ ∃ z : Fin T → Bool,
          V (bghsv2Frame (x ++ List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))) ++
            List.ofFn z) = true)) ∧
      (∀ (t u : ℕ) (w : Fin (4 * t) → Bool) (hK : 4 * t < 2 ^ u),
        window * (t + 1) * (Nat.log 2 (t + 1) + 1) ^ window ≤ 2 ^ u →
        (bghsv2HatMachine
          (fun msg T _ y => T ≤ t ∧
            V (sourceEmitExplicit (bghsv2SimEncode T (bghsv2Frame msg ++ List.ofFn y))) = true)
          [] (400 * t) (4 * t) w ↔ (R u).Accepts' (4 * t) hK.le w)) ∧
      0 < cBits ∧
      (∀ u, (R u).h + cBits + 9 ≤ Module.finrank (R u).𝔹 (R u).𝔽) ∧
      (∀ (u : ℕ) (A : Polynomial (R u).𝔽), A.natDegree ≤ 2 ^ (R u).h →
        ((R u).constraintPolynomial A).natDegree ≤ 2 ^ ((R u).h + cBits + 6)) := by
  obtain ⟨V, c, hc, hEmpty, hV, hsource⟩ := L.exists_wordVerifier_rejects_empty
  obtain ⟨arity, R, cBits, degree, d, haccept, hb, hs, hg⟩ := exists_frontierHatUniAlgCSP hEmpty hV
  obtain ⟨window, hw⟩ := frontierHatArithmetizationBudget_le degree d
  refine ⟨V, c, arity, R, cBits, window, hc, hsource, ?_, hb, hs, hg⟩
  intro t u w hK hwindow
  exact haccept t u w hK ((hw t).trans (hwindow.trans (Nat.le_mul_of_pos_left _ (by decide))))

theorem frontierSourcePrefix_repeatedHatPayload (x bits : List Bool) (K T t : ℕ)
    (hLen : bits.length = K) (hKpos : 0 < K) (hRepeat : 0 < hatRepeatCount T K) (hT : T ≤ t)
    (hGeom : 0 < hatCompleteLength T K) (hFit : hatCompleteLength T K ≤ t)
    (hECC : Codes.Spielman.VariableLength.eccStarLength bghsv2EccData
      (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length ≤ t)
    (z : Fin T → Bool) (payload : Fin (hatCompleteLength T K) → Bool)
    (hpayload : List.ofFn payload = sourceRepeatWord (bits, hatRepeatCount T K) ++ List.ofFn z) :
    frontierSourcePrefix (List.ofFn
      (bghsv2HatInput (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K) t hECC hGeom hFit payload)) =
      bghsv2Frame (x ++ bits) ++ List.ofFn z := by
  subst K
  exact frontierSourcePrefix_repeatedHatInput x bits (List.ofFn z) T _ t hKpos hRepeat
    List.length_ofFn hECC hT hGeom hFit payload hpayload

theorem frontierHatCSP_accepts_repeated_language (L : FrontierBinaryPairLanguageInNTIME)
    {V : List Bool → Bool} {c : ℕ}
    (hsource : ∀ (x : List Bool) (K T : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1),
      c * L.time (x.length + K) + c ≤ T →
      (L.language K x y ↔ ∃ z : Fin T → Bool,
        V (bghsv2Frame (x ++ List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))) ++
          List.ofFn z) = true))
    {t u arity : ℕ} (P : UniAlgCSP u arity) (hK : 4 * t < 2 ^ u)
    (hP : ∀ w : Fin (4 * t) → Bool,
      V (frontierSourcePrefix (List.ofFn w)) = true ↔ P.Accepts' (4 * t) hK.le w)
    (x : List Bool) (K T : ℕ) (y : PCP.BGHSV04.ImplicitInput K 1)
    (hTime : c * L.time (x.length + K) + c ≤ T) (hKpos : 0 < K)
    (hRepeat : 0 < hatRepeatCount T K) (hT : T ≤ t)
    (hGeom : 0 < hatCompleteLength T K) (hFit : hatCompleteLength T K ≤ t)
    (hECC : Codes.Spielman.VariableLength.eccStarLength bghsv2EccData
      (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length ≤ t) :
    let bits := List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (y i))
    L.language K x y ↔ ∃ z : Fin T → Bool, ∃ payload : Fin (hatCompleteLength T K) → Bool,
      List.ofFn payload = sourceRepeatWord (bits, hatRepeatCount T K) ++ List.ofFn z ∧
        P.Accepts' (4 * t) hK.le
          (bghsv2HatInput (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K) t hECC hGeom hFit payload) := by
  intro bits
  have hLen : bits.length = K := List.length_ofFn
  have hprefix := frontierSourcePrefix_repeatedHatPayload x bits K T t hLen hKpos hRepeat hT hGeom hFit hECC
  rw [hsource x K T y hTime]
  constructor
  · rintro ⟨z, hz⟩
    let word := sourceRepeatWord (bits, hatRepeatCount T K) ++ List.ofFn z
    have hword : word.length = hatCompleteLength T K := by
      simp [word, sourceRepeatWord_length, hLen, hatCompleteLength, Nat.mul_comm]
    let payload : Fin (hatCompleteLength T K) → Bool := fun i => word.get (Fin.cast hword.symm i)
    have hpayload : List.ofFn payload = word := by
      apply List.ext_getElem
      · simp [hword]
      · intro i hi hj
        simp only [List.getElem_ofFn, payload, List.get_eq_getElem, Fin.val_cast]
    refine ⟨z, payload, hpayload, (hP _).mp ?_⟩
    rw [hprefix z payload hpayload]
    exact hz
  · rintro ⟨z, payload, hpayload, hacc⟩
    refine ⟨z, ?_⟩
    have hx := (hP _).mpr hacc
    rwa [hprefix z payload hpayload] at hx

def frontierWordChoice (V : List Bool → Bool) : NondeterministicMachine Bool :=
  fun x _ _ y z => V (bghsv2Frame (x ++ List.ofFn y) ++ List.ofFn z) = true

theorem frontierSourcePrefix_accept_iff_repeatedInput {V : List Bool → Bool}
    (hEmpty : V [] = false) (x : List Bool) (K T t : ℕ) (hK : 0 < K)
    (hr : 0 < hatRepeatCount T K) (hT : T ≤ t)
    (hGeom : 0 < hatCompleteLength T K) (hFit : hatCompleteLength T K ≤ t)
    (hECC : Codes.Spielman.VariableLength.eccStarLength bghsv2EccData
      (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length ≤ t)
    (payload : Fin (hatCompleteLength T K) → Bool) :
    V (frontierSourcePrefix (List.ofFn
      (bghsv2HatInput (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K) t hECC hGeom hFit payload))) = true ↔
      repeatedInputAccepts (frontierWordChoice V) x T K (hatRepeatCount T K) hr payload := by
  have h := frontierSourcePrefix_accept_iff_repeated_payload hEmpty x K T t hK hr hT hGeom hFit hECC payload
  dsimp only at h
  rw [h]
  have hlen : hatRepeatCount T K * K ≤ (List.ofFn payload).length := by
    rw [List.length_ofFn]
    exact Nat.le_add_right _ _
  have hcons := sourceBlocksConsistent_iff_repeat (hatRepeatCount T K) K (List.ofFn payload) hK hlen
  unfold repeatedInputAccepts choiceMachineAccepts frontierWordChoice
  rw [repeatedInputConsistent_iff_blocks, hcons]
  simp only [Fin.append_left, Fin.append_right, ofFn_repeatedInputBlock, ofFn_repeatedInputChoiceBlock]

theorem exists_frontierSourcePCPP_of_hatVerifier
    {Rand : Type*} [Fintype Rand] {p q t K T : ℕ} {δ s : ℝ}
    {V : List Bool → Bool} (hEmpty : V [] = false) (x : List Bool) (hK : 0 < K)
    (hr : 0 < hatRepeatCount T K) (hT : T ≤ t)
    (hGeom : 0 < hatCompleteLength T K) (hFit : hatCompleteLength T K ≤ t)
    (hECC : Codes.Spielman.VariableLength.eccStarLength bghsv2EccData
      (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length ≤ t)
    (hδ : 2 * δ < bghsv2EccPaddedDistanceConstant)
    {Lhat : PCP.BGHSV04.PairLanguage Unit (4 * t) 1} {Lsource : PCP.BGHSV04.PairLanguage Unit K 1}
    (hLhat : ∀ w : Fin (4 * t) → Fin 2, Lhat () w ↔
      V (frontierSourcePrefix (List.ofFn (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)))) = true)
    (hSource : ∀ y : Fin K → Fin 2, Lsource () y ↔ ∃ z : Fin T → Bool,
      frontierWordChoice V x T K (fun i => PCP.BGHSV04.eccFinTwoToBool (y i)) z)
    (verifier : PCP.BGHSV04.PCPPVerifier Unit (4 * t) p 1 q Rand Lhat δ s) :
    Nonempty (PCP.BGHSV04.PCPPVerifier Unit K (T + p) 1 q Rand Lsource (2 * (4 * δ)) s) := by
  let M : MachineSpecMachine Bool := fun msg T' _ y => T' ≤ t ∧
    V (sourceEmitExplicit (bghsv2SimEncode T' (bghsv2Frame msg ++ List.ofFn y))) = true
  let Lcw : PCP.BGHSV04.PairLanguage Unit (hatCompleteLength T K) 1 := fun _ w =>
    repeatedInputAccepts (frontierWordChoice V) x T K (hatRepeatCount T K) hr
      (fun i => PCP.BGHSV04.eccFinTwoToBool (w i))
  have hhat (w : Fin (4 * t) → Fin 2) : Lhat () w ↔ bghsv2HatMachine M [] (400 * t) (4 * t)
      (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)) :=
    (hLhat w).trans (frontierSourcePrefix_accept_iff_hatMachine hEmpty t _)
  have hcw (w : Fin (hatCompleteLength T K) → Fin 2) : Lcw () w ↔ M (bghsv2UnaryNat K ++ x) T
      (hatCompleteLength T K) (fun i => PCP.BGHSV04.eccFinTwoToBool (w i)) := by
    let y := fun i => PCP.BGHSV04.eccFinTwoToBool (w i)
    have h := frontierSourcePrefix_accept_iff_repeatedInput hEmpty x K T t hK hr hT hGeom hFit hECC y
    rw [frontierSourcePrefix_hatInput _ _ _ _ hECC hT hGeom hFit y] at h
    exact h.symm.trans ⟨fun hv => ⟨hT, hv⟩, And.right⟩
  obtain ⟨transported⟩ := exists_hatWordPCPPVerifier_transport M (bghsv2UnaryNat K ++ x)
    hECC hGeom hFit hδ hhat hcw verifier
  exact ⟨repeatedInputPCPPVerifier_of_complete (frontierWordChoice V) x T K (hatRepeatCount T K) hr hK
    (repeatedInputCount_mul_bounds hK).1 hSource (fun _ => Iff.rfl) transported⟩

theorem FrontierBinaryPairLanguageInNTIME.exists_sourcePCPP_at_window
    (L : FrontierBinaryPairLanguageInNTIME) :
    ∃ c window cW : ℕ, 0 < c ∧ 0 < cW ∧
      ∀ (t u c₀ : ℕ) (δ s : ℝ), 0 < t →
        4 * t < 2 ^ u → window * (t + 1) * (Nat.log 2 (t + 1) + 1) ^ window ≤ 2 ^ u →
        0 < c₀ → 2 ^ (u + cW * (Nat.log 2 (u + 1) + 1)) ≤
          c₀ * (4 * t) * (Nat.log 2 (4 * t + 1) + 1) ^ c₀ →
        0 < δ → 2 * δ < bghsv2EccPaddedDistanceConstant → 0 < s → s < 1 →
        ∃ h fieldWidth q proofLen randomExponent : ℕ,
          h ≤ fieldWidth ∧ fieldWidth ≤ u + cW * (Nat.log 2 (u + 1) + 1) ∧
          randomExponent ≤ fieldWidth + 12 * (Nat.log 2 (fieldWidth + 1) + 1) ∧
          (q : ℝ) ≤ constSoundnessQueryBound c₀ h fieldWidth (4 * t) δ s ∧
          proofLen ≤ 262144 * 2 ^ fieldWidth * (fieldWidth + 1) ^ 4 *
            (fieldWidth + PCP.BGHSV04.eccBlockLength fieldWidth) ∧
          ∀ (x : List Bool) (K T : ℕ),
            c * L.time (x.length + K) + c ≤ T → 0 < K → 0 < hatRepeatCount T K → T ≤ t →
            0 < hatCompleteLength T K → hatCompleteLength T K ≤ t →
            Codes.Spielman.VariableLength.eccStarLength bghsv2EccData
              (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length ≤ t →
            Nonempty (PCP.BGHSV04.PCPPVerifier Unit K (T + proofLen) 1 q (Fin (2 ^ randomExponent))
              (fun _ y => L.language K x y) (2 * (4 * δ)) s) := by
  obtain ⟨V, c, hc, hEmpty, hV, hsource⟩ := L.exists_wordVerifier_rejects_empty
  obtain ⟨degree, d, cBits, cW, hb, hw, hCSP⟩ := exists_frontierHatMachineCSP hEmpty hV
  obtain ⟨window, hwindow⟩ := frontierHatArithmetizationBudget_le degree d
  refine ⟨c, window, cW, hc, hw, ?_⟩
  intro t u c₀ δ s htpos hK hbud hc₀ hfield hδ hdist hs hs1
  obtain ⟨P, hP, hslack, hwidth, haff, hinput, hdegree⟩ := hCSP t u hK
    ((hwindow t).trans (hbud.trans (Nat.le_mul_of_pos_left _ (by decide))))
  have hu : 0 < u := by
    by_contra! hz
    interval_cases u
    simp at hK
    omega
  have ht : 0 < 4 * t := by omega
  have hKf := (Nat.pow_le_pow_right (by decide : 0 < 2) hwidth).trans hfield
  obtain ⟨q, proofLen, randomExponent, hrand, hq, hproof, ⟨verifier⟩⟩ :=
    exists_uniAlgCSP_binaryPCPPVerifier_constantSoundness P c₀ cBits hb hslack hu hK.le ht hc₀
      hKf δ s hδ hs hs1 hinput haff hdegree
  refine ⟨P.h, Module.finrank P.𝔹 P.𝔽, q, proofLen, randomExponent,
    by omega, hwidth, hrand, hq, hproof, ?_⟩
  intro x K T htime hKpos hr hT hGeom hFit hECC
  apply exists_frontierSourcePCPP_of_hatVerifier hEmpty x hKpos hr hT hGeom hFit hECC hdist _ _ verifier
  · intro w
    exact (hP _).symm.trans (frontierSourcePrefix_accept_iff_hatMachine hEmpty t _).symm
  · intro y
    exact hsource x K T y htime

def frontierHatWindow (window t : ℕ) : ℕ :=
  Nat.log 2 (max (4 * t + 1) (window * (t + 1) * (Nat.log 2 (t + 1) + 1) ^ window)) + 1

theorem frontierHatWindow_fits (window t : ℕ) :
    4 * t < 2 ^ frontierHatWindow window t ∧
      window * (t + 1) * (Nat.log 2 (t + 1) + 1) ^ window ≤ 2 ^ frontierHatWindow window t := by
  unfold frontierHatWindow
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide)
    (max (4 * t + 1) (window * (t + 1) * (Nat.log 2 (t + 1) + 1) ^ window))
  exact ⟨(Nat.lt_succ_self _).trans ((le_max_left _ _).trans_lt h), (le_max_right _ _).trans h.le⟩

theorem frontierHatWindow_pow_le (window t : ℕ) (ht : 0 < t) :
    2 ^ frontierHatWindow window t ≤
      (10 + 4 * window) * t * (Nat.log 2 (4 * t + 1) + 1) ^ window := by
  let X := Nat.log 2 (4 * t + 1) + 1
  let budget := window * (t + 1) * (Nat.log 2 (t + 1) + 1) ^ window
  let N := max (4 * t + 1) budget
  have hword : 4 * t + 1 ≤ 5 * t * X ^ window := by
    have hmul : 5 * t ≤ 5 * t * X ^ window := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
    omega
  have hlog : Nat.log 2 (t + 1) + 1 ≤ X := Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have hbudget : budget ≤ 2 * window * t * X ^ window := by
    calc
      _ ≤ window * (2 * t) * X ^ window := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hlog _)
      _ = _ := by ring
  have hN : N ≤ (5 + 2 * window) * t * X ^ window := by
    change max (4 * t + 1) budget ≤ _
    have he : (5 + 2 * window) * t * X ^ window = 5 * t * X ^ window + 2 * window * t * X ^ window := by ring
    rw [he, max_le_iff]
    exact ⟨hword.trans (Nat.le_add_right _ _), hbudget.trans (Nat.le_add_left _ _)⟩
  have hNpos : N ≠ 0 := Nat.ne_of_gt ((Nat.succ_pos (4 * t)).trans_le (le_max_left _ _))
  calc
    2 ^ frontierHatWindow window t = 2 ^ Nat.log 2 N * 2 := by rw [frontierHatWindow]; rfl
    _ ≤ N * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hNpos)
    _ ≤ ((5 + 2 * window) * t * X ^ window) * 2 := Nat.mul_le_mul_right 2 hN
    _ = _ := by ring

theorem exists_frontierHatFieldWidth_pow_le (window cW : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ t f : ℕ, 0 < t →
      f ≤ frontierHatWindow window t + cW * (Nat.log 2 (frontierHatWindow window t + 1) + 1) →
      2 ^ f ≤ c * (4 * t) * (Nat.log 2 (4 * t + 1) + 1) ^ c := by
  let A := 10 + 4 * window
  let B := A + window + 2
  let C := A * (2 * B) ^ cW
  let degree := max C (window + cW) + 1
  refine ⟨degree, by unfold degree; omega, fun t f ht hf => ?_⟩
  let X := Nat.log 2 (4 * t + 1) + 1
  let u := frontierHatWindow window t
  have hx : 1 ≤ X := by unfold X; omega
  have hu : 2 ^ u ≤ A * t * X ^ window := frontierHatWindow_pow_le window t ht
  have htx : t ≤ 2 ^ X := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (4 * t + 1)
    change 4 * t + 1 < 2 ^ X at h
    omega
  have ha : A ≤ 2 ^ (A * X) := (Nat.lt_two_pow_self (n := A)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hx))
  have hX : X ^ window ≤ 2 ^ (X * window) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := X)).le _
  have hux : u ≤ (A + window + 1) * X := by
    apply (Nat.pow_le_pow_iff_right (le_refl 2)).mp
    calc
      _ ≤ (2 ^ (A * X) * 2 ^ X) * 2 ^ (X * window) := hu.trans (Nat.mul_le_mul (Nat.mul_le_mul ha htx) hX)
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hsucc : u + 1 ≤ B * X := by
    calc
      _ ≤ (A + window + 1) * X + X := Nat.add_le_add hux hx
      _ = _ := by unfold B; ring
  have hsmall : 2 ^ (Nat.log 2 (u + 1) + 1) ≤ 2 * B * X := by
    rw [pow_succ]
    have h := Nat.pow_log_le_self 2 (x := u + 1) (by omega)
    calc
      _ ≤ (B * X) * 2 := Nat.mul_le_mul_right 2 (h.trans hsucc)
      _ = _ := by ring
  have hcarrier : 2 ^ f ≤ C * t * X ^ (window + cW) := by
    change f ≤ u + cW * (Nat.log 2 (u + 1) + 1) at hf
    calc
      _ ≤ 2 ^ (u + cW * (Nat.log 2 (u + 1) + 1)) := Nat.pow_le_pow_right (by decide) hf
      _ = 2 ^ u * (2 ^ (Nat.log 2 (u + 1) + 1)) ^ cW := by rw [pow_add, Nat.mul_comm cW, pow_mul]
      _ ≤ (A * t * X ^ window) * (2 * B * X) ^ cW := Nat.mul_le_mul hu (Nat.pow_le_pow_left hsmall _)
      _ = _ := by rw [mul_pow, pow_add]; unfold C; ring
  exact hcarrier.trans (Nat.mul_le_mul (Nat.mul_le_mul (by unfold degree; omega) (by omega))
    (Nat.pow_le_pow_right hx (by unfold degree; omega)))

noncomputable def frontierHatPad (T : ℕ) : ℕ := (124 * (8 * bghsv2EccData.n₀ + 1) + 3) * (T + 1)

theorem frontierHatPad_fits (T K : ℕ) (x : List Bool) (hK : 0 < K) (hm : x.length + K ≤ T) :
    T ≤ frontierHatPad T ∧ hatCompleteLength T K ≤ frontierHatPad T ∧
      Codes.Spielman.VariableLength.eccStarLength bghsv2EccData
        (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length ≤ frontierHatPad T := by
  let A := 8 * bghsv2EccData.n₀ + 1
  have hlen := hatCompleteLength_le (T := T) hK
  have hmsg : (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length ≤ 15 * (T + 1) := by
    rw [bghsv2EncodeMessage_length]
    simp only [List.length_append, bghsv2UnaryNat, List.length_cons, List.length_replicate, List.length_nil]
    have h₁ := length_encodeNat_le T
    have h₂ := length_encodeNat_le (hatCompleteLength T K)
    omega
  have hcap : 3 * (T + 1) ≤ frontierHatPad T := Nat.mul_le_mul_right _ (by omega)
  refine ⟨(show T ≤ 3 * (T + 1) by omega).trans hcap, (show hatCompleteLength T K ≤ 3 * (T + 1) by omega).trans hcap, ?_⟩
  have hECC := Codes.Spielman.VariableLength.eccStarLength_upper bghsv2EccData
    (bghsv2EncodeMessage (bghsv2UnaryNat K ++ x) T (hatCompleteLength T K)).length
  refine hECC.trans ?_
  calc
    _ ≤ (4 * A) * (31 * (T + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = (124 * A) * (T + 1) := by ring
    _ ≤ frontierHatPad T := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem frontierFieldLogBound (scaleCoeff c : ℕ) :
    ∃ C : ℕ, ∀ T n f : ℕ, n ≤ scaleCoeff * (T + 1) →
      2 ^ f ≤ c * n * (Nat.log 2 (n + 1) + 1) ^ c →
      f ≤ Nat.log 2 (T + 1) + C * (Nat.log 2 (Nat.log 2 (T + 1) + 1) + 1) := by
  let a := Nat.log 2 (scaleCoeff + 1) + 2
  let b := Nat.log 2 a + 2
  let C := Nat.log 2 c + a + 2 + c * b
  refine ⟨C, fun T n f hn hf => ?_⟩
  let lt := Nat.log 2 (T + 1)
  let Y := Nat.log 2 (lt + 1) + 1
  let X := Nat.log 2 (n + 1) + 1
  have hn' : n + 1 ≤ (scaleCoeff + 1) * (T + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hlog : X ≤ lt + a := by
    have h := (Nat.log_mono_right (b := 2) hn').trans (nat_log_mul_le (scaleCoeff + 1) (T + 1))
    change Nat.log 2 (n + 1) ≤ Nat.log 2 (scaleCoeff + 1) + lt + 1 at h
    unfold X a
    omega
  have hX : X ≤ a * (lt + 1) := by
    unfold a at *
    rw [Nat.mul_add, Nat.mul_one]
    have hmul : lt ≤ (Nat.log 2 (scaleCoeff + 1) + 2) * lt :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hb : Nat.log 2 X + 1 ≤ b * Y := by
    have h := (Nat.log_mono_right (b := 2) hX).trans (nat_log_mul_le a (lt + 1))
    change Nat.log 2 X ≤ Nat.log 2 a + Nat.log 2 (lt + 1) + 1 at h
    have hy : 1 ≤ Y := by unfold Y; omega
    have ha := Nat.le_mul_of_pos_right (Nat.log 2 a + 1) hy
    change _ ≤ (Nat.log 2 a + 1 + 1) * Y
    rw [Nat.add_mul, Nat.one_mul]
    unfold Y at *
    omega
  have hstart := Nat.le_log_of_pow_le (by decide : 1 < 2) hf
  have hprod := nat_log_mul_le (c * n) (X ^ c)
  have hc := nat_log_mul_le c n
  have hpow := nat_log_pow_le X c
  have hln : Nat.log 2 n ≤ lt + a :=
    (Nat.log_mono_right (Nat.le_succ n)).trans ((Nat.le_succ _).trans hlog)
  have hbc := Nat.mul_le_mul_left c hb
  change f ≤ lt + C * Y
  have hy : 1 ≤ Y := by unfold Y; omega
  have hconst := Nat.le_mul_of_pos_right (Nat.log 2 c + a + 2) hy
  have hexp : C * Y = (Nat.log 2 c + a + 2) * Y + c * (b * Y) := by unfold C; ring
  rw [hexp]
  change f ≤ Nat.log 2 (c * n * X ^ c) at hstart
  omega

theorem FrontierBinaryPairLanguageInNTIME.exists_sizeIndexedSourcePCPP
    (L : FrontierBinaryPairLanguageInNTIME) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ c window cW c₀ cf b : ℕ, 0 < c ∧ 0 < c₀ ∧
      ∀ m : ℕ,
        let T := c * L.time m + c
        let t := frontierHatPad T
        let u := frontierHatWindow window t
        let lt := Nat.log 2 (L.time m + 1)
        let ll := Nat.log 2 (lt + 1) + 1
        Nat.log 2 (4 * t + 1) + 1 ≤ b * (lt + 1) ∧
        ∀ δ : ℝ, 0 < δ → 2 * δ < bghsv2EccPaddedDistanceConstant →
          ∃ h f q proofLen randomExponent : ℕ,
            h ≤ f ∧ f ≤ u + cW * (Nat.log 2 (u + 1) + 1) ∧
            randomExponent ≤ f + 12 * (Nat.log 2 (f + 1) + 1) ∧
            f ≤ lt + cf * ll ∧
            randomExponent ≤ lt + (cf + 12 * (Nat.log 2 (cf + 1) + 2)) * ll ∧
            (q : ℝ) ≤ constSoundnessQueryBound c₀ h f (4 * t) δ s ∧
            proofLen ≤ 262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f) ∧
            ∀ (x : List Bool) (K : ℕ), x.length + K = m → 0 < K →
              Nonempty (PCP.BGHSV04.PCPPVerifier Unit K (T + proofLen) 1 q (Fin (2 ^ randomExponent))
                (fun _ y => L.language K x y) (2 * (4 * δ)) s) := by
  obtain ⟨c, window, cW, hc, _, hPCPP⟩ := L.exists_sourcePCPP_at_window
  obtain ⟨c₀, hc₀, hfield⟩ := exists_frontierHatFieldWidth_pow_le window cW
  let A := 124 * (8 * bghsv2EccData.n₀ + 1) + 3
  obtain ⟨cf, hlog⟩ := frontierFieldLogBound (4 * A * (c + 1)) c₀
  let scale := 4 * A * (c + 1)
  let b := Nat.log 2 (scale + 1) + 3
  refine ⟨c, window, cW, c₀, cf, b, hc, hc₀, fun m => ?_⟩
  intro T t u lt ll
  have hTm : m ≤ T := by
    have h := Nat.le_mul_of_pos_left (L.time m) hc
    exact (L.time_ge_input m).trans (h.trans (Nat.le_add_right _ _))
  have hT : 0 < T := by dsimp [T]; omega
  have ht : 0 < t := by unfold t frontierHatPad; positivity
  have hscale : 4 * t ≤ (4 * A * (c + 1)) * (L.time m + 1) := by
    have hT' : T + 1 ≤ (c + 1) * (L.time m + 1) := by
      dsimp only [T]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    change 4 * (A * (T + 1)) ≤ _
    rw [← Nat.mul_assoc, Nat.mul_assoc (4 * A)]
    exact Nat.mul_le_mul_left _ hT'
  constructor
  · have hm : 4 * t + 1 ≤ (scale + 1) * (L.time m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      change 4 * t ≤ scale * (L.time m + 1) at hscale
      omega
    have hlog' := (Nat.log_mono_right hm).trans (nat_log_mul_le (scale + 1) (L.time m + 1))
    change _ ≤ Nat.log 2 (scale + 1) + lt + 1 at hlog'
    have hb : Nat.log 2 (scale + 1) + 2 ≤ b := by unfold b; omega
    rw [Nat.mul_add, Nat.mul_one]
    have hlt : lt ≤ b * lt := Nat.le_mul_of_pos_left _ (by unfold b; omega)
    omega
  intro δ hδ hdist
  obtain ⟨hK, hbudget⟩ := frontierHatWindow_fits window t
  obtain ⟨h, f, q, proofLen, randomExponent, hslack, hwidth, hrand, hq, hproof, hV⟩ :=
    hPCPP t u c₀ δ s ht hK hbudget hc₀ (hfield t _ ht le_rfl) hδ hdist hs hs1
  have hf : f ≤ lt + cf * ll := hlog (L.time m) (4 * t) f hscale (hfield t f ht hwidth)
  refine ⟨h, f, q, proofLen, randomExponent, hslack, hwidth, hrand, hf,
    hrand.trans (nat_addLogLog_le 12 hf), hq, hproof, ?_⟩
  intro x K hm hKpos
  obtain ⟨hTle, hGeom, hECC⟩ := frontierHatPad_fits T K x hKpos (hm ▸ hTm)
  exact hV x K T (hm.symm ▸ le_rfl) hKpos (hatRepeatCount_pos hT hKpos)
    hTle (hatCompleteLength_pos hT) hGeom hECC

theorem frontierNormalizeRandomness (clockCoeff cf : ℕ) :
    ∃ cr : ℕ, ∀ T f proofLen r₀ : ℕ,
      let lt := Nat.log 2 (T + 1)
      let ll := Nat.log 2 (lt + 1) + 1
      let clock := clockCoeff * T + clockCoeff
      f ≤ lt + cf * ll → r₀ ≤ f + 12 * (Nat.log 2 (f + 1) + 1) →
      proofLen ≤ 262144 * 2 ^ f * (f + 1) ^ 4 * (f + PCP.BGHSV04.eccBlockLength f) →
      ∃ r : ℕ, lt + 1 ≤ r ∧ r₀ ≤ r ∧ clock + proofLen ≤ 2 ^ r ∧ r ≤ lt + cr * ll := by
  let base := Nat.log 2 (clockCoeff + 1) + 1
  let extra := Nat.log 2 (2 * prefixProofLenConstant) + 1
  let cr := max (cf + 12 * (Nat.log 2 (cf + 1) + 2))
    (max base (cf + 5 * (Nat.log 2 (cf + 1) + 2) + extra)) + 3
  refine ⟨cr, fun T f proofLen r₀ => ?_⟩
  intro lt ll clock hf hr₀ hp
  have hll : 1 ≤ ll := by unfold ll; omega
  let r := max (lt + 1) (max r₀ (Nat.log 2 (clock + proofLen + 1) + 1))
  refine ⟨r, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_, ?_⟩
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (clock + proofLen + 1)
    exact (Nat.le_succ _).trans (h.le.trans (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans (le_max_right _ _))))
  have hclock : Nat.log 2 (clock + 1) ≤ lt + base := by
    have hle : clock + 1 ≤ (clockCoeff + 1) * (T + 1) := by
      unfold clock
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have h := (Nat.log_mono_right hle).trans (nat_log_mul_le (clockCoeff + 1) (T + 1))
    unfold lt base
    omega
  have hproof : Nat.log 2 (proofLen + 1) ≤
      lt + (cf + 5 * (Nat.log 2 (cf + 1) + 2) + extra) * ll := by
    have h := (log_proofLen_le hp).trans (Nat.add_le_add_right (nat_addLogLog_le 5 hf) extra)
    change _ ≤ lt + (cf + 5 * (Nat.log 2 (cf + 1) + 2)) * ll + extra at h
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right extra hll
    omega
  let C := max base (cf + 5 * (Nat.log 2 (cf + 1) + 2) + extra)
  have hsum : Nat.log 2 (clock + proofLen + 1) ≤ lt + C * ll + 2 := by
    let m := max (clock + 1) (proofLen + 1)
    have hle : clock + proofLen + 1 ≤ 2 * m := by
      have h₁ : clock + 1 ≤ m := le_max_left _ _
      have h₂ : proofLen + 1 ≤ m := le_max_right _ _
      omega
    have hm : Nat.log 2 m ≤ lt + C * ll := by
      change Nat.log 2 (max (clock + 1) (proofLen + 1)) ≤ _
      rcases max_cases (clock + 1) (proofLen + 1) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
        exact hclock.trans (Nat.add_le_add_left ((Nat.le_mul_of_pos_right base hll).trans
          (Nat.mul_le_mul_right _ (le_max_left _ _))) _)
      · rw [h]
        exact hproof.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right _ _)) _)
    have h := (Nat.log_mono_right hle).trans (nat_log_mul_le 2 m)
    have htwo : Nat.log 2 2 = 1 := by decide
    omega
  have hr' : r₀ ≤ lt + (cf + 12 * (Nat.log 2 (cf + 1) + 2)) * ll := hr₀.trans (nat_addLogLog_le 12 hf)
  have hR : max (cf + 12 * (Nat.log 2 (cf + 1) + 2)) C + 3 = cr := rfl
  unfold r
  rw [max_le_iff, max_le_iff, ← hR, Nat.add_mul]
  have h₁ := Nat.mul_le_mul_right ll (le_max_left (cf + 12 * (Nat.log 2 (cf + 1) + 2)) C)
  have h₂ := Nat.mul_le_mul_right ll (le_max_right (cf + 12 * (Nat.log 2 (cf + 1) + 2)) C)
  omega

noncomputable def frontierPadSourceVerifier {K proofLen q r₀ r : ℕ}
    {L : PCP.BGHSV04.PairLanguage Unit K 1}
    {δ δ' s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier Unit K proofLen 1 q (Fin (2 ^ r₀)) L δ s)
    (hr : r₀ ≤ r) (hp : proofLen ≤ 2 ^ r) (hδ : δ ≤ δ') (hK : 0 < K) :
    PCP.BGHSV04.PCPPVerifier Unit K (2 ^ r * (q + 1)) 1 (q + 1) (Fin (2 ^ r)) L δ' s := by
  have hne : 0 < K + proofLen := by omega
  exact Short.PCPPVerifier.ofProximityLe
    (Short.PCPPVerifier.padProof
      (Short.PCPPVerifier.padRandom
        (Short.PCPPVerifier.padQuery V (q + 1) (Nat.le_succ _) hne) hr)
      _ (hp.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))) hδ

end PCP.BGHSV05
