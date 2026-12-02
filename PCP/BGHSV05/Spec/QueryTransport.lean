import PCP.BGHSV05.Spec.ECC
import PCP.BGHSV05.Spec.QueryCircuitComposition

/-!
# Binary query routing for Lemma 7.5

In Lemma 7.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in
Polylogarithmic Time*, the verifier for `\hat M` reads an oracle of length `4t + ℓ`: an
error-correcting encoding of `(x,T,K)` (positions `< 2t`), a padded repetition of the implicit
input `y` (positions `2t ≤ p < 4t`), and the proof. The verifier for `M` has only the oracle
`(y, π)` of length `K + ℓ`. This file builds the Boolean circuit `bghsv2RouteCircuit` that maps a
position of the first oracle to a position of the second or to a constant bit
(`bghsv2RouteTarget`), and its composition `bghsv2TransportCircuit` with a query circuit of the
`\hat M` verifier. `bghsv2TransportCircuit_queryAnswers` shows that the composed circuit, read on
`(y, π)`, returns the same answers as the original circuit read on `(\hat y, π)`.

The first part of the file contains small circuit gadgets: bitwise comparison with a constant
(`BoolCircuit.eqConstant`), table lookup (`BoolCircuit.tableBit`) and reduction modulo a constant
(`BoolCircuit.modIter`). The operational output record of the universal machine is treated
separately in `PCP.BGHSV05.Spec.OutputRecord`.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

namespace BoolCircuit

/-- The circuit testing that `x` evaluates to the bit `b`: `x` itself if `b` is true, its negation
otherwise. -/
def bitEq {m : ℕ} (x : BoolCircuit m) (b : Bool) : BoolCircuit m :=
  if b then x else .not x

/-- The conjunction of a finite family of circuits (`true` for the empty family). -/
def allBits : {n m : ℕ} → (Fin n → BoolCircuit m) → BoolCircuit m
  | 0, _, _ => .const true
  | n + 1, _, f =>
      .and (f 0) (allBits (n := n) (m := _) (fun i => f i.succ))

theorem eval_allBits_iff {n m : ℕ} (f : Fin n → BoolCircuit m) (rho : Fin m → Bool) :
    (allBits f).eval rho = true ↔ ∀ i, (f i).eval rho = true := by
  induction n with
  | zero => simp [allBits, BoolCircuit.eval]
  | succ n ih =>
      simp only [allBits, BoolCircuit.eval, Bool.and_eq_true, ih]
      simp only [Fin.forall_fin_succ]

/-- The circuit testing that the `w`-bit word `x` is the binary encoding
`natToDeBruijnBits w n` of the constant `n`. -/
def eqConstant {w : ℕ} (x : Fin w → BoolCircuit w) (n : ℕ) : BoolCircuit w :=
  allBits (fun i => bitEq (x i) (natToDeBruijnBits w n i))

theorem eqConstant_eval_encode {w n : ℕ} (hn : n < 2 ^ w)
    (p : Fin (2 ^ w)) :
    (eqConstant (fun i => .var i) n).eval (natToDeBruijnBits w p.val) =
      decide (p.val = n) := by
  by_cases hp : p.val = n
  · subst n
    simp only [decide_true]
    change (allBits (fun i =>
      bitEq (.var i) (natToDeBruijnBits w p.val i))).eval
        (natToDeBruijnBits w p.val) = true
    rw [eval_allBits_iff]
    intro i
    cases hb : natToDeBruijnBits w p.val i <;>
      simp [bitEq, BoolCircuit.eval, hb]
  · have hne :
        ¬ (∀ i : Fin w,
          natToDeBruijnBits w p.val i = natToDeBruijnBits w n i) := by
      intro hbits
      have hfun : natToDeBruijnBits w p.val = natToDeBruijnBits w n := by
        funext i
        exact hbits i
      have hfield := congrArg (fun b => bitField b 0 w) hfun
      rw [bitField_natToDeBruijnBits_full w p.val p.isLt,
        bitField_natToDeBruijnBits_full w n hn] at hfield
      exact hp hfield
    rw [show (decide (p.val = n) : Bool) = false by simp [hp]]
    cases he : (eqConstant (fun i => .var i) n).eval
      (natToDeBruijnBits w p.val) with
    | false => rfl
    | true =>
        have hall : ∀ i : Fin w,
            ((bitEq (.var i) (natToDeBruijnBits w n i)).eval
              (natToDeBruijnBits w p.val)) = true := by
          apply (eval_allBits_iff (fun i =>
            bitEq (.var i) (natToDeBruijnBits w n i)) _).mp
          simpa [eqConstant] using he
        exfalso
        apply hne
        intro i
        have hi := hall i
        cases hpbit : natToDeBruijnBits w p.val i <;>
          cases hnbit : natToDeBruijnBits w n i <;>
          simp [bitEq, BoolCircuit.eval, hpbit, hnbit] at hi ⊢

/-- Table lookup: a circuit that, for `n ≤ 2 ^ w`, returns `f p` on the `w`-bit encoding of
`p < n` (`tableBit_eval`) and `false` on encodings of numbers `≥ n`. It is a chain of `n`
multiplexers, one per table entry. -/
def tableBit : (n : ℕ) → (Fin n → Bool) →
    (Fin w → BoolCircuit w) → BoolCircuit w
  | 0, _, _ => .const false
  | n + 1, f, x =>
      .mux (eqConstant x n) (.const (f (Fin.last n)))
        (tableBit n (fun i => f i.castSucc) x)

theorem tableBit_eval {w n : ℕ} (hn : n ≤ 2 ^ w) (f : Fin n → Bool)
    (p : Fin n) :
    (tableBit n f (fun i => .var i)).eval (natToDeBruijnBits w p.val) = f p := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
      by_cases hp : p.val = n
      · have hp' : p = Fin.last n := Fin.ext hp
        subst p
        simp [tableBit, eqConstant_eval_encode (w := w) (n := n)
          (by omega) ⟨n, by omega⟩, BoolCircuit.eval]
      · let p' : Fin n := ⟨p.val, by omega⟩
        have hp' : p = p'.castSucc := by
          apply Fin.ext
          rfl
        rw [hp']
        have heq := eqConstant_eval_encode (w := w) (n := n) (by omega)
          ⟨p'.val, by omega⟩
        have hpval : ¬ p'.val = n := by
          intro h
          apply hp
          simpa [p'] using h
        have heq' :
            (eqConstant (fun i => .var i) n).eval
                (natToDeBruijnBits w p'.castSucc.val) = false := by
          simpa [hpval] using heq
        rw [tableBit, BoolCircuit.eval_mux, heq']
        simp
        exact ih (by omega) (fun i => f i.castSucc) p'

/-- One step of reduction modulo `K` on a `w`-bit word: subtract `K` if the value is at least `K`,
otherwise leave it unchanged. -/
def modStep {w : ℕ} (K : ℕ) (x : Fin w → BoolCircuit w) : Fin w → BoolCircuit w :=
  let less := BoolCircuit.ltConstant x K
  let sub := (BoolCircuit.rippleSub w x
    (BoolCircuit.constantBits (w := w) (m := w) K) (.const false)).bits
  BoolCircuit.muxBits (BoolCircuit.not less) sub x

/-- `n` iterations of `modStep K`. On a word of value `< n * K` this computes the value modulo `K`
(`eval_modIter_mod`). -/
def modIter {w : ℕ} (K n : ℕ) (x : Fin w → BoolCircuit w) : Fin w → BoolCircuit w :=
  match n with
  | 0 => x
  | n + 1 => modIter K n (modStep K x)

theorem eval_modStep_value {w K : ℕ} (hK : K < 2 ^ w)
    (x : Fin w → BoolCircuit w) (rho : Fin w → Bool) :
    BinaryBits.value w (fun i => (modStep K x i).eval rho) =
      if BinaryBits.value w (fun i => (x i).eval rho) < K then
        BinaryBits.value w (fun i => (x i).eval rho)
      else BinaryBits.value w (fun i => (x i).eval rho) - K := by
  let v := BinaryBits.value w (fun i => (x i).eval rho)
  by_cases hv : v < K
  · have hless := BoolCircuit.eval_ltConstant x K hK rho
    have hless' : (BoolCircuit.ltConstant x K).eval rho = true := by
      simpa [v, hv] using hless
    simp [modStep, BoolCircuit.eval, hless', v, hv]
  · have hle : K ≤ v := by omega
    have hsub := PCP.BGHSV05.BinaryQueryCircuit.eval_subConstant_value x K rho hK hle
    have hless := BoolCircuit.eval_ltConstant x K hK rho
    have hless' : (BoolCircuit.ltConstant x K).eval rho = false := by
      simpa [v, hv] using hless
    have hsubval : BinaryBits.value w
        (fun i =>
          ((BoolCircuit.rippleSub w x
            (BoolCircuit.constantBits (w := w) (m := w) K) (.const false)).bits i).eval rho) =
        v - K := by
      have hv_eq : v = K + BinaryBits.value w
          (fun i =>
            ((BoolCircuit.rippleSub w x
              (BoolCircuit.constantBits (w := w) (m := w) K) (.const false)).bits i).eval rho) := by
        simpa [v] using hsub
      omega
    calc
      BinaryBits.value w (fun i => (modStep K x i).eval rho) =
          BinaryBits.value w
            (fun i =>
              ((BoolCircuit.rippleSub w x
                (BoolCircuit.constantBits (w := w) (m := w) K) (.const false)).bits i).eval rho) := by
        simp [modStep, BoolCircuit.eval, hless']
      _ = v - K := hsubval
      _ = if v < K then v else v - K := by simp [hv]

theorem eval_modIter_mod {w K n : ℕ} (hK : K < 2 ^ w)
    (x : Fin w → BoolCircuit w) (rho : Fin w → Bool)
    (hval : BinaryBits.value w (fun i => (x i).eval rho) < n * K) :
    BinaryBits.value w (fun i => (modIter K n x i).eval rho) =
      BinaryBits.value w (fun i => (x i).eval rho) % K := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
      let v := BinaryBits.value w (fun i => (x i).eval rho)
      have hstep := eval_modStep_value hK x rho
      by_cases hv : v < K
      · cases n with
        | zero =>
            have hmod : v % K = v := Nat.mod_eq_of_lt hv
            simp [modIter, hstep, v, hv, hmod]
        | succ n =>
            change v < (n + 2) * K at hval
            have hstepv :
                BinaryBits.value w (fun i => (modStep K x i).eval rho) = v := by
              rw [hstep]
              simp [v, hv]
            have hi := ih (x := modStep K x) (by
              rw [hstepv]
              have hbound : v < (n + 1) * K := by
                calc
                  v < K := hv
                  _ ≤ (n + 1) * K := by simp [Nat.succ_mul]
              exact hbound)
            change BinaryBits.value w
                (fun i => (modIter K (n + 1) (modStep K x) i).eval rho) = v % K
            rw [hstepv] at hi
            exact hi
      · have hle : K ≤ v := by omega
        change v < (n + 1) * K at hval
        have hstepv :
            BinaryBits.value w (fun i => (modStep K x i).eval rho) = v - K := by
          rw [hstep]
          simp [v, hv]
        have hi := ih (x := modStep K x) (by
          rw [hstepv]
          have hprod : (n + 1) * K = n * K + K := by
            simp [Nat.succ_mul, Nat.add_comm]
          rw [hprod] at hval
          omega)
        change BinaryBits.value w
            (fun i => (modIter K n (modStep K x) i).eval rho) = v % K
        rw [hstepv] at hi
        have hv_eq : v = K + (v - K) := by omega
        calc
          _ = (v - K) % K := hi
          _ = v % K := by
            rw [hv_eq, Nat.add_mod]
            simp []

end BoolCircuit

/-- Where position `p` of the `\hat M` oracle `(\hat y, π)` lives in the oracle `(y, π)`.

Positions `p < 2t` hold the error-correcting encoding of `(x,T,K)`, which does not depend on `y`:
they are the constant bit `Sum.inr b`. Positions `2t ≤ p < 4t` hold the repetition of `y`: the
first `repeatCount t K * K` of them are input position `(p - 2t) mod K`, the rest are the padding
constant `false`. Positions `p ≥ 4t` are proof position `p - 4t`, i.e. oracle position
`K + (p - 4t)`. -/
def bghsv2RouteTarget (x : List Bool) (T K t ell : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (p : Fin (4 * t + ell)) : Fin (K + ell) ⊕ Bool :=
  if hp : p.val < 2 * t then
    Sum.inr (bghsv2HatInput x T K t hL hK hKt (fun _ => false) ⟨p.val, by omega⟩)
  else if hp' : p.val < 4 * t then
    let q := p.val - 2 * t
    if hq : q < repeatCount t K * K then
      Sum.inl ⟨q % K, by
        have hmod : q % K < K := Nat.mod_lt _ hK
        exact Nat.lt_of_lt_of_le hmod (Nat.le_add_right _ _)
      ⟩
    else Sum.inr false
  else
    Sum.inl ⟨K + (p.val - 4 * t), by omega⟩

/-- `bghsv2RouteTarget` is correct: reading `(\hat y, π)` at `p` gives the same bit as reading
`(y, π)` at the routed target (or returning the constant). -/
theorem bghsv2RouteTarget_answer
    (x : List Bool) (T K t ell : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool)
    (pi : Fin ell → Bool) (p : Fin (4 * t + ell)) :
    (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) p =
      Sum.elim (Fin.append y pi) id (bghsv2RouteTarget x T K t ell hL hK hKt p) := by
  by_cases hp : p.val < 2 * t
  · let r : Fin (4 * t) := ⟨p.val, by omega⟩
    have hpidx : p = Fin.castAdd ell r := by
      apply Fin.ext
      rfl
    have hfirstY := congrFun
      (bghsv2HatInput_firstHalf x T K t hL hK hKt y)
      ⟨p.val, by omega⟩
    have hfirst0 := congrFun
      (bghsv2HatInput_firstHalf x T K t hL hK hKt (fun _ => false))
      ⟨p.val, by omega⟩
    have hsame : bghsv2HatInput x T K t hL hK hKt y r =
        bghsv2HatInput x T K t hL hK hKt (fun _ => false) r := by
      simpa [r, bghsv2FirstHalf] using hfirstY.trans hfirst0.symm
    calc
      (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) p =
          bghsv2HatInput x T K t hL hK hKt y r := by
            rw [hpidx, Fin.append_left]
      _ = bghsv2HatInput x T K t hL hK hKt (fun _ => false) r := hsame
      _ = Sum.elim (Fin.append y pi) id
          (bghsv2RouteTarget x T K t ell hL hK hKt p) := by
            simp [bghsv2RouteTarget, hp, r]
  · by_cases hp' : p.val < 4 * t
    · let q : Fin (2 * t) := ⟨p.val - 2 * t, by omega⟩
      let r : Fin (4 * t) := ⟨p.val, by omega⟩
      have hpidx : p = Fin.castAdd ell r := by
        apply Fin.ext
        rfl
      have hridx : r = Fin.cast (by omega : 2 * t + 2 * t = 4 * t)
          (Fin.natAdd (2 * t) q) := by
        apply Fin.ext
        dsimp [r, q]
        omega
      have hsecondY := congrFun
        (bghsv2HatInput_secondHalf x T K t hL hK hKt y) q
      have hsource :
          (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) p =
            bghsv2RepeatedInput t K hK hKt y q := by
        rw [hpidx, Fin.append_left, hridx]
        have hqfin :
            (Fin.cast (by omega : 2 * t + 2 * t = 4 * t)
              (Fin.natAdd (2 * t) q) : Fin (4 * t)) =
              ⟨2 * t + q.val, by omega⟩ := by
          apply Fin.ext
          rfl
        rw [hqfin]
        exact hsecondY
      by_cases hq : q.val < repeatCount t K * K
      · have hperiod :
            bghsv2RepeatedInput t K hK hKt y q =
              y (⟨q.val % K, Nat.mod_lt _ hK⟩ : Fin K) := by
          unfold bghsv2RepeatedInput paddedRepeat
          let j : Fin (repeatCount t K * K) := ⟨q.val, hq⟩
          have hidx :
              Fin.cast (Nat.add_sub_of_le (repeatCount_mul_le hK hKt)).symm q =
                Fin.castAdd (2 * t - repeatCount t K * K) j := by
            apply Fin.ext
            change q.val = j.val
            rfl
          rw [hidx, Fin.append_left]
          rfl
        have hq' : p.val - 2 * t < repeatCount t K * K := by
          exact hq
        calc
          (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) p =
              bghsv2RepeatedInput t K hK hKt y q := hsource
          _ = y ⟨q.val % K, Nat.mod_lt _ hK⟩ := hperiod
          _ = Sum.elim (Fin.append y pi) id
              (bghsv2RouteTarget x T K t ell hL hK hKt p) := by
            simp only [bghsv2RouteTarget, dite_eq_right hp, dite_eq_left hp', dite_eq_left hq']
            let iq : Fin K := ⟨q.val % K, Nat.mod_lt _ hK⟩
            have hidx :
                (⟨iq.val, by omega⟩ : Fin (K + ell)) = Fin.castAdd ell iq := by
              apply Fin.ext
              rfl
            rw [hidx]
            exact (Fin.append_left y pi iq).symm
      · have hpad : bghsv2RepeatedInput t K hK hKt y q = false := by
          unfold bghsv2RepeatedInput paddedRepeat
          let j : Fin (2 * t - repeatCount t K * K) :=
            ⟨q.val - repeatCount t K * K, by omega⟩
          have hidx :
              Fin.cast (Nat.add_sub_of_le (repeatCount_mul_le hK hKt)).symm q =
                Fin.natAdd (repeatCount t K * K) j := by
            apply Fin.ext
            change q.val = repeatCount t K * K + j.val
            dsimp [j]
            omega
          rw [hidx, Fin.append_right]
        have hq' : ¬ p.val - 2 * t < repeatCount t K * K := by
          exact hq
        calc
          (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) p =
              bghsv2RepeatedInput t K hK hKt y q := hsource
          _ = false := hpad
          _ = Sum.elim (Fin.append y pi) id
              (bghsv2RouteTarget x T K t ell hL hK hKt p) := by
                simp only [bghsv2RouteTarget, dite_eq_right hp, dite_eq_left hp', dite_eq_right hq']
                rfl
    · let q : Fin ell := ⟨p.val - 4 * t, by omega⟩
      have hpidx : p = Fin.natAdd (4 * t) q := by
        apply Fin.ext
        change p.val = 4 * t + q.val
        dsimp [q]
        omega
      have hsource :
          (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) p = pi q := by
        rw [hpidx, Fin.append_right]
      have hqidx :
          (⟨K + q.val, by omega⟩ : Fin (K + ell)) = Fin.natAdd K q := by
        apply Fin.ext
        rfl
      calc
        (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) p = pi q := hsource
        _ = Sum.elim (Fin.append y pi) id
            (bghsv2RouteTarget x T K t ell hL hK hKt p) := by
          simp only [bghsv2RouteTarget, dite_eq_right hp, dite_eq_right hp']
          have hqidx' :
              (⟨K + (p.val - 4 * t), by omega⟩ : Fin (K + ell)) =
                Fin.natAdd K q := by
            apply Fin.ext
            dsimp [q]
          change pi q = (Fin.append y pi) (Fin.natAdd K q)
          rw [Fin.append_right]

/-- The output wires of the routing circuit on a `w`-bit position `p`. The last wire is the tag
(`true` for a constant target); the first `w` wires are the payload: the encoded constant bit of
the frame for `p < 2t`, the input index `(p - 2t) mod K` (or the encoded padding bit `false`) for
`2t ≤ p < 4t`, and the oracle index `K + (p - 4t)` for `p ≥ 4t`. -/
def bghsv2RouteCircuitBits {x : List Bool} {T K t ell w : ℕ}
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t) :
    Fin (w + 1) → BoolCircuit w :=
  let p : Fin w → BoolCircuit w := fun i => .var i
  let first : Fin w → BoolCircuit w := fun b =>
    BoolCircuit.tableBit (4 * t + ell)
      (fun i => if hi : i.val < 2 * t then
        TaggedQueryTargetEncoding.alphabetEncode (bghsv2HatInput x T K t hL hK hKt (fun _ => false)
          ⟨i.val, by omega⟩) b
      else false) p
  let less2 := BoolCircuit.ltConstant p (2 * t)
  let less4 := if h : 4 * t < 2 ^ w then
      BoolCircuit.ltConstant p (4 * t) else .const true
  let second := BoolCircuit.and (BoolCircuit.not less2) less4
  let q2 := (BoolCircuit.rippleSub w p
    (BoolCircuit.constantBits (w := w) (m := w) (2 * t)) (.const false)).bits
  let inRepeat := BoolCircuit.ltConstant q2 (repeatCount t K * K)
  let qmod := BoolCircuit.modIter K (repeatCount t K) q2
  let inputIndex := BoolCircuit.muxBits inRepeat qmod
    (fun b => .const (TaggedQueryTargetEncoding.alphabetEncode false b))
  let q4 := (BoolCircuit.rippleSub w p
    (BoolCircuit.constantBits (w := w) (m := w) (4 * t)) (.const false)).bits
  let proofIndex := (BoolCircuit.rippleAdd w q4
    (BoolCircuit.constantBits (w := w) (m := w) K) (.const false)).bits
  let indexPayload := BoolCircuit.muxBits second inputIndex proofIndex
  let payload := BoolCircuit.muxBits less2 first
    (BoolCircuit.muxBits second indexPayload
      proofIndex)
  let tag := BoolCircuit.mux less2 (.const true)
    (BoolCircuit.mux second (BoolCircuit.not inRepeat) (.const false))
  Fin.lastCases tag payload

/-- The routing circuit of Lemma 7.5 as a `BinaryQueryCircuit` from positions of the `\hat M`
oracle (length `4t + ell`) to targets in the oracle `(y, π)` of length `K + ell`, with output
encoding `E`. -/
def bghsv2RouteCircuit {x : List Bool} {T K t ell w : ℕ}
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hN : 4 * t + ell ≤ 2 ^ w)
    (E : TaggedQueryTargetEncoding Bool (K + ell) w) :
    BinaryQueryCircuit Bool (K + ell) (4 * t + ell) w where
  inputFits := hN
  inputDefault := ⟨0, by omega⟩
  outputEncoding := E
  bits := bghsv2RouteCircuitBits (ell := ell) hL hK hKt

/-- The routing circuit computes `bghsv2RouteTarget`. -/
theorem bghsv2RouteCircuit_eval
    {x : List Bool} {T K t ell w : ℕ}
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hN : 4 * t + ell ≤ 2 ^ w)
    (E : TaggedQueryTargetEncoding Bool (K + ell) w)
      (p : Fin (4 * t + ell)) :
    (bghsv2RouteCircuit hL hK hKt hN E).eval p =
      bghsv2RouteTarget x T K t ell hL hK hKt p := by
  have htpos : 0 < t := lt_of_lt_of_le hK hKt
  have h2pow : 2 * t < 2 ^ w := by omega
  have hKpow : K < 2 ^ w := by omega
  have hrepeatpow : repeatCount t K * K < 2 ^ w := by
    have hrep := repeatCount_mul_le hK hKt
    omega
  let rho := natToDeBruijnBits w p.val
  let pbits : Fin w → BoolCircuit w := fun i => .var i
  let less2 := BoolCircuit.ltConstant pbits (2 * t)
  let less4 := if h : 4 * t < 2 ^ w then
      BoolCircuit.ltConstant pbits (4 * t) else .const true
  let second := BoolCircuit.and (BoolCircuit.not less2) less4
  let q2 := (BoolCircuit.rippleSub w pbits
    (BoolCircuit.constantBits (w := w) (m := w) (2 * t)) (.const false)).bits
  let inRepeat := BoolCircuit.ltConstant q2 (repeatCount t K * K)
  let qmod := BoolCircuit.modIter K (repeatCount t K) q2
  let inputIndex := BoolCircuit.muxBits inRepeat qmod
    (fun b => .const (TaggedQueryTargetEncoding.alphabetEncode false b))
  let q4 := (BoolCircuit.rippleSub w pbits
    (BoolCircuit.constantBits (w := w) (m := w) (4 * t)) (.const false)).bits
  let proofIndex := (BoolCircuit.rippleAdd w q4
    (BoolCircuit.constantBits (w := w) (m := w) K) (.const false)).bits
  let first : Fin w → BoolCircuit w := fun b =>
    BoolCircuit.tableBit (4 * t + ell)
      (fun i => if hi : i.val < 2 * t then
        TaggedQueryTargetEncoding.alphabetEncode (bghsv2HatInput x T K t hL hK hKt (fun _ => false)
          ⟨i.val, by omega⟩) b
      else false) pbits
  let indexPayload := BoolCircuit.muxBits second inputIndex proofIndex
  let payload := BoolCircuit.muxBits less2 first
    (BoolCircuit.muxBits second indexPayload
      (BoolCircuit.constantBits (w := w) (m := w) 0))
  let tag := BoolCircuit.mux less2 (.const true)
    (BoolCircuit.mux second (BoolCircuit.not inRepeat) (.const false))
  change E.decode (fun b =>
    ((bghsv2RouteCircuitBits (ell := ell) hL hK hKt b).eval rho)) = _
  have hpval : BinaryBits.value w (fun i => (pbits i).eval rho) = p.val := by
    have hpPow : p.val < 2 ^ w := lt_of_lt_of_le p.isLt hN
    change BinaryBits.value w rho = p.val
    rw [BinaryBits.value_eq_bitField]
    exact bitField_natToDeBruijnBits_full w p.val hpPow
  have hless2 := BoolCircuit.eval_ltConstant pbits (2 * t) h2pow rho
  rw [hpval] at hless2
  have hless2raw :
      (BoolCircuit.ltConstant pbits (2 * t)).eval rho =
        decide (p.val < 2 * t) := hless2
  have hless4raw : less4.eval rho = decide (p.val < 4 * t) := by
    by_cases h4 : 4 * t < 2 ^ w
    · have hless4def : less4 = BoolCircuit.ltConstant pbits (4 * t) := by
        simp only [less4, dite_eq_left h4]
      have h := BoolCircuit.eval_ltConstant pbits (4 * t) h4 rho
      rw [hpval] at h
      rw [hless4def]
      exact h
    · have hp4 : p.val < 4 * t := by omega
      have hconst : less4 = (.const true : BoolCircuit w) := by
        simp only [less4, dite_eq_right h4]
      rw [hconst]
      simp [BoolCircuit.eval, hp4]
  by_cases hp : p.val < 2 * t
  · have hless2' : less2.eval rho = true := by
      dsimp [less2]
      rw [hless2raw]
      simp [hp]
    have hfirst : (fun b => (first b).eval rho) =
        TaggedQueryTargetEncoding.alphabetEncode (bghsv2HatInput x T K t hL hK hKt (fun _ => false)
          ⟨p.val, by omega⟩) := by
      funext b
      dsimp [first]
      rw [BoolCircuit.tableBit_eval hN]
      simp [hp]
    have hbits :
        (fun b => (bghsv2RouteCircuitBits (ell := ell) hL hK hKt b).eval rho) =
          TaggedQueryTargetEncoding.encode (Alphabet := Bool) (N := K + ell)
            (Sum.inr (bghsv2HatInput x T K t hL hK hKt
              (fun _ => false) ⟨p.val, by omega⟩)) := by
      have hless2var :
          (BoolCircuit.ltConstant (fun i : Fin w => .var i) (2 * t)).eval rho = true := by
        simpa [less2, pbits] using hless2'
      have hless4var :
          (if h : 4 * t < 2 ^ w then
              (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t))
            else (.const true : BoolCircuit w)).eval rho =
            decide (p.val < 4 * t) := by
        by_cases h4 : 4 * t < 2 ^ w
        · have h := BoolCircuit.eval_ltConstant
              (fun i : Fin w => .var i) (4 * t) h4 rho
          rw [show BinaryBits.value w
              (fun i => ((.var i : BoolCircuit w).eval rho)) = p.val by
                simpa [pbits] using hpval] at h
          simpa only [dite_eq_left h4] using h
        · have hp4 : p.val < 4 * t := by omega
          simp only [dite_eq_right h4]
          simp [BoolCircuit.eval, hp4]
      funext b
      refine Fin.lastCases ?_ ?_ b
      · by_cases h4 : 4 * t < 2 ^ w
        · simp [bghsv2RouteCircuitBits,   hless2var,
              BoolCircuit.eval_mux,
            BoolCircuit.eval, h4, TaggedQueryTargetEncoding.encode]
        · simp [bghsv2RouteCircuitBits,   hless2var,
              BoolCircuit.eval_mux,
            BoolCircuit.eval, h4, TaggedQueryTargetEncoding.encode]
      · intro b
        by_cases h4 : 4 * t < 2 ^ w
        · simp [bghsv2RouteCircuitBits,   hless2var,
            BoolCircuit.muxBits,  BoolCircuit.eval_mux,
            BoolCircuit.eval, h4, TaggedQueryTargetEncoding.encode,
            TaggedQueryTargetEncoding.alphabetEncode]
          rw [BoolCircuit.tableBit_eval hN]
          simp [hp]
        · simp [bghsv2RouteCircuitBits,   hless2var,
            BoolCircuit.muxBits,  BoolCircuit.eval_mux,
            BoolCircuit.eval, h4, TaggedQueryTargetEncoding.encode,
            TaggedQueryTargetEncoding.alphabetEncode]
          rw [BoolCircuit.tableBit_eval hN]
          simp [hp]
    rw [hbits, TaggedQueryTargetEncoding.decode_encode]
    simp [bghsv2RouteTarget, hp]
  · have hless2' : less2.eval rho = false := by
      dsimp [less2]
      rw [hless2raw]
      simp [hp]
    by_cases hp' : p.val < 4 * t
    · have hless4' : less4.eval rho = true := by
        rw [hless4raw]
        simp [hp']
      have hqval : BinaryBits.value w (fun i => (q2 i).eval rho) =
          p.val - 2 * t := by
        dsimp [q2]
        have hsub := BinaryQueryCircuit.eval_subConstant_value pbits (2 * t) rho
          h2pow (by omega)
        rw [hpval] at hsub
        omega
      have hlessRep := BoolCircuit.eval_ltConstant q2
        (repeatCount t K * K) hrepeatpow rho
      rw [hqval] at hlessRep
      by_cases hq : p.val - 2 * t < repeatCount t K * K
      · have hmodval := BoolCircuit.eval_modIter_mod hKpow q2 rho (by
          rw [hqval]
          exact hq)
        have hmodbits :
            (fun i => (qmod i).eval rho) =
              natToDeBruijnBits w ((p.val - 2 * t) % K) := by
          have hv := hmodval
          rw [hqval] at hv
          have hb := BoolCircuit.natToDeBruijnBits_value
            (fun i => (qmod i).eval rho)
          rw [hv] at hb
          exact hb.symm
        have hin' : inRepeat.eval rho = true := by
          rw [hlessRep]
          simp [hq]
        have hsecond' : second.eval rho = true := by
          simp [second, BoolCircuit.eval, hless2', hless4']
        have hless2var :
            (BoolCircuit.ltConstant (fun i : Fin w => .var i) (2 * t)).eval rho = false := by
          simpa [less2, pbits] using hless2'
        have hless4var :
            (if h : 4 * t < 2 ^ w then
                (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t))
              else (.const true : BoolCircuit w)).eval rho = true := by
          have h := hless4raw
          simpa [less4, pbits, hp'] using h
        have hsecondvar :
            ((BoolCircuit.ltConstant (fun i : Fin w => .var i) (2 * t)).not.and
              (if h : 4 * t < 2 ^ w then
                  (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t))
              else (.const true : BoolCircuit w))).eval rho = true := by
          by_cases h4 : 4 * t < 2 ^ w
          · simp only [dite_eq_left h4] at hless4var ⊢
            simp [ BoolCircuit.eval, hless2var, hless4var]
          · simp only [dite_eq_right h4] at hless4var ⊢
            simp [ BoolCircuit.eval, hless2var]
        have hinvar :
            (BoolCircuit.ltConstant
              (BoolCircuit.rippleSub w (fun i => .var i)
                (BoolCircuit.constantBits (w := w) (m := w) (2 * t))
                (.const false)).bits (repeatCount t K * K)).eval rho = true := by
          simpa [inRepeat, q2, pbits] using hin'
        have hbits :
            (fun b => (bghsv2RouteCircuitBits (ell := ell) hL hK hKt b).eval rho) =
              TaggedQueryTargetEncoding.encode (Alphabet := Bool) (N := K + ell)
                (Sum.inl ⟨(p.val - 2 * t) % K, by
                  have := Nat.mod_lt (p.val - 2 * t) hK
                  omega⟩) := by
          have hinputIndex :
              (fun i => (inputIndex i).eval rho) =
                natToDeBruijnBits w ((p.val - 2 * t) % K) := by
            rw [BoolCircuit.eval_muxBits]
            funext i
            have hmodbit := congrFun hmodbits i
            simp [ hin',  hmodbit]
          funext b
          refine Fin.lastCases ?_ ?_ b
          · by_cases h4 : 4 * t < 2 ^ w
            · have h4eval :
                  (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t)).eval rho = true := by
                simpa only [dite_eq_left h4] using hless4var
              simp [bghsv2RouteCircuitBits,   hless2var,
                 h4eval,  hinvar,
                h4,
                BoolCircuit.eval_mux, BoolCircuit.eval,
                TaggedQueryTargetEncoding.encode]
            · simp [bghsv2RouteCircuitBits,   hless2var,
                  hinvar,
                h4,
                BoolCircuit.eval_mux, BoolCircuit.eval,
                TaggedQueryTargetEncoding.encode]
          · intro b
            by_cases h4 : 4 * t < 2 ^ w
            · have h4eval :
                  (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t)).eval rho = true := by
                simpa only [dite_eq_left h4] using hless4var
              have hmodbit := congrFun hmodbits b
              have hmodbit' :
                  (BoolCircuit.modIter K (repeatCount t K)
                    (BoolCircuit.rippleSub w (fun i => .var i)
                      (BoolCircuit.constantBits (w := w) (m := w) (2 * t))
                      (.const false)).bits b).eval rho =
                    natToDeBruijnBits w ((p.val - 2 * t) % K) b := by
                simpa [qmod, q2, pbits] using hmodbit
              simp [bghsv2RouteCircuitBits,   hless2var,
                 h4eval,  hinvar,
                hmodbit', h4, BoolCircuit.muxBits,
                BoolCircuit.eval_mux, BoolCircuit.eval,
                TaggedQueryTargetEncoding.indexEncode, TaggedQueryTargetEncoding.encode]
            · have hmodbit := congrFun hmodbits b
              have hmodbit' :
                  (BoolCircuit.modIter K (repeatCount t K)
                    (BoolCircuit.rippleSub w (fun i => .var i)
                      (BoolCircuit.constantBits (w := w) (m := w) (2 * t))
                      (.const false)).bits b).eval rho =
                    natToDeBruijnBits w ((p.val - 2 * t) % K) b := by
                simpa [qmod, q2, pbits] using hmodbit
              simp [bghsv2RouteCircuitBits,   hless2var,
                  hinvar,
                hmodbit', h4, BoolCircuit.muxBits,
                BoolCircuit.eval_mux, BoolCircuit.eval,
                TaggedQueryTargetEncoding.indexEncode, TaggedQueryTargetEncoding.encode]
        rw [hbits, TaggedQueryTargetEncoding.decode_encode]
        simp [bghsv2RouteTarget, hp, hp', hq]
      · have hlessRep' :
            (BoolCircuit.ltConstant q2 (repeatCount t K * K)).eval rho = false := by
          rw [hlessRep]
          simp [hq]
        have hin' : inRepeat.eval rho = false := by
          simpa [inRepeat] using hlessRep'
        have hsecond' : second.eval rho = true := by
          simp [second, BoolCircuit.eval, hless2', hless4']
        have hless2var :
            (BoolCircuit.ltConstant (fun i : Fin w => .var i) (2 * t)).eval rho = false := by
          simpa [less2, pbits] using hless2'
        have hless4var :
            (if h : 4 * t < 2 ^ w then
                (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t))
              else (.const true : BoolCircuit w)).eval rho = true := by
          have h := hless4raw
          simpa [less4, pbits, hp'] using h
        have hsecondvar :
            ((BoolCircuit.ltConstant (fun i : Fin w => .var i) (2 * t)).not.and
              (if h : 4 * t < 2 ^ w then
                  (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t))
              else (.const true : BoolCircuit w))).eval rho = true := by
          by_cases h4 : 4 * t < 2 ^ w
          · simp only [dite_eq_left h4] at hless4var ⊢
            simp [ BoolCircuit.eval, hless2var, hless4var]
          · simp only [dite_eq_right h4] at hless4var ⊢
            simp [ BoolCircuit.eval, hless2var]
        have hinvar :
            (BoolCircuit.ltConstant
              (BoolCircuit.rippleSub w (fun i => .var i)
                (BoolCircuit.constantBits (w := w) (m := w) (2 * t))
                (.const false)).bits (repeatCount t K * K)).eval rho = false := by
          simpa [inRepeat, q2, pbits] using hin'
        have hbits :
            (fun b => (bghsv2RouteCircuitBits (ell := ell) hL hK hKt b).eval rho) =
              TaggedQueryTargetEncoding.encode (Alphabet := Bool) (N := K + ell)
                (Sum.inr false) := by
          have hinputIndex :
              (fun i => (inputIndex i).eval rho) =
                TaggedQueryTargetEncoding.alphabetEncode false := by
            rw [BoolCircuit.eval_muxBits]
            funext i
            simp [ hin',  BoolCircuit.eval]
          funext b
          refine Fin.lastCases ?_ ?_ b
          · by_cases h4 : 4 * t < 2 ^ w
            · have h4eval :
                  (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t)).eval rho = true := by
                simpa only [dite_eq_left h4] using hless4var
              simp [bghsv2RouteCircuitBits,   hless2var,
                 h4eval,  hinvar,  h4,

                 BoolCircuit.eval_mux, BoolCircuit.eval,
                TaggedQueryTargetEncoding.encode]
            · simp [bghsv2RouteCircuitBits,   hless2var,
                  hinvar,  h4,

                 BoolCircuit.eval_mux, BoolCircuit.eval,
                TaggedQueryTargetEncoding.encode]
          · intro b
            by_cases h4 : 4 * t < 2 ^ w
            · have h4eval :
                  (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t)).eval rho = true := by
                simpa only [dite_eq_left h4] using hless4var
              simp [bghsv2RouteCircuitBits,   hless2var,
                 h4eval,  hinvar,  h4,
                 BoolCircuit.muxBits,
                 BoolCircuit.eval_mux, BoolCircuit.eval,
                TaggedQueryTargetEncoding.encode,
                TaggedQueryTargetEncoding.alphabetEncode]
            · simp [bghsv2RouteCircuitBits,   hless2var,
                  hinvar,  h4,
                 BoolCircuit.muxBits,
                 BoolCircuit.eval_mux, BoolCircuit.eval,
                TaggedQueryTargetEncoding.encode,
                TaggedQueryTargetEncoding.alphabetEncode]
        rw [hbits, TaggedQueryTargetEncoding.decode_encode]
        simp [bghsv2RouteTarget, hp, hp', hq]
    · have hless4' : less4.eval rho = false := by
        rw [hless4raw]
        simp [hp']
      have h4pow : 4 * t < 2 ^ w := by omega
      have hq4val : BinaryBits.value w (fun i => (q4 i).eval rho) =
          p.val - 4 * t := by
        dsimp [q4]
        have hsub := BinaryQueryCircuit.eval_subConstant_value pbits (4 * t) rho
          h4pow (by omega)
        rw [hpval] at hsub
        omega
      have hadd := BinaryQueryCircuit.eval_addConstant_value q4 K rho hKpow (by
        rw [hq4val]
        omega)
      have hproofval : BinaryBits.value w
          (fun i => (proofIndex i).eval rho) = K + (p.val - 4 * t) := by
        dsimp [proofIndex]
        rw [hq4val] at hadd
        omega
      have hproofbits :
          (fun i => (proofIndex i).eval rho) =
            TaggedQueryTargetEncoding.indexEncode (N := K + ell)
              ⟨K + (p.val - 4 * t), by omega⟩ := by
        have hb := BoolCircuit.natToDeBruijnBits_value
          (fun i => (proofIndex i).eval rho)
        rw [hproofval] at hb
        simpa [TaggedQueryTargetEncoding.indexEncode] using hb.symm
      have hbits :
          (fun b => (bghsv2RouteCircuitBits (ell := ell) hL hK hKt b).eval rho) =
            TaggedQueryTargetEncoding.encode (Alphabet := Bool) (N := K + ell)
              (Sum.inl ⟨K + (p.val - 4 * t), by omega⟩) := by
        have hless2var :
            (BoolCircuit.ltConstant (fun i : Fin w => .var i) (2 * t)).eval rho = false := by
          simpa [less2, pbits] using hless2'
        have hless4var :
            (if h : 4 * t < 2 ^ w then
                (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t))
              else (.const true : BoolCircuit w)).eval rho = false := by
          simpa [less4, pbits] using hless4'
        have hsecondvar :
            ((BoolCircuit.ltConstant (fun i : Fin w => .var i) (2 * t)).not.and
              (if h : 4 * t < 2 ^ w then
                  (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t))
                else (.const true : BoolCircuit w))).eval rho = false := by
          by_cases h4 : 4 * t < 2 ^ w
          · simp only [dite_eq_left h4] at hless4var ⊢
            simp [BoolCircuit.eval, hless2var, hless4var]
          · simp only [dite_eq_right h4] at hless4var ⊢
            exact (h4 h4pow).elim
        have h4 : 4 * t < 2 ^ w := h4pow
        have hless4fixed :
            (BoolCircuit.ltConstant (fun i : Fin w => .var i) (4 * t)).eval rho = false := by
          simpa only [dite_eq_left h4] using hless4var
        funext b
        refine Fin.lastCases ?_ ?_ b
        · simp [bghsv2RouteCircuitBits,
             hless2var,  hless4fixed,

            BoolCircuit.eval_mux, BoolCircuit.eval, h4,
            TaggedQueryTargetEncoding.encode]
        · intro b
          have hproofbit' :
              ((BoolCircuit.rippleAdd w
                (BoolCircuit.rippleSub w (fun i => .var i)
                  (BoolCircuit.constantBits (w := w) (m := w) (4 * t))
                  (.const false)).bits
                (BoolCircuit.constantBits (w := w) (m := w) K)
                (.const false)).bits b).eval rho =
                TaggedQueryTargetEncoding.indexEncode (N := K + ell)
                  ⟨K + (p.val - 4 * t), by omega⟩ b := by
            simpa [proofIndex, q4, pbits] using congrFun hproofbits b
          simp [bghsv2RouteCircuitBits,
             hless2var,  hless4fixed,
            hproofbit',
             BoolCircuit.muxBits,
            BoolCircuit.eval_mux, BoolCircuit.eval, h4,
            TaggedQueryTargetEncoding.encode]
      rw [hbits, TaggedQueryTargetEncoding.decode_encode]
      simp [bghsv2RouteTarget, hp, hp']

/-- The transported query circuit: the query circuit `Couter` of the `\hat M` verifier, composed
with the routing circuit, so that its targets lie in the oracle `(y, π)` of length `K + ell`. -/
def bghsv2TransportCircuit
    {x : List Bool} {T K t ell k w : ℕ}
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hN : 4 * t + ell < 2 ^ w)
    (Couter : BinaryQueryCircuit Bool (4 * t + ell) k w)
    (E : TaggedQueryTargetEncoding Bool (K + ell) w) :
    BinaryQueryCircuit Bool (K + ell) k w := by
  exact BinaryQueryCircuit.compose
    (bghsv2RouteCircuit hL hK hKt (le_of_lt hN) E) Couter
    (ℓ₂ := 0) (blockCount := 1)
      (⟨0, by omega⟩ : Fin 1) E

/-- Evaluation of the transported circuit: constant targets of `Couter` are kept, and oracle
targets are routed by `bghsv2RouteTarget`. -/
theorem bghsv2TransportCircuit_eval
    {x : List Bool} {T K t ell k w : ℕ}
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hN : 4 * t + ell < 2 ^ w)
    (Couter : BinaryQueryCircuit Bool (4 * t + ell) k w)
    (E : TaggedQueryTargetEncoding Bool (K + ell) w)
    (i : Fin k) :
    (bghsv2TransportCircuit hL hK hKt hN Couter E).eval i =
      match Couter.eval i with
      | Sum.inr a => Sum.inr a
      | Sum.inl p => bghsv2RouteTarget x T K t ell hL hK hKt p := by
  have hKell : K + ell < 2 ^ w := by omega
  have hBool : Fintype.card Bool < 2 ^ w := by
    have : Fintype.card Bool = 2 := Fintype.card_bool
    omega
  have hKell0 : K + ell + 1 * 0 < 2 ^ w := by simpa using hKell
  unfold bghsv2TransportCircuit
  rw [BinaryQueryCircuit.eval_compose
    (bghsv2RouteCircuit hL hK hKt (le_of_lt hN) E) Couter hKell hN hBool hKell0
    (ℓ₂ := 0) (blockCount := 1) (⟨0, by omega⟩ : Fin 1) E i]
  cases hq : Couter.eval i with
  | inr a => simp [BinaryQueryCircuit.composedTarget, hq]
  | inl p =>
      simp [BinaryQueryCircuit.composedTarget, hq,
        bghsv2RouteCircuit_eval hL hK hKt (le_of_lt hN) E p]
      cases hr : bghsv2RouteTarget x T K t ell hL hK hKt p <;>
        simp []

/-- The answers of the routing circuit on `(y, π)` are the bits of `(\hat y, π)`. -/
theorem bghsv2RouteCircuit_answers
    {x : List Bool} {T K t ell w : ℕ}
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hN : 4 * t + ell ≤ 2 ^ w)
    (E : TaggedQueryTargetEncoding Bool (K + ell) w)
    (y : Fin K → Bool) (pi : Fin ell → Bool) (p : Fin (4 * t + ell)) :
    machineSpecQueryAnswers (Fin.append y pi)
        (bghsv2RouteCircuit hL hK hKt hN E).toMachine p =
      (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) p := by
  change Sum.elim (Fin.append y pi) id
      ((bghsv2RouteCircuit hL hK hKt hN E).eval p) = _
  rw [bghsv2RouteCircuit_eval hL hK hKt hN E p]
  exact (bghsv2RouteTarget_answer x T K t ell hL hK hKt y pi p).symm

/-- **Query transport for Lemma 7.5.** The transported circuit, read on `(y, π)`, returns the same
answers as `Couter` read on `(\hat y, π)`, where `\hat y = bghsv2HatInput x T K t … y`. -/
theorem bghsv2TransportCircuit_queryAnswers
    {x : List Bool} {T K t ell k w : ℕ}
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hN : 4 * t + ell < 2 ^ w)
    (Couter : BinaryQueryCircuit Bool (4 * t + ell) k w)
    (E : TaggedQueryTargetEncoding Bool (K + ell) w)
    (y : Fin K → Bool) (pi : Fin ell → Bool) (i : Fin k) :
    machineSpecQueryAnswers
        (Fin.append y pi)
        (bghsv2TransportCircuit hL hK hKt hN Couter E).toMachine i =
      machineSpecQueryAnswers
        (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi) Couter.toMachine i := by
  have htail : Fin (1 * 0) → Bool := fun i => Fin.elim0 i
  have hpi : ∀ u : Fin 0, (fun _ : Fin 0 => false) u = htail
      (BinaryQueryCircuit.blockIndex (⟨0, by omega⟩ : Fin 1) u) := by
    intro u
    exact Fin.elim0 u
  have hKell : K + ell < 2 ^ w := by omega
  have hBool : Fintype.card Bool < 2 ^ w := by
    have : Fintype.card Bool = 2 := Fintype.card_bool
    omega
  have hcomp := BinaryQueryCircuit.queryAnswers_compose
    (bghsv2RouteCircuit hL hK hKt (le_of_lt hN) E) Couter hKell hN hBool
    hKell (ℓ₂ := 0) (blockCount := 1) (⟨0, by omega⟩ : Fin 1) E
    (Fin.append y pi) (fun _ : Fin 0 => false) htail hpi i
  have hroute :
      machineSpecQueryAnswers (Fin.append y pi)
          (bghsv2RouteCircuit hL hK hKt (le_of_lt hN) E).toMachine =
        Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi := by
    funext p
    exact bghsv2RouteCircuit_answers hL hK hKt (le_of_lt hN) E y pi p
  have horacle :
      Fin.append (Fin.append y pi) htail = Fin.append y pi := by
    funext q
    refine Fin.addCases ?_ ?_ q
    · intro q
      simp only [Fin.append_left]
      have hq : Fin.castAdd (1 * 0) q = q := by
        apply Fin.ext
        rfl
      rw [hq]
    · intro q
      exact Fin.elim0 q
  have horacleHat :
      Fin.append (Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi)
          (fun _ : Fin 0 => false) =
        Fin.append (bghsv2HatInput x T K t hL hK hKt y) pi := by
    funext q
    refine Fin.addCases ?_ ?_ q
    · intro q
      simp only [Fin.append_left]
      have hq : Fin.castAdd 0 q = q := by
        apply Fin.ext
        rfl
      rw [hq]
    · intro q
      exact Fin.elim0 q
  rw [horacle] at hcomp
  simpa [horacleHat, bghsv2TransportCircuit, hroute, machineSpecAppendOracle] using hcomp

end
end
end PCP.BGHSV05
