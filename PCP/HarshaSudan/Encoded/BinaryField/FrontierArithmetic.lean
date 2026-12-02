import PCP.HarshaSudan.BinaryField.Polynomial
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import Mathlib.FieldTheory.Finite.Basic

/-! Modular multiplication and inversion for Frontier binary coefficient words. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open Polynomial

open Cslib.AffineDisperser.Li Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPolyTrim_computableInPolyTime : ComputableInPolyTime polyTrim encBits encBits := by
  have htrim (w : List Bool) : polyTrim w = w.take (w.length - w.reverse.idxOf true) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih =>
      cases b
      · rw [polyTrim_append_false, ih]
        simp only [List.length_append, List.length_singleton, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.idxOf_cons]
        simp
      · simp [polyTrim_append_true, List.idxOf_cons]
  have hrev := bitsToList.comp bitsReverse
  have hi := idxOfWithInput hrev (const true)
  exact (bitsTakeWithInput id' (unary_sub' length_bits hi)).of_enc_eq
    fun w => congrArg encBits (htrim w)

open Cslib.AffineDisperser.Li Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPolyAdd_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => polyAdd p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have hx := fst encBits encBits
  have hy := snd encBits encBits
  have hn := unary_max.comp ((length_bits.comp hx).prod (length_bits.comp hy))
  have hi := snd input encUnary
  have hp := fst input encUnary
  have ha := bitsGetDWithInput (hx.comp hp) hi false
  have hb := bitsGetDWithInput (hy.comp hp) hi false
  have hs := mapToBitsWithInput (f := fun (p : List Bool × List Bool) i =>
    p.1.getD i false ^^ p.2.getD i false) (range.comp hn) (bool_xor.comp (ha.prod hb))
  exact (frontierPolyTrim_computableInPolyTime.comp hs).of_enc_eq fun _ => rfl

open Cslib.AffineDisperser.Li Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPolyMul_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => polyMul p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  let coeff := Turing.MultiTapeTM.encPair input encUnary
  have hx := fst encBits encBits
  have hy := snd encBits encBits
  have hk := snd input encUnary
  have hp := fst coeff encUnary
  have hi := snd coeff encUnary
  have hxy := hp.fst'
  have hleft := bitsGetDWithInput hxy.fst' hi false
  have hright := bitsGetDWithInput hxy.snd' (unary_sub' hp.snd' hi) false
  have hterms := mapToBitsWithInput (f := fun (p : (List Bool × List Bool) × ℕ) i =>
    p.1.1.getD i false && p.1.2.getD (p.2 - i) false)
    (range.comp (unary_add' hk (const 1))) (bool_and' hleft hright)
  have hcoeff := bitsFoldlWithInput Bool.xor hterms (const false)
  have hrange := range.comp (unary_add' (length_bits.comp hx) (length_bits.comp hy))
  have hprod := mapToBitsWithInput (f := fun (p : List Bool × List Bool) k =>
    ((List.range (k + 1)).map fun i => p.1.getD i false && p.2.getD (k - i) false).foldl
      Bool.xor false) hrange hcoeff
  have hempty := bool_or.comp ((bitsIsEmpty.comp hx).prod (bitsIsEmpty.comp hy))
  have h := ComputableInPolyTime.ite hempty (const []) (frontierPolyTrim_computableInPolyTime.comp hprod)
  exact h.of_enc_eq fun _ => by simp [polyMul, List.foldl_map, Function.comp_def]

open Cslib.AffineDisperser.Li Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPolyMod_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => polyMod p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let step (b r : List Bool) := (polyDivModStep b ([], r)).2
  have hstep : ComputableInPolyTime (fun p : List Bool × List Bool => step p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
    have hb := fst encBits encBits
    have hr := frontierPolyTrim_computableInPolyTime.comp (snd encBits encBits)
    have hbl := length_bits.comp hb
    have hrl := length_bits.comp hr
    have hguard := bool_or.comp ((unary_lt' hrl hbl).prod (bitsIsEmpty.comp hb))
    have hshift := (bitsReplicate false).comp (unary_sub' hrl hbl)
    have hsub := frontierPolyAdd_computableInPolyTime.comp (hr.prod (bitsAppend hshift hb))
    exact (ComputableInPolyTime.ite hguard hr hsub).of_enc_eq fun _ => by
      simp only [step, polyDivModStep, Function.comp_apply]
      split <;> rfl
  have h := iterateWith_of_bounded_growth (step := step)
    (frontierPolyTrim_computableInPolyTime.comp (snd encBits encBits))
    (length_bits.comp (fst encBits encBits))
    (frontierPolyTrim_computableInPolyTime.comp (fst encBits encBits)) hstep (.const 0)
    (fun p r => by
      simp only [encBits_apply, Nat.add_zero, Function.comp_apply, step, polyDivModStep]
      split
      · exact length_polyTrim_le r
      · rename_i hguard
        have hb : (polyTrim p.2).length ≤ (polyTrim r).length := by
          by_contra! hlt
          simp [hlt] at hguard
        refine (length_polyAdd_le _ _).trans ?_
        have hr := length_polyTrim_le r
        simp only [List.length_append, List.length_replicate]
        omega)
  refine h.of_enc_eq fun ⟨a, b⟩ => ?_
  have hcomm : Function.Semiconj (Prod.snd : List Bool × List Bool → List Bool)
      (polyDivModStep (polyTrim b)) (step (polyTrim b)) := by
    rintro ⟨q, r⟩
    simp only [step, polyDivModStep]
    split <;> rfl
  exact congrArg encBits (hcomm.iterate_right a.length ([], polyTrim a))

open Cslib Cslib.AffineDisperser.Li in
theorem frontierPolyOfBits_eq_decode (w : List Bool) : polyOfBits w = decode w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [polyOfBits_cons, decode, ih]
    cases b <;> simp [bit, mul_comm]

open Cslib Cslib.AffineDisperser.Li in
theorem frontierRemainder_length_le (lower w : List Bool) :
    (polyMod w (lower ++ [true])).length ≤ lower.length := by
  have hm : polyOfBits (lower ++ [true]) = modulus lower := by
    rw [frontierPolyOfBits_eq_decode, decode_append]
    simp [modulus, decode, bit, add_comm]
  have hne : polyOfBits (lower ++ [true]) ≠ 0 := hm ▸ (modulus_monic lower).ne_zero
  have h := (polyOfBits_polyDivMod_spec (a := w) hne).2.1
  have hb := length_polyTrim_le (lower ++ [true])
  simp only [List.length_append, List.length_singleton] at hb
  omega

theorem decode_eq_of_mk_eq_of_length {lower a b : List Bool}
    (ha : a.length ≤ lower.length) (hb : b.length ≤ lower.length)
    (h : AdjoinRoot.mk (modulus lower) (decode a) = AdjoinRoot.mk (modulus lower) (decode b)) :
    decode a = decode b := by
  have hsmall {w : List Bool} (hw : w.length ≤ lower.length) :
      decode w %ₘ modulus lower = decode w := by
    apply (modByMonic_eq_self_iff (modulus_monic lower)).mpr
    rw [modulus_degree]
    exact (degree_decode_lt w).trans_le (by exact_mod_cast hw)
  have hpoly := congrArg (AdjoinRoot.modByMonicHom (modulus_monic lower)) h
  rwa [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, hsmall ha, hsmall hb] at hpoly

open Cslib Cslib.AffineDisperser.Li in
theorem frontierRemainder_decode (lower w : List Bool) :
    decode (polyMod w (lower ++ [true])) = decode w %ₘ modulus lower := by
  have hm : polyOfBits (lower ++ [true]) = modulus lower := by
    rw [frontierPolyOfBits_eq_decode, decode_append]
    simp [modulus, decode, bit, add_comm]
  have hne : polyOfBits (lower ++ [true]) ≠ 0 := hm ▸ (modulus_monic lower).ne_zero
  obtain ⟨he, hl, _, _⟩ := polyOfBits_polyDivMod_spec (a := w) hne
  have hr := congrArg (AdjoinRoot.mk (modulus lower)) he
  simp only [hm, map_mul, map_add, AdjoinRoot.mk_self, mul_zero, zero_add,
    frontierPolyOfBits_eq_decode] at hr
  have h := congrArg (AdjoinRoot.modByMonicHom (modulus_monic lower)) hr
  rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk] at h
  have hlen : (polyMod w (lower ++ [true])).length ≤ lower.length := by
    have hb := length_polyTrim_le (lower ++ [true])
    simp only [List.length_append, List.length_singleton] at hb
    omega
  have hd := degree_decode_lt (polyMod w (lower ++ [true]))
  rw [(modByMonic_eq_self_iff (modulus_monic lower)).mpr
    (by rw [modulus_degree]; exact hd.trans_le (by exact_mod_cast hlen))] at h
  exact h

theorem mk_mod (lower : List Bool) (f : Polynomial (ZMod 2)) :
    AdjoinRoot.mk (modulus lower) (f %ₘ modulus lower) =
      AdjoinRoot.mk (modulus lower) f := by
  apply (AdjoinRoot.mk_eq_mk).mpr
  rw [modByMonic_eq_sub_mul_div]
  simp only [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem decode_zero_run (k : ℕ) :
    decode (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, decode]
    simp [bit, ih]

open Cslib.AffineDisperser.Li in
/-- Multiply two inner-field coefficient words and reduce modulo the monic modulus. -/
def frontierGraphModularMul (lower a b : List Bool) : List Bool :=
  polyMod (polyMul a b) (lower ++ [true])

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphModularMul_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      frontierGraphModularMul p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)) encBits := by
  let operands := Turing.MultiTapeTM.encPair encBits encBits
  have hp := frontierPolyMul_computableInPolyTime.comp (snd encBits operands)
  have hm := bitsAppend (fst encBits operands) (const [true])
  exact (frontierPolyMod_computableInPolyTime.comp (hp.prod hm)).of_enc_eq fun _ => rfl

/-- One square-and-multiply step for inversion in the binary quotient. -/
def frontierInverseStep (lower x r : List Bool) : List Bool :=
  frontierGraphModularMul lower (frontierGraphModularMul lower r r) x

/-- Raise a binary coefficient word to the inverse exponent using a linear number of steps. -/
def frontierModularInverse (lower x : List Bool) : List Bool :=
  let r := (frontierInverseStep lower x)^[lower.length - 1] [true]
  frontierGraphModularMul lower r r

attribute [local irreducible] frontierGraphModularMul

/-- Read the coefficient word at a zero-based index in a flat field tape. -/
def frontierFieldSlot (width : ℕ) (tape : List Bool) (index : ℕ) : List Bool :=
  (tape.drop (width * index)).take width

theorem frontierFieldSlot_length_of_flat (outer point : List Bool) (m i : ℕ)
    (hpoint : point.length = m * outer.length) (hi : i < m) :
    (frontierFieldSlot outer.length point i).length = outer.length := by
  have hbound : i * outer.length + outer.length ≤ point.length := by
    calc
      i * outer.length + outer.length = (i + 1) * outer.length := by ring
      _ ≤ m * outer.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
      _ = point.length := hpoint.symm
  simp [frontierFieldSlot, hpoint, Nat.mul_comm outer.length i]
  omega

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierFieldSlot_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => frontierFieldSlot p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encBits encUnary)) encBits := by
  let args := Turing.MultiTapeTM.encPair encBits encUnary
  have hw := fst encUnary args
  have ha := snd encUnary args
  exact bitsTakeWithInput (bitsDropWithInput ha.fst' (unary_mul' hw ha.snd')) hw

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.AffineDisperser.Li in
theorem frontierLagrangePower_computableInPolyTime :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ =>
      (frontierGraphModularMul p.1.1 p.1.2)^[p.2] [true])
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encUnary) encBits := by
  let fields := Turing.MultiTapeTM.encPair encBits encBits
  let input := Turing.MultiTapeTM.encPair fields encBits
  have hstep : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        frontierGraphModularMul p.1.1 p.1.2 p.2) input encBits :=
    frontierGraphModularMul_computableInPolyTime.comp
      ((fst fields encBits).fst'.prod ((fst fields encBits).snd'.prod (snd fields encBits)))
  exact iterateWith_of_bounded_growth
    (step := fun p => frontierGraphModularMul p.1 p.2) (encState := encBits)
    (fst fields encUnary) (snd fields encUnary) (const (encOut := encBits) [true]) hstep
    (length_bits.comp (fst fields encUnary).fst').polyBounded_length (fun p state => by
      simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply]
      unfold frontierGraphModularMul
      exact (frontierRemainder_length_le p.1.1 _).trans (Nat.le_add_left _ _))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierInverseStep_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => frontierInverseStep p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits) encBits) encBits := by
  let args := Turing.MultiTapeTM.encPair encBits encBits
  have hp := fst args encBits
  have hr := snd args encBits
  have hsq := frontierGraphModularMul_computableInPolyTime.comp (hp.fst'.prod (hr.prod hr))
  exact frontierGraphModularMul_computableInPolyTime.comp (hp.fst'.prod (hsq.prod hp.snd'))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierModularInverse_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierModularInverse p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let args := Turing.MultiTapeTM.encPair encBits encBits
  have h := fst encBits encBits
  have hn := unary_sub' (length_bits.comp h) (const 1)
  have hr := iterateWith_of_bounded_growth (step := fun p => frontierInverseStep p.1 p.2)
    (id' (encIn := args)) hn
    (const (encOut := encBits) [true]) frontierInverseStep_computableInPolyTime
    (length_bits.comp h).polyBounded_length (fun p r => by
      simp only [encBits_apply, encUnary_apply, List.length_replicate, Function.comp_apply,
        frontierInverseStep]
      unfold frontierGraphModularMul
      exact (frontierRemainder_length_le p.1 _).trans (Nat.le_add_left _ _))
  exact frontierGraphModularMul_computableInPolyTime.comp (h.prod (hr.prod hr))

open Cslib Cslib.AffineDisperser.Li in
theorem frontierGraphModularMul_reflect (lower a b : List Bool) :
    AdjoinRoot.mk (modulus lower) (decode (frontierGraphModularMul lower a b)) =
      AdjoinRoot.mk (modulus lower) (decode a) * AdjoinRoot.mk (modulus lower) (decode b) := by
  unfold frontierGraphModularMul
  rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul]

theorem frontierGraphModularMul_length_le (lower a b : List Bool) :
    (frontierGraphModularMul lower a b).length ≤ lower.length := by
  unfold frontierGraphModularMul
  exact frontierRemainder_length_le _ _

theorem frontierLagrangePower_reflect (lower x : List Bool) (n : ℕ) :
    AdjoinRoot.mk (modulus lower) (decode ((frontierGraphModularMul lower x)^[n] [true])) =
      (AdjoinRoot.mk (modulus lower) (decode x)) ^ n := by
  induction n with
  | zero => simp [decode, bit]
  | succ n ih =>
    rw [Function.iterate_succ_apply', frontierGraphModularMul_reflect, ih, pow_succ, mul_comm]

open Cslib Cslib.AffineDisperser.Li in
theorem frontierModularInverse_pow (lower x : List Bool) :
    AdjoinRoot.mk (modulus lower) (decode (frontierModularInverse lower x)) =
      (AdjoinRoot.mk (modulus lower) (decode x)) ^ (2 ^ lower.length - 2) := by
  let φ := AdjoinRoot.mk (modulus lower)
  have hmul (a b : List Bool) :
      φ (decode (frontierGraphModularMul lower a b)) = φ (decode a) * φ (decode b) :=
    frontierGraphModularMul_reflect lower a b
  have hp (n : ℕ) : φ (decode ((frontierInverseStep lower x)^[n] [true])) =
      (φ (decode x)) ^ (2 ^ n - 1) := by
    induction n with
    | zero => simp [φ, decode, bit]
    | succ n ih =>
      rw [Function.iterate_succ_apply', frontierInverseStep, hmul, hmul, ih]
      have hn : 0 < 2 ^ n := by positivity
      rw [← pow_add, ← pow_succ]
      congr 1
      rw [Nat.pow_succ]
      omega
  change φ (decode (frontierModularInverse lower x)) = _
  rw [frontierModularInverse, hmul, hp, ← pow_add]
  congr 1
  cases lower with
  | nil => decide
  | cons b bs =>
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hpos : 0 < 2 ^ bs.length := by positivity
    rw [Nat.pow_succ]
    omega

/-- Fermat inversion in the binary quotient field. -/
theorem quotient_pow_card_sub_two (lower x : List Bool)
    [Fact (Irreducible (modulus lower))]
    (hdegree : 0 < lower.length)
    (hx : AdjoinRoot.mk (modulus lower) (decode x) ≠ 0) :
    (AdjoinRoot.mk (modulus lower) (decode x)) ^ (2 ^ lower.length - 2) =
      (AdjoinRoot.mk (modulus lower) (decode x))⁻¹ := by
  have hpzero : modulus lower ≠ 0 := (modulus_monic lower).ne_zero
  let : Fintype (AdjoinRoot (modulus lower)) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hpzero).basis
  have hnatDegree : (modulus lower).natDegree = lower.length :=
    Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)
  have hfinrank : Module.finrank (ZMod 2) (AdjoinRoot (modulus lower)) =
      lower.length := by
    rw [(AdjoinRoot.powerBasis hpzero).finrank,
      AdjoinRoot.powerBasis_dim, hnatDegree]
  have hcard : Fintype.card (AdjoinRoot (modulus lower)) =
      2 ^ lower.length := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hfinrank]
    norm_num
  have hq : 2 ≤ 2 ^ lower.length := by
    have h := Nat.one_lt_pow hdegree.ne' (by decide : 1 < 2)
    omega
  have hpow := FiniteField.pow_card_sub_one_eq_one
    (AdjoinRoot.mk (modulus lower) (decode x)) hx
  rw [hcard] at hpow
  have hsplit : 2 ^ lower.length - 1 =
      (2 ^ lower.length - 2) + 1 := by omega
  rw [hsplit, pow_succ] at hpow
  exact eq_inv_of_mul_eq_one_left hpow

theorem frontierModularInverse_reflect (lower x : List Bool)
    [Fact (Irreducible (modulus lower))]
    (hdegree : 0 < lower.length)
    (hx : AdjoinRoot.mk (modulus lower) (decode x) ≠ 0) :
    AdjoinRoot.mk (modulus lower) (decode (frontierModularInverse lower x)) =
      (AdjoinRoot.mk (modulus lower) (decode x))⁻¹ :=
  (frontierModularInverse_pow lower x).trans (quotient_pow_card_sub_two lower x hdegree hx)

open Cslib.AffineDisperser.Li in
theorem decode_frontierPolyAdd (a b : List Bool) :
    decode (polyAdd a b) = decode a + decode b := by
  rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]

end PCP.HarshaSudan.BinaryPolynomial
