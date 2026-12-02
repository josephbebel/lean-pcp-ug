import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import PCP.HarshaSudan.BinaryField.PrimitiveOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

namespace PCP.HarshaSudan.BinaryPolynomial

open Polynomial

theorem hasPrimitiveOrder_remainders (lower : List Bool) :
    hasPrimitiveOrder lower = true ↔
      Polynomial.X ^ (2 ^ lower.length - 1) %ₘ modulus lower = 1 %ₘ modulus lower ∧
      ∀ k, 1 ≤ k → k < 2 ^ lower.length - 1 →
        Polynomial.X ^ k %ₘ modulus lower ≠ 1 %ₘ modulus lower := by
  simp only [hasPrimitiveOrder, Bool.and_eq_true, isEqual_eq_true_iff,
    decode_powMod, pow_zero, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff]
  constructor
  · rintro ⟨hperiod, hscan⟩
    refine ⟨hperiod, ?_⟩
    intro k hk hkperiod heq
    rcases hscan k hkperiod with hzero | hne
    · omega
    · apply hne
      apply (isEqual_eq_true_iff _ _).mpr
      rw [decode_powMod, decode_powMod, pow_zero]
      exact heq
  · rintro ⟨hperiod, hscan⟩
    refine ⟨hperiod, ?_⟩
    intro k hkperiod
    by_cases hk : k = 0
    · exact Or.inl hk
    · apply Or.inr
      intro heq
      apply hscan k (by omega) hkperiod
      have h := (isEqual_eq_true_iff _ _).mp heq
      rw [decode_powMod, decode_powMod, pow_zero] at h
      exact h
open Cslib.AffineDisperser.Li in
/-- Compare a residue with the constant one in the quotient. -/
def frontierOrderOne (lower residue : List Bool) : Bool :=
  (polyAdd residue (polyMod [true] (lower ++ [true]))).isEmpty

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierOrderOne_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierOrderOne p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBool := by
  have hd := bitsAppend (fst encBits encBits) (const [true])
  have ho := frontierPolyMod_computableInPolyTime.comp ((const [true]).prod hd)
  exact (bitsIsEmpty.comp (frontierPolyAdd_computableInPolyTime.comp
    ((snd encBits encBits).prod ho))).of_enc_eq fun _ => rfl

open Cslib.AffineDisperser.Li in
/-- Advance the residue by one power of the root and record whether one was seen too early. -/
def frontierOrderStep (lower : List Bool) (state : List Bool × Bool) : List Bool × Bool :=
  (polyMod (false :: state.1) (lower ++ [true]),
    state.2 && !frontierOrderOne lower state.1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierOrderStep_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool × Bool => frontierOrderStep p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBool))
      (Turing.MultiTapeTM.encPair encBits encBool) := by
  let state := Turing.MultiTapeTM.encPair encBits encBool
  have hd := fst encBits state
  have hs := snd encBits state
  have hmod := bitsAppend hd (const [true])
  have hshift := bitsCons (const false) hs.fst'
  have hr := frontierPolyMod_computableInPolyTime.comp (hshift.prod hmod)
  have hone := frontierOrderOne_computableInPolyTime.comp (hd.prod hs.fst')
  exact hr.prod (bool_and' hs.snd' (bool_not.comp hone))

open Cslib.AffineDisperser.Li in
/-- Test the order of the quotient root up to a supplied bound on the number of residues. -/
def frontierPrimitiveOrder (lower : List Bool) (bound : ℕ) : Bool :=
  let count := min bound (2 ^ lower.length)
  let initial := (polyMod [false, true] (lower ++ [true]), true)
  let state := (frontierOrderStep lower)^[count - 2] initial
  !lower.isEmpty && decide (2 ≤ count) && state.2 && frontierOrderOne lower state.1

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.AffineDisperser.Li in
theorem frontierPrimitiveOrder_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierPrimitiveOrder p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encBool := by
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  let state := Turing.MultiTapeTM.encPair encBits encBool
  have hd := fst encBits encUnary
  have hl := length_bits.comp hd
  have hn := binary_min_unary' (snd encBits encUnary) (binary_pow' (const 2) hl)
  have hcount := unary_sub' hn (const 2)
  have hmod := bitsAppend hd (const [true])
  have hinit := (frontierPolyMod_computableInPolyTime.comp ((const [false, true]).prod hmod)).prod
    (const (encOut := encBool) true)
  have hb := unary_add' (unary_mul' (const 2) hl) (const 2)
  have hscan : ComputableInPolyTime
      (fun p : List Bool × ℕ => (frontierOrderStep p.1)^[min p.2 (2 ^ p.1.length) - 2]
        (polyMod [false, true] (p.1 ++ [true]), true)) input state :=
    iterateWith_of_bounded_growth hd hcount hinit frontierOrderStep_computableInPolyTime
      hb.polyBounded_length (fun ⟨lower, _⟩ s => by
        simp only [state, Turing.MultiTapeTM.length_encPair, encBits_apply, encBool_apply,
          Turing.MultiTapeTM.encUnary_apply, List.length_replicate, List.length_singleton,
          Function.comp_apply, frontierOrderStep]
        have h := frontierRemainder_length_le lower (false :: s.1)
        omega)
  have hne := bool_not.comp (bitsIsEmpty.comp hd)
  have hlarge := unary_le' (const 2) hn
  have hone := frontierOrderOne_computableInPolyTime.comp (hd.prod hscan.fst')
  exact (bool_and' (bool_and' (bool_and' hne hlarge) hscan.snd') hone).of_enc_eq fun _ => rfl

open Cslib Cslib.AffineDisperser.Li in
theorem frontierOrderOne_iff (lower residue : List Bool) :
    frontierOrderOne lower residue = true ↔ decode residue = 1 %ₘ modulus lower := by
  rw [frontierOrderOne, List.isEmpty_iff, ← polyTrim_polyAdd, polyTrim_eq_nil_iff,
    polyOfBits_polyAdd, frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode,
    frontierRemainder_decode]
  have hone : decode [true] = (1 : Polynomial (ZMod 2)) := by simp [decode, bit]
  rw [hone]
  exact CharTwo.add_eq_zero

open Cslib.AffineDisperser.Li in
theorem frontierOrderIter_spec (lower : List Bool) (i : ℕ) :
    let state := (frontierOrderStep lower)^[i] (polyMod [false, true] (lower ++ [true]), true)
    decode state.1 = Polynomial.X ^ (i + 1) %ₘ modulus lower ∧
      (state.2 = true ↔ ∀ j, 1 ≤ j → j ≤ i →
        Polynomial.X ^ j %ₘ modulus lower ≠ 1 %ₘ modulus lower) := by
  induction i with
  | zero =>
    simp [frontierRemainder_decode, decode, bit]
    omega
  | succ i ih =>
    let s := (frontierOrderStep lower)^[i] (polyMod [false, true] (lower ++ [true]), true)
    obtain ⟨hr, hg⟩ := ih
    change decode s.1 = _ at hr
    change s.2 = true ↔ _ at hg
    rw [Function.iterate_succ_apply']
    change decode (polyMod (false :: s.1) (lower ++ [true])) = _ ∧
      ((s.2 && !frontierOrderOne lower s.1) = true ↔ _)
    constructor
    · rw [frontierRemainder_decode]
      simp [decode, bit]
      rw [hr, Polynomial.mul_modByMonic]
      have hsmall : (Polynomial.X ^ (i + 1) %ₘ modulus lower) %ₘ modulus lower =
          Polynomial.X ^ (i + 1) %ₘ modulus lower :=
        (Polynomial.modByMonic_eq_self_iff (modulus_monic lower)).mpr
          (Polynomial.degree_modByMonic_lt _ (modulus_monic lower))
      rw [hsmall, ← Polynomial.mul_modByMonic Polynomial.X (Polynomial.X ^ (i + 1))
        (modulus lower), mul_comm, pow_succ Polynomial.X (i + 1)]
    · rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, frontierOrderOne_iff, hr, hg]
      constructor
      · rintro ⟨hprev, hlast⟩ j hj hle
        by_cases hji : j ≤ i
        · exact hprev j hj hji
        · have he : j = i + 1 := by omega
          subst j
          exact hlast
      · intro h
        exact ⟨fun j hj hji => h j hj (by omega), h (i + 1) (by omega) le_rfl⟩

open Cslib.AffineDisperser.Li in
theorem frontierPrimitiveOrder_reflect (lower : List Bool) (cap : ℕ)
    (he : 0 < lower.length) (hc : 2 ^ lower.length ≤ cap) :
    frontierPrimitiveOrder lower cap = true ↔ hasPrimitiveOrder lower = true := by
  have ht : 2 ≤ 2 ^ lower.length := Nat.one_lt_two_pow (by omega)
  have hne : lower.isEmpty = false := by cases lower <;> simp_all
  simp only [frontierPrimitiveOrder, Nat.min_eq_right hc, hne, Bool.not_false,
    ht, decide_true, Bool.true_and, Bool.and_eq_true, frontierOrderOne_iff]
  obtain ⟨hr, hg⟩ := frontierOrderIter_spec lower (2 ^ lower.length - 2)
  rw [hg, hr, hasPrimitiveOrder_remainders]
  have hp : 2 ^ lower.length - 2 + 1 = 2 ^ lower.length - 1 := by omega
  rw [hp, and_comm]
  constructor <;> rintro ⟨hterm, hprior⟩ <;>
    exact ⟨hterm, fun j hj hbound => hprior j hj (by omega)⟩

end PCP.HarshaSudan.BinaryPolynomial
