import UniqueGames.KMS.Encoding.ReductionMap
import UniqueGames.KMS.Transitive.EncodingLength

/-!
# KMS: output size of the encoded reduction in the input length

The bound on the target encoding is stated in the source equation count `m`.  This file
transfers it to the self-delimiting source wire: the unary equation-count field makes `m` no
larger than the input length, so the target encoding is bounded by the same polynomial at that
input length.  It then gives bounds of the form `C * (input.length + 2) ^ (2 * k)` that hold on
every Boolean input, for both `kmsEncodedReductionMap` and `explicitKmsEncodedReductionMap`.
These are the output-size bounds used by the `Complexity.FP` membership proof
`explicitKmsEncodedReductionMap_mem_FP`; this file constructs no machine.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open DKKMS.ThreeLin
open ExecutableSourceEncoding
open ExecutableSourceEncoding.Raw
open PCP.BGHSV05
open Reduction

noncomputable section

theorem kmsGameSizeBound_mono
    (m₀ ell k n n' : ℕ) (h : n ≤ n') :
    kmsGameSizeBound m₀ ell k n ≤ kmsGameSizeBound m₀ ell k n' := by
  dsimp [kmsGameSizeBound]
  gcongr

theorem kmsTargetEncodingLengthBound_mono
    (m₀ ell k n n' : ℕ) (h : n ≤ n') :
    kmsTargetEncodingLengthBound m₀ ell k n ≤
      kmsTargetEncodingLengthBound m₀ ell k n' := by
  dsimp [kmsTargetEncodingLengthBound]
  have hS : kmsGameSizeBound m₀ ell k n ≤ kmsGameSizeBound m₀ ell k n' :=
    kmsGameSizeBound_mono m₀ ell k n n' h
  gcongr

/-- The declared equation count is bounded by the self-delimiting source-wire length. -/
theorem bundledThreeLinInputWire_sourceCard_le_length (I : BundledThreeLin) :
    I.m ≤ (bundledThreeLinInputWire I).length := by
  simp [bundledThreeLinInputWire, rawSourceThinInputWord,
    PCP.BGHSV05.universalUnaryNat, PCP.BGHSV05.universalEncodeWord, List.length_append]
  omega

/-- Exact length of the unary/unary/encoded row-major source wire. -/
theorem bundledThreeLinInputWire_length (I : BundledThreeLin) :
    (bundledThreeLinInputWire I).length =
      (I.n + 1) + (I.m + 1) + (2 * (I.m * (I.n + 1)) + 1) := by
  simp [bundledThreeLinInputWire, rawSourceThinInputWord,
    PCP.BGHSV05.universalUnaryNat, PCP.BGHSV05.universalEncodeWord, List.length_append]
  omega

/-- On an encoded source, the output of `kmsEncodedReductionMap` has length at most
`kmsTargetEncodingLengthBound` evaluated at the source-wire length. -/
theorem kmsEncodedReductionMap_on_source_length_le
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    (kmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k) hell
      (bundledThreeLinInputWire I)).length ≤
      kmsTargetEncodingLengthBound m₀ ell k
        (bundledThreeLinInputWire I).length := by
  rw [kmsEncodedReductionMap_on_source]
  have hbase := kmsMapOfCopyCountEncoding_length_le
    (m₀ := m₀) (ell := ell) (k := k) hell I
  have hmono := kmsTargetEncodingLengthBound_mono
    m₀ ell k I.m (bundledThreeLinInputWire I).length
    (bundledThreeLinInputWire_sourceCard_le_length I)
  exact hbase.trans hmono

/-! ## A polynomial bound for fixed parameters -/

/-- The natural-number coefficient that absorbs the copy count, the Grassmann cardinality and the
constraint-width terms of `kmsTargetEncodingLengthBound`, for fixed `(m₀, ell, k)`.  For `2 ≤ n`
the bound is at most `kmsTargetEncodingPolynomialCoefficient m₀ ell k * n ^ (2 * k)`
(`kmsTargetEncodingLengthBound_le_polynomial`). -/
def kmsTargetEncodingPolynomialCoefficient (m₀ ell k : ℕ) : ℕ :=
  let A := max k m₀
  let B := Grassmann.grCard (2 * k) ell
  let C := constraintWireBound (2 ^ ell) (2 ^ (ell - 1))
  let D := 2 + 2 ^ k * A ^ k * B
  2 * D + (2 * 2 ^ ell + 2 * 2 ^ (ell - 1)) + 6 + D ^ 2 * (2 * C + 2)

/-- For `2 ≤ n`, the target-size bound `kmsTargetEncodingLengthBound m₀ ell k n` is at most a fixed
coefficient times `n ^ (2 * k)`.  The exponent is `2 * k` because the encoding lists the complete
table of ordered vertex pairs. -/
theorem kmsTargetEncodingLengthBound_le_polynomial
    (m₀ ell k n : ℕ) (hn : 2 ≤ n) :
    kmsTargetEncodingLengthBound m₀ ell k n ≤
      kmsTargetEncodingPolynomialCoefficient m₀ ell k * n ^ (2 * k) := by
  let A : ℕ := max k m₀
  let B : ℕ := Grassmann.grCard (2 * k) ell
  let C : ℕ := constraintWireBound (2 ^ ell) (2 ^ (ell - 1))
  let D : ℕ := 2 + 2 ^ k * A ^ k * B
  let E : ℕ := 2 * 2 ^ ell + 2 * 2 ^ (ell - 1)
  let F : ℕ := 2 * C + 2
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hpow : (n + 1) ^ k ≤ (2 * n) ^ k := by
    exact Nat.pow_le_pow_left hn1 k
  have hprod :
      (A * (n + 1)) ^ k * B ≤ 2 ^ k * A ^ k * B * n ^ k := by
    calc
      (A * (n + 1)) ^ k * B = A ^ k * (n + 1) ^ k * B := by
        rw [Nat.mul_pow]
      _ ≤ A ^ k * (2 * n) ^ k * B :=
        Nat.mul_le_mul_right B (Nat.mul_le_mul_left (A ^ k) hpow)
      _ = 2 ^ k * A ^ k * B * n ^ k := by
        rw [Nat.mul_pow]
        ring
  have hG :
      kmsGameSizeBound m₀ ell k n ≤ D * n ^ k := by
    dsimp [kmsGameSizeBound, A, B, D]
    calc
      1 + (A * (n + 1)) ^ k * B ≤ 1 + 2 ^ k * A ^ k * B * n ^ k :=
        Nat.add_le_add_left hprod 1
      _ ≤ 2 * n ^ k + 2 ^ k * A ^ k * B * n ^ k := by
        have hnk : 1 ≤ n ^ k := one_le_pow_of_one_le' (by omega) k
        omega
      _ = (2 + 2 ^ k * A ^ k * B) * n ^ k := by
        ring
  have hGsq :
      (kmsGameSizeBound m₀ ell k n) ^ 2 ≤ D ^ 2 * n ^ (2 * k) := by
    have hsq := Nat.mul_le_mul hG hG
    simpa [Nat.pow_two, pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsq
  have hnk_le : n ^ k ≤ n ^ (2 * k) := by
    have hbase : 1 ≤ n := by omega
    exact Nat.pow_le_pow_right hbase (by omega)
  have hpow2k : 1 ≤ n ^ (2 * k) := one_le_pow_of_one_le' (by omega) _
  have hlin :
      2 * kmsGameSizeBound m₀ ell k n ≤ 2 * D * n ^ (2 * k) := by
    calc
      2 * kmsGameSizeBound m₀ ell k n ≤ 2 * (D * n ^ k) :=
        Nat.mul_le_mul_left 2 hG
      _ ≤ 2 * (D * n ^ (2 * k)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D hnk_le)
      _ = 2 * D * n ^ (2 * k) := by
        ring
  have hconst : E + 6 ≤ (E + 6) * n ^ (2 * k) := by
    exact Nat.le_mul_of_pos_right _ hpow2k
  have hsqterm :
      kmsGameSizeBound m₀ ell k n ^ 2 * F ≤ D ^ 2 * F * n ^ (2 * k) := by
    have h := Nat.mul_le_mul_right F hGsq
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hmain :
      2 * kmsGameSizeBound m₀ ell k n + E +
          kmsGameSizeBound m₀ ell k n ^ 2 * F + 6 ≤
        2 * D * n ^ (2 * k) + (E + 6) * n ^ (2 * k) +
          D ^ 2 * F * n ^ (2 * k) := by
    calc
      2 * kmsGameSizeBound m₀ ell k n + E +
            kmsGameSizeBound m₀ ell k n ^ 2 * F + 6 =
          (2 * kmsGameSizeBound m₀ ell k n) + (E + 6) +
            kmsGameSizeBound m₀ ell k n ^ 2 * F := by
        omega
      _ ≤ (2 * D * n ^ (2 * k)) + ((E + 6) * n ^ (2 * k)) +
            D ^ 2 * F * n ^ (2 * k) :=
        Nat.add_le_add (Nat.add_le_add hlin hconst) hsqterm
  rw [show kmsTargetEncodingLengthBound m₀ ell k n =
      2 * kmsGameSizeBound m₀ ell k n + E +
        kmsGameSizeBound m₀ ell k n ^ 2 * F + 6 by
    dsimp [kmsTargetEncodingLengthBound, E, F, C]
    ring]
  calc
    2 * kmsGameSizeBound m₀ ell k n + E +
          kmsGameSizeBound m₀ ell k n ^ 2 * F + 6 ≤
        2 * D * n ^ (2 * k) + (E + 6) * n ^ (2 * k) +
          D ^ 2 * F * n ^ (2 * k) := hmain
    _ = kmsTargetEncodingPolynomialCoefficient m₀ ell k * n ^ (2 * k) := by
      dsimp [kmsTargetEncodingPolynomialCoefficient, D, E, F, C, A, B]
      ring

/-- On an encoded source, the output of `kmsEncodedReductionMap` has length at most a fixed
coefficient times the `2 * k`-th power of the source-wire length. -/
theorem kmsEncodedReductionMap_on_source_length_le_polynomial
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    (kmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k) hell
      (bundledThreeLinInputWire I)).length ≤
      kmsTargetEncodingPolynomialCoefficient m₀ ell k *
        (bundledThreeLinInputWire I).length ^ (2 * k) := by
  have hlen : 2 ≤ (bundledThreeLinInputWire I).length := by
    rw [bundledThreeLinInputWire_length]
    omega
  exact (kmsEncodedReductionMap_on_source_length_le hell I).trans
    (kmsTargetEncodingLengthBound_le_polynomial m₀ ell k _ hlen)

/-! ## Bounds on every input

The bound above holds on encoded sources.  Membership in `Complexity.FP` needs a bound on every
Boolean input, including inputs that the parser rejects, where the map outputs a fixed trivial
game.  Its length is added to the coefficient.
-/

/-- The coefficient of the bound on every input: the source coefficient plus the length of the
fallback output on malformed inputs. -/
def kmsEncodedReductionMapTotalPolynomialCoefficient (m₀ ell k : ℕ) : ℕ :=
  kmsTargetEncodingPolynomialCoefficient m₀ ell k +
    (TransitiveGame.encode trivialBundledGame).length

/-- A successful source decode returns an instance with the declared dimensions. -/
theorem decodeBundledThreeLin?_dims
    {n m : ℕ} {bits : SourceBitString n m} {I : BundledThreeLin}
    (h : decodeBundledThreeLin? bits = some I) : I.n = n ∧ I.m = m := by
  unfold decodeBundledThreeLin? at h
  split at h
  · try dsimp at h
    split at h
    · try dsimp at h
      split at h
      · have hEq := Option.some.inj h
        cases hEq
        exact ⟨rfl, rfl⟩
      · simp at h
    · simp at h
  · simp at h

/-- On every Boolean input, the output of `kmsEncodedReductionMap` has length at most
`kmsEncodedReductionMapTotalPolynomialCoefficient m₀ ell k * (input.length + 2) ^ (2 * k)`. -/
theorem kmsEncodedReductionMap_total_length_le_polynomial
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) :
    (kmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k) hell input).length ≤
      kmsEncodedReductionMapTotalPolynomialCoefficient m₀ ell k *
        (input.length + 2) ^ (2 * k) := by
  let C := kmsTargetEncodingPolynomialCoefficient m₀ ell k
  let L0 := (TransitiveGame.encode trivialBundledGame).length
  let N := input.length + 2
  have hN2 : 2 ≤ N := by
    dsimp [N]
    omega
  have hN1 : 1 ≤ N := by omega
  have hpow : 1 ≤ N ^ (2 * k) := one_le_pow_of_one_le' hN1 _
  have hfallback : L0 ≤ (C + L0) * N ^ (2 * k) := by
    dsimp [C, L0]
    calc
      L0 ≤ (C + L0) := by omega
      _ ≤ (C + L0) * N ^ (2 * k) := by
        exact Nat.le_mul_of_pos_right _ hpow
  have hIbound :
      ∀ {n m : ℕ} {source : List Bool} {I : BundledThreeLin},
        rawSourceThinDecodeInput input = some (n, m, source) →
        source.length = m * (n + 1) →
        decodeBundledThreeLin? (rawSourceBitsOfList n m source) = some I →
        (kmsMapOfCopyCountEncoding (m₀ := m₀) (ell := ell) (k := k) hell I).length ≤
          C * N ^ (2 * k) := by
    intro n m source I hdecode hlength hI
    have hdim := decodeBundledThreeLin?_dims hI
    have hmInput : m ≤ input.length := by
      rw [rawSourceThinDecodeInput_success_length hdecode]
      omega
    have hmono := kmsTargetEncodingLengthBound_mono m₀ ell k m N (by omega)
    have hpoly := kmsTargetEncodingLengthBound_le_polynomial m₀ ell k N hN2
    have htarget := kmsMapOfCopyCountEncoding_length_le
      (m₀ := m₀) (ell := ell) (k := k) hell I
    rw [hdim.2] at htarget
    have hmid :
        (kmsMapOfCopyCountEncoding (m₀ := m₀) (ell := ell) (k := k) hell I).length ≤
          kmsTargetEncodingLengthBound m₀ ell k N :=
      htarget.trans hmono
    have hbound :
        (kmsMapOfCopyCountEncoding (m₀ := m₀) (ell := ell) (k := k) hell I).length ≤
          kmsTargetEncodingPolynomialCoefficient m₀ ell k * N ^ (2 * k) :=
      hmid.trans hpoly
    simpa [C, N] using hbound
  unfold kmsEncodedReductionMap
  cases hdecode : rawSourceThinDecodeInput input with
  | none =>
      simp only
      change L0 ≤ (C + L0) * N ^ (2 * k)
      exact hfallback
  | some value =>
      obtain ⟨n, m, source⟩ := value
      simp only
      by_cases hlength : source.length = m * (n + 1)
      · simp only [hlength]
        let bits := rawSourceBitsOfList n m source
        cases hI : decodeBundledThreeLin? bits with
        | none =>
            simp only
            change L0 ≤ (C + L0) * N ^ (2 * k)
            exact hfallback
        | some I =>
            simp only
            have htarget := hIbound hdecode hlength hI
            change
              (kmsMapOfCopyCountEncoding (m₀ := m₀) (ell := ell) (k := k) hell I).length ≤
                (C + L0) * N ^ (2 * k)
            exact htarget.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      · simp only [hlength]
        change L0 ≤ (C + L0) * N ^ (2 * k)
        exact hfallback

/-! ## Bounds on every input for the explicit catalogue map

The explicit map has the same fallback on malformed inputs but computes its target through the
proof-free catalogue serializer.  On a decoded input, the decoder bounds the source equation
count by the input length, and `canonicalCatalogueDirectDataEncoding_length_le` gives the bound
without re-encoding the source. -/

/-- The coefficient of the bound on every input for the explicit catalogue map. -/
def explicitKmsEncodedReductionMapTotalPolynomialCoefficient (m₀ ell k : ℕ) : ℕ :=
  kmsTargetEncodingPolynomialCoefficient m₀ ell k +
    (TransitiveGame.encode trivialBundledGame).length

/-- A successfully decoded source has at most as many equations as the input has bits. -/
theorem bundledThreeLinInputDecode_sourceCard_le_length
    {input : List Bool} {I : BundledThreeLin}
    (h : bundledThreeLinInputDecode input = some I) :
    I.m ≤ input.length := by
  unfold bundledThreeLinInputDecode at h
  cases hdecode : rawSourceThinDecodeInput input with
  | none =>
      simp [hdecode] at h
  | some value =>
      obtain ⟨n, m, source⟩ := value
      simp only [hdecode] at h
      by_cases hlength : source.length = m * (n + 1)
      · simp only [hlength] at h
        cases hI : decodeBundledThreeLin? (rawSourceBitsOfList n m source) with
        | none =>
            simp [hI] at h
        | some I' =>
            have hEq : I' = I := by
              apply Option.some.inj
              simpa [hI] using h
            cases hEq
            have hdim := decodeBundledThreeLin?_dims hI
            rw [hdim.2]
            rw [rawSourceThinDecodeInput_success_length hdecode]
            omega
      · simp [hlength] at h

/-- On every Boolean input, the output of `explicitKmsEncodedReductionMap` has length at most
`explicitKmsEncodedReductionMapTotalPolynomialCoefficient m₀ ell k * (input.length + 2) ^ (2 * k)`.
-/
theorem explicitKmsEncodedReductionMap_total_length_le_polynomial
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) :
    (explicitKmsEncodedReductionMap (m₀ := m₀) (ell := ell) (k := k) input).length ≤
      explicitKmsEncodedReductionMapTotalPolynomialCoefficient m₀ ell k *
        (input.length + 2) ^ (2 * k) := by
  let C := kmsTargetEncodingPolynomialCoefficient m₀ ell k
  let L0 := (TransitiveGame.encode trivialBundledGame).length
  let N := input.length + 2
  have hN2 : 2 ≤ N := by
    dsimp [N]
    omega
  have hN1 : 1 ≤ N := by omega
  have hpow : 1 ≤ N ^ (2 * k) := one_le_pow_of_one_le' hN1 _
  have hfallback : L0 ≤ (C + L0) * N ^ (2 * k) := by
    dsimp [C, L0]
    calc
      L0 ≤ (C + L0) := by omega
      _ ≤ (C + L0) * N ^ (2 * k) := by
        exact Nat.le_mul_of_pos_right _ hpow
  have hIbound :
      ∀ {I : BundledThreeLin},
        bundledThreeLinInputDecode input = some I →
        (rawCanonicalDataEncoding (ell := ell) (k := k)
          (disjointCopySourceTable (max k m₀) I)).length ≤
          C * N ^ (2 * k) := by
    intro I hI
    have hmInput : I.m ≤ input.length :=
      bundledThreeLinInputDecode_sourceCard_le_length hI
    have hmono := kmsTargetEncodingLengthBound_mono m₀ ell k I.m N (by omega)
    have hpoly := kmsTargetEncodingLengthBound_le_polynomial m₀ ell k N hN2
    have htarget := canonicalCatalogueDirectDataEncoding_length_le
      (m₀ := m₀) (ell := ell) (k := k) hell I
    have hdata := rawCanonicalDataEncoding_eq_dataEncoding (ell := ell) (k := k)
      (disjointCopySourceTable (max k m₀) I)
      (disjointCopySourceTable_promises (max k m₀) I).1
      (disjointCopySourceTable_promises (max k m₀) I).2.1
      (disjointCopySourceTable_promises (max k m₀) I).2.2
    have hmid :
        (rawCanonicalDataEncoding (ell := ell) (k := k)
          (disjointCopySourceTable (max k m₀) I)).length ≤
          kmsTargetEncodingLengthBound m₀ ell k N :=
      by rw [hdata]; exact htarget.trans hmono
    have hbound :
        (rawCanonicalDataEncoding (ell := ell) (k := k)
          (disjointCopySourceTable (max k m₀) I)).length ≤
          C * N ^ (2 * k) := hmid.trans hpoly
    simpa [C, N] using hbound
  unfold explicitKmsEncodedReductionMap
  cases hdecode : bundledThreeLinInputDecode input with
  | none =>
      change L0 ≤ (C + L0) * N ^ (2 * k)
      exact hfallback
  | some I =>
      have htarget := hIbound hdecode
      change
        (rawCanonicalDataEncoding (ell := ell) (k := k)
          (disjointCopySourceTable (max k m₀) I)).length ≤
          (C + L0) * N ^ (2 * k)
      exact htarget.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end
end ComputationalEncoding
end UniqueGames.KMS
