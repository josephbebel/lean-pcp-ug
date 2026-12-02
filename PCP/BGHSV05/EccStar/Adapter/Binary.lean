import PCP.BGHSV05.Machine.Transducer.NatCanonical

/-!
# Binary successor on little-endian numerals

The machine `adapterGateTM` emits the gate encodings of the `eccStar` adapter layer
(`eccStarAdapterLayer`, the layer of gates that interleaves tag bits with the encoder output and
pads the codeword by repetition). It keeps the payload length and the current copy position on
work tapes as `Computability.encodeNat` numerals. That format is little-endian, so the successor
is a carry that runs left to right from the first cell. This file defines that list operation,
`adapterBinarySucc`, and proves `adapterBinarySucc_encodeNat`: it maps `encodeNat n` to
`encodeNat (n + 1)`.
-/

namespace PCP.BGHSV05
section

open Computability

/-- Increment a canonical little-endian binary numeral. -/
def adapterBinarySucc : List Bool → List Bool
  | [] => [true]
  | false :: bits => true :: bits
  | true :: bits => false :: adapterBinarySucc bits

theorem adapter_encodeNat_of_posNum (p : PosNum) :
    encodeNat (p : ℕ) = encodePosNum p := by
  simp only [encodeNat, PosNum.of_to_nat, encodeNum]

@[simp] theorem adapter_encodeNat_zero : encodeNat 0 = [] := by
  simp only [encodeNat, Nat.cast_zero]
  rfl

/-- The head of `encodeNat` is the least significant bit. -/
theorem adapter_encodePosNum_eq_cons (p : PosNum) :
    encodePosNum p = decide ((p : ℕ) % 2 = 1) :: encodeNat ((p : ℕ) / 2) := by
  cases p with
  | one =>
      have hc : ((PosNum.one : PosNum) : ℕ) = 1 := by simp
      rw [hc]
      simp [encodePosNum, adapter_encodeNat_zero]
  | bit0 p =>
      have hc : ((PosNum.bit0 p : PosNum) : ℕ) = (p : ℕ) + (p : ℕ) :=
        PosNum.cast_bit0 p
      have hmod : ((p : ℕ) + (p : ℕ)) % 2 = 0 := by omega
      have hdiv : ((p : ℕ) + (p : ℕ)) / 2 = (p : ℕ) := by omega
      rw [hc, hmod, hdiv, adapter_encodeNat_of_posNum]
      rfl
  | bit1 p =>
      have hc : ((PosNum.bit1 p : PosNum) : ℕ) = ((p : ℕ) + (p : ℕ)) + 1 :=
        PosNum.cast_bit1 p
      have hmod : (((p : ℕ) + (p : ℕ)) + 1) % 2 = 1 := by omega
      have hdiv : (((p : ℕ) + (p : ℕ)) + 1) / 2 = (p : ℕ) := by omega
      rw [hc, hmod, hdiv, adapter_encodeNat_of_posNum]
      rfl

theorem adapter_encodeNat_eq_cons {n : ℕ} (h : 0 < n) :
    encodeNat n = decide (n % 2 = 1) :: encodeNat (n / 2) := by
  have hcast : (((n : ℕ) : Num) : ℕ) = n := Num.to_of_nat n
  cases hq : ((n : ℕ) : Num) with
  | zero =>
      rw [hq, Num.cast_zero'] at hcast
      omega
  | pos p =>
      rw [hq] at hcast
      simp only [Num.cast_pos] at hcast
      have he : encodeNat n = encodePosNum p := by
        simp only [encodeNat, hq, encodeNum]
      rw [he, adapter_encodePosNum_eq_cons p, hcast]

/-- `adapterBinarySucc` is the successor on `encodeNat` numerals:
`adapterBinarySucc (encodeNat n) = encodeNat (n + 1)` for every `n`. -/
theorem adapterBinarySucc_encodeNat (n : ℕ) :
    adapterBinarySucc (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [adapter_encodeNat_zero]
        rfl
      · rw [adapter_encodeNat_eq_cons hn]
        have hmodlt : n % 2 < 2 := Nat.mod_lt n (by omega)
        by_cases hodd : n % 2 = 1
        · rw [hodd]
          change false :: adapterBinarySucc (encodeNat (n / 2)) = encodeNat (n + 1)
          rw [ih (n / 2) (by omega)]
          have hsucc : 0 < n + 1 := by omega
          rw [adapter_encodeNat_eq_cons hsucc]
          have hmodsucc : (n + 1) % 2 = 0 := by omega
          have hdivsucc : (n + 1) / 2 = n / 2 + 1 := by omega
          rw [hmodsucc, hdivsucc]
          rfl
        · have heven : n % 2 = 0 := by omega
          rw [heven]
          change true :: encodeNat (n / 2) = encodeNat (n + 1)
          have hsucc : 0 < n + 1 := by omega
          rw [adapter_encodeNat_eq_cons hsucc]
          have hmodsucc : (n + 1) % 2 = 1 := by omega
          have hdivsucc : (n + 1) / 2 = n / 2 := by omega
          rw [hmodsucc, hdivsucc]
          rfl

end
end PCP.BGHSV05
