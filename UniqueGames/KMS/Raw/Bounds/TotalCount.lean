import UniqueGames.KMS.Raw.Bounds.RuntimeCount
import UniqueGames.KMS.Raw.Bounds.Output

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

def rawCandidatePairSlotMachineWorkSuccCoefficient (ell k : ℕ) : ℕ :=
  rawCandidatePairSlotMachineWorkAt ell k 0 +
    rawCandidatePairSlotMachineWorkAt ell k 1 +
    rawCandidatePairSlotMachineWorkPolyBoundAt ell k

def rawEncodedKMSRuntimeTotalPolynomialCoefficient (ell k : ℕ) : ℕ :=
  64 + (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) +
    rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k

theorem rawEncodedKMSRuntimeTransitionCount_le_total_polynomial
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) :
    rawEncodedKMSRuntimeTransitionCount (k := k) hell input ≤
      rawEncodedKMSRuntimeTotalPolynomialCoefficient ell k *
        (input.length + 1) ^ (4 * k + 6) := by
  cases hdecode : rawSourceThinDecodeInput input with
  | none =>
      simp [rawEncodedKMSRuntimeTransitionCount, hdecode]
  | some value =>
      obtain ⟨n, m, source⟩ := value
      by_cases hlength : source.length = m * (n + 1)
      · let bits := rawSourceBitsOfList n m source
        let N := input.length + 1
        have hN : 1 ≤ N := by dsimp [N]; omega
        have hmInput : m ≤ input.length := by
          rw [rawSourceThinDecodeInput_success_length hdecode]
          omega
        have hnInput : n ≤ input.length := by
          rw [rawSourceThinDecodeInput_success_length hdecode]
          omega
        have hmN : m ≤ N := by dsimp [N]; omega
        have hnN : n ≤ N := by dsimp [N]; omega
        have hword : (rawSourceThinInputWord bits).length = input.length := by
          rw [rawSourceThinDecodeInput_success_length hdecode]
          simp [bits, rawSourceThinInputWord, universalUnaryNat, universalEncodeWord,
            List.length_append, hlength]
          omega
        have hrows0 := rawSourceRowsTapeWord_length_le bits
        have hrows : (rawSourceRowsTapeWord bits).length + 1 ≤ 5 * N ^ 2 := by
          have hmn : m * (n + 2) ≤ 3 * N ^ 2 := by
            have hm' : m ≤ N := hmN
            have hn' : n + 2 ≤ 3 * N := by omega
            have hprod : m * (n + 2) ≤ 3 * N ^ 2 := by
              calc
                m * (n + 2) ≤ N * (3 * N) := Nat.mul_le_mul hm' hn'
                _ = 3 * N ^ 2 := by ring
            omega
          have hNp : 1 ≤ N ^ 2 := by exact one_le_pow₀ hN
          omega
        have hpairs : (rawSourceThinIndexPairs m).length + 1 ≤ 2 * N ^ 2 := by
          rw [rawSourceThinIndexPairs_length]
          have hmpow : m ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hmN 2
          have hmpow' : m * m ≤ N ^ 2 := by simpa [pow_two] using hmpow
          have hNp : 1 ≤ N ^ 2 := by exact one_le_pow₀ hN
          omega
        have hnfin : (Raw.finList n).length + 1 ≤ 2 * N ^ 2 := by
          simp only [rawFinList_length]
          have hNp : 1 ≤ N ^ 2 := by exact one_le_pow₀ hN
          have hn1 : n + 1 ≤ N + 1 := Nat.add_le_add_right hnN 1
          have hNle : N ≤ N ^ 2 := by
            calc
              N = N * 1 := by simp
              _ ≤ N * N := Nat.mul_le_mul_left N (by omega)
              _ = N ^ 2 := by ring
          omega
        have hinput : (rawSourceThinInputWord bits).length + 1 ≤ 2 * N ^ 2 := by
          rw [hword]
          have hNp : 1 ≤ N ^ 2 := by exact one_le_pow₀ hN
          have hNle : N ≤ N ^ 2 := by
            calc
              N = N * 1 := by simp
              _ ≤ N * N := Nat.mul_le_mul_left N (by omega)
              _ = N ^ 2 := by ring
          change N ≤ 2 * N ^ 2
          omega
        let T := Raw.sourceTableDecode bits
        let slots := rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k) T
        have hslotPoly : rawCandidatePairSlotMachineWorkAt ell k m ≤
            rawCandidatePairSlotMachineWorkSuccCoefficient ell k *
              (m + 1) ^ (2 * k + 3) := by
          let C := rawCandidatePairSlotMachineWorkSuccCoefficient ell k
          by_cases hm0 : m = 0
          · subst m
            simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one]
            dsimp [C, rawCandidatePairSlotMachineWorkSuccCoefficient]
            omega
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
            by_cases hm2 : 2 ≤ m
            · have hwork := rawCandidatePairSlotMachineWorkAt_le_polyBound
                (ell := ell) (k := k) hm2
              have hcoeff : rawCandidatePairSlotMachineWorkPolyBoundAt ell k ≤ C := by
                dsimp [C, rawCandidatePairSlotMachineWorkSuccCoefficient]
                omega
              have hpow : m ^ (2 * k + 3) ≤ (m + 1) ^ (2 * k + 3) := by
                exact Nat.pow_le_pow_left (Nat.le_succ m) _
              calc
                rawCandidatePairSlotMachineWorkAt ell k m ≤
                    rawCandidatePairSlotMachineWorkPolyBoundAt ell k *
                      m ^ (2 * k + 3) := hwork
                _ ≤ C * m ^ (2 * k + 3) :=
                  Nat.mul_le_mul_right _ hcoeff
                _ ≤ C * (m + 1) ^ (2 * k + 3) :=
                  Nat.mul_le_mul_left _ hpow
            · have hm1eq : m = 1 := by omega
              subst m
              have hcoeff : rawCandidatePairSlotMachineWorkAt ell k 1 ≤ C := by
                dsimp [C, rawCandidatePairSlotMachineWorkSuccCoefficient]
                omega
              have hpow : 1 ≤ (1 + 1) ^ (2 * k + 3) := by
                exact one_le_pow₀ (by omega)
              calc
                rawCandidatePairSlotMachineWorkAt ell k 1 ≤ C := hcoeff
                _ = C * 1 := by simp
                _ ≤ C * (1 + 1) ^ (2 * k + 3) :=
                  Nat.mul_le_mul_left _ hpow
        have hslots : slots.length + 1 ≤
            (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) *
              N ^ (2 * k + 3) := by
          have hscan := rawCandidatePairScanWork_le_at (ell := ell) (k := k) T
          have hslot := rawCandidatePairScanWork_le_slotMachineWork
            (ell := ell) (k := k) T
          have hslotAt := rawCandidatePairSlotMachineWork_le_at
            (ell := ell) (k := k) T
          dsimp [slots]
          rw [rawCandidatePairScanSlots_length_eq_work]
          have hmain : rawCandidatePairScanWork (ell := ell) (k := k) T ≤
              rawCandidatePairSlotMachineWorkSuccCoefficient ell k *
                (m + 1) ^ (2 * k + 3) :=
            hslot.trans (hslotAt.trans hslotPoly)
          have hpow : (m + 1) ^ (2 * k + 3) ≤ N ^ (2 * k + 3) := by
            exact Nat.pow_le_pow_left (by omega) _
          calc
            rawCandidatePairScanWork (ell := ell) (k := k) T + 1 ≤
                rawCandidatePairSlotMachineWorkSuccCoefficient ell k *
                  (m + 1) ^ (2 * k + 3) + 1 := Nat.add_le_add_right hmain 1
            _ ≤ (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) *
                N ^ (2 * k + 3) := by
              have hpowN : 1 ≤ N ^ (2 * k + 3) := one_le_pow₀ hN
              have hslotN : rawCandidatePairSlotMachineWorkSuccCoefficient ell k *
                  (m + 1) ^ (2 * k + 3) ≤
                    rawCandidatePairSlotMachineWorkSuccCoefficient ell k *
                      N ^ (2 * k + 3) := Nat.mul_le_mul_left _ hpow
              calc
                rawCandidatePairSlotMachineWorkSuccCoefficient ell k *
                    (m + 1) ^ (2 * k + 3) + 1 ≤
                    rawCandidatePairSlotMachineWorkSuccCoefficient ell k *
                      N ^ (2 * k + 3) + 1 := Nat.add_le_add_right hslotN 1
                _ ≤ rawCandidatePairSlotMachineWorkSuccCoefficient ell k *
                      N ^ (2 * k + 3) + N ^ (2 * k + 3) :=
                  Nat.add_le_add_left hpowN _
                _ = (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) *
                      N ^ (2 * k + 3) := by ring
        let table := rawCanonicalSourceRelationTableOutputTable
          (ell := ell) (k := k) bits
        let width := localCharacteristicBLCOrderedPairBitWidthAt ell k m
        have htableWidth : table.toList.length * width ≤
            rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k * N ^ (4 * k + 6) := by
          by_cases hcard : rawSourceRowsCardMachineValid? bits = true
          · by_cases hthin : rawSourceThinPhysical? bits = true
            · by_cases hdegree : rawSourceDegreePhysical? bits = true
              · have hcanonical := rawEncodedKMSOutput_sourceValid_length_le_work_width
                  (k := k) hell bits hcard hthin hdegree
                have hworkPoly := rawDirectRelationTableMachineWorkAt_le_succ_poly
                  (ell := ell) (k := k) (m := m)
                let r : ℕ := 2 ^ (3 * k)
                let s : ℕ := 2 ^ ell
                let B : ℕ := 2 * (1 + r + s)
                have hbase : m + r + s ≤ (1 + r + s) * (m + 1) := by
                  have hr : r ≤ r * (m + 1) := by
                    simpa using Nat.mul_le_mul_left r (by omega : 1 ≤ m + 1)
                  have hs : s ≤ s * (m + 1) := by
                    simpa using Nat.mul_le_mul_left s (by omega : 1 ≤ m + 1)
                  calc
                    m + r + s ≤ m + 1 + r * (m + 1) + s * (m + 1) := by omega
                    _ = (1 + r + s) * (m + 1) := by ring
                have hwidth : 2 * ((m + r) + s) ≤ B * (m + 1) := by
                  calc
                    2 * ((m + r) + s) = 2 * (m + r + s) := by ring
                    _ ≤ 2 * ((1 + r + s) * (m + 1)) := Nat.mul_le_mul_left 2 hbase
                    _ = B * (m + 1) := by dsimp [B]; ring
                have hcanonical' :
                    (rawEncodedKMSOutput (ell := ell) (k := k)
                      (rawSourceThinInputWord bits)).length ≤
                      rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
                        N ^ (4 * k + 6) := by
                  let C := rawDirectRelationTableMachineWorkSuccCoefficient ell k
                  have hpowInput : (m + 1) ^ (4 * k + 6) ≤
                      N ^ (4 * k + 6) := by
                    exact Nat.pow_le_pow_left (by omega) _
                  calc
                    (rawEncodedKMSOutput (ell := ell) (k := k)
                        (rawSourceThinInputWord bits)).length ≤
                        rawDirectRelationTableMachineWorkAt ell k m *
                          localCharacteristicBLCOrderedPairBitWidthAt ell k m :=
                      hcanonical
                    _ ≤ (C * (m + 1) ^ (4 * k + 5)) *
                          localCharacteristicBLCOrderedPairBitWidthAt ell k m := by
                      exact Nat.mul_le_mul_right _ hworkPoly
                    _ ≤ (C * (m + 1) ^ (4 * k + 5)) * (B * (m + 1)) := by
                      exact Nat.mul_le_mul_left _
                        (by simpa [localCharacteristicBLCOrderedPairBitWidthAt, r, s, B]
                          using hwidth)
                    _ = C * B * (m + 1) ^ (4 * k + 6) := by
                      rw [pow_succ]
                      ring
                    _ ≤ C * B * N ^ (4 * k + 6) := by
                      exact Nat.mul_le_mul_left _ hpowInput
                    _ = rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
                          N ^ (4 * k + 6) := by
                      simp [rawEncodedKMSRawOutputTotalPolynomialCoefficient, C, B, r, s]
                have heq := rawEncodedKMSOutput_rawSourceThinInputWord_length_eq_table_card_mul_width
                  (k := k) hell bits
                have htableCard : table.toList.length * width =
                    table.card * localCharacteristicBLCOrderedPairBitWidthAt ell k m := by
                  simp [table, width]
                calc
                  table.toList.length * width =
                      table.card * localCharacteristicBLCOrderedPairBitWidthAt ell k m :=
                    htableCard
                  _ = (rawEncodedKMSOutput (ell := ell) (k := k)
                      (rawSourceThinInputWord bits)).length := heq.symm
                  _ ≤ rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
                      N ^ (4 * k + 6) := hcanonical'
              · have htableEmpty := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
                  (n := n) (m := m) (ell := ell) (k := k) hell bits
                  (Or.inr (Or.inr hdegree))
                rw [show table = ∅ by exact htableEmpty]
                simp
            · have htableEmpty := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
                (n := n) (m := m) (ell := ell) (k := k) hell bits
                (Or.inr (Or.inl hthin))
              rw [show table = ∅ by exact htableEmpty]
              simp
          · have htableEmpty := rawCanonicalSourceRelationTableOutputTable_empty_of_source_invalid
              (n := n) (m := m) (ell := ell) (k := k) hell bits (Or.inl hcard)
            rw [show table = ∅ by exact htableEmpty]
            simp
        have hcount := rawEncodedKMSRuntimeTransitionCount_le_expanded
          (k := k) hell input hdecode hlength
        dsimp [rawEncodedKMSRuntimeExpandedPhaseCount, bits, T, slots, table, width] at hcount
        dsimp [bits, T, slots, table, width] at hrows hpairs hnfin hinput hslots
        have hpow2 : N ^ 2 ≤ N ^ (4 * k + 6) := by
          exact Nat.pow_le_pow_right hN (by omega)
        have hpowSlot : N ^ (2 * k + 3) ≤ N ^ (4 * k + 6) := by
          exact Nat.pow_le_pow_right hN (by omega)
        have htable' : table.toList.length * width ≤
            rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
              N ^ (4 * k + 6) := by exact htableWidth
        dsimp [bits, T, slots, table, width] at htable'
        have hphase : rawEncodedKMSRuntimeTransitionCount (k := k) hell input ≤
            11 * N ^ 2 +
              (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) *
                N ^ (2 * k + 3) +
              rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
                N ^ (4 * k + 6) + 6 := by
          omega
        have hNpow : 1 ≤ N ^ (4 * k + 6) := by
          exact one_le_pow₀ hN
        have hsmall : 11 * N ^ 2 ≤ 11 * N ^ (4 * k + 6) :=
          Nat.mul_le_mul_left 11 hpow2
        have hslotCommon :
            (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) *
                N ^ (2 * k + 3) ≤
              (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) *
                N ^ (4 * k + 6) :=
          Nat.mul_le_mul_left _ hpowSlot
        have hconst : 6 ≤ 6 * N ^ (4 * k + 6) :=
          Nat.mul_le_mul_left 6 hNpow
        have hmain : rawEncodedKMSRuntimeTransitionCount (k := k) hell input ≤
            rawEncodedKMSRuntimeTotalPolynomialCoefficient ell k *
              N ^ (4 * k + 6) := by
          calc
            rawEncodedKMSRuntimeTransitionCount (k := k) hell input ≤
                11 * N ^ 2 +
                  (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) *
                    N ^ (2 * k + 3) +
                  rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
                    N ^ (4 * k + 6) + 6 := hphase
            _ ≤ 11 * N ^ (4 * k + 6) +
                  (rawCandidatePairSlotMachineWorkSuccCoefficient ell k + 1) *
                    N ^ (4 * k + 6) +
                  rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
                    N ^ (4 * k + 6) +
                  6 * N ^ (4 * k + 6) := by
              exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsmall hslotCommon)
                (le_refl _)) hconst
            _ ≤ rawEncodedKMSRuntimeTotalPolynomialCoefficient ell k *
                  N ^ (4 * k + 6) := by
              dsimp [rawEncodedKMSRuntimeTotalPolynomialCoefficient]
              ring_nf
              omega
        exact hmain
      · simp [rawEncodedKMSRuntimeTransitionCount, hdecode, hlength]

end
end ComputationalEncoding
end UniqueGames.KMS
