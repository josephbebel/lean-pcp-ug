import UniqueGames.DKKMS.Statements
import UniqueGames.KMS.Encoding.RelationWire
import UniqueGames.KMS.Raw.Machine

/-!
# UniqueGames.KMS: raw relation-table wire size

The raw evaluator's finite output theorem now consumes the generic fixed-width wire boundary.
This leaf keeps the dependent source/runtime theorem separate from the representation proof.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open UniqueGames.DKKMS

theorem rawRelationTableWire_length_le
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : Fin (m * (n + 1)) → Bool)
    {I : UniqueGames.DKKMS.BundledThreeLin}
    {table : Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)}
    (hresult : encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect
        n m ell k hell bits = some ⟨I, table⟩) :
    table.toList.length * localCharacteristicBLCOrderedPairBitWidth I ell k ≤
      rawDirectRelationTableMachineWorkAt ell k m *
        localCharacteristicBLCOrderedPairBitWidth I ell k := by
  calc
    table.toList.length * localCharacteristicBLCOrderedPairBitWidth I ell k =
        table.card * localCharacteristicBLCOrderedPairBitWidth I ell k :=
      (fixedWidthRelationTableWire_length table).symm
    _ ≤ rawDirectRelationTableMachineWorkAt ell k m *
        localCharacteristicBLCOrderedPairBitWidth I ell k :=
      Nat.mul_le_mul_right _
        (encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect_card_le_work
          hell bits hresult)

end ComputationalEncoding
end UniqueGames.KMS
