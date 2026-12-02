import PCP.BGHSV04.Basic
import Batteries.Data.Fin.OfBits

/-!
# Binary coordinates of a proof symbol

Section 8.3 starts from an `a`-bit proof symbol and queries its individual Boolean coordinates
before adding the Spielman codeword. The PCPP query verifier `QueryPCPVerifier` stores such a
symbol as an element of `Fin (2 ^ a)`. This file defines its little-endian bits `symbolBits` and
proves that `symbolBits` and `Fin.ofBits` are inverse bijections between `Fin (2 ^ a)` and
`Fin a → Bool`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The little-endian Boolean coordinates of a symbol in `Fin (2^a)`. -/
def symbolBits {a : ℕ} (z : Fin (2 ^ a)) : Fin a → Bool :=
  fun i => z.1.testBit i.1

theorem ofBits_symbolBits {a : ℕ} (z : Fin (2 ^ a)) :
    Fin.ofBits (symbolBits z) = z := by
  apply Fin.ext
  change Nat.ofBits (fun i : Fin a => z.1.testBit i.1) = z.1
  rw [Nat.ofBits_testBit]
  exact Nat.mod_eq_of_lt z.isLt

theorem symbolBits_ofBits {a : ℕ} (bits : Fin a → Bool) :
    symbolBits (Fin.ofBits bits) = bits := by
  funext i
  simp [symbolBits]

theorem symbolBits_injective {a : ℕ} :
    Function.Injective (@symbolBits a) := by
  intro z w h
  calc
    z = Fin.ofBits (symbolBits z) := (ofBits_symbolBits z).symm
    _ = Fin.ofBits (symbolBits w) := congrArg Fin.ofBits h
    _ = w := ofBits_symbolBits w

theorem exists_symbolBit_ne_of_ne {a : ℕ} {z w : Fin (2 ^ a)} (hzw : z ≠ w) :
    ∃ i : Fin a, symbolBits z i ≠ symbolBits w i := by
  by_contra h
  push Not at h
  apply hzw
  apply symbolBits_injective
  funext i
  exact h i

end

end
end PCP.BGHSV04
