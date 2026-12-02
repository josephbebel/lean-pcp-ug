import PCP.HarshaSudan.AP.GaloisGraph
import PCP.HarshaSudan.Encoded.Graph.FrontierVector
import PCP.HarshaSudan.BinaryField.Polynomial
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import PCP.HarshaSudan.Encoded.BinaryField.RootPower

/-!
# Boolean-word evaluation of the Galois graph embedding

The isomorphism of Claim 19 of Harsha–Sudan, *Small PCPs with low query complexity*, uses
triangular Horner weights rather than ordinary coefficient decoding. The tail-first loop
`galoisWordState`, which carries the weighted sum and the next weight, computes exactly that map
(`galoisWordState_reflect`, `galoisPhiWord_reflect`). `PCP.HarshaSudan.Encoded.Graph.GaloisProgram`
implements it as a bounded `FP` fold and computes the homogeneous coordinates used in
Proposition 23.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial

theorem galoisEncode_cons {F : Type*} [CommRing F]
    (alpha : F) (c : ℕ → F) (b : Bool) (bs : List Bool) :
    galoisEncode alpha c (fun i : Fin (b :: bs).length => (b :: bs).get i) =
      (if b then 1 else 0) * galoisHornerWeight alpha c bs.length +
        galoisEncode alpha c (fun i : Fin bs.length => bs.get i) := by
  simp only [List.length_cons, galoisEncode]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel,
    List.get_eq_getElem, List.getElem_cons_zero, Fin.val_succ,
    List.getElem_cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show bs.length - (i.val + 1) = bs.length - 1 - i.val from by omega]

theorem galoisWordState_reflect (lower xs : List Bool)
    (hxs : xs.length ≤ lower.length) :
    AdjoinRoot.mk (modulus lower) (decode (galoisWordState lower xs).1) =
      galoisEncode (AdjoinRoot.root (modulus lower))
        (fun j => AdjoinRoot.of (modulus lower)
          (galoisCoeff (modulus lower) lower.length j))
        (fun i : Fin xs.length => xs.get i) ∧
    AdjoinRoot.mk (modulus lower) (decode (galoisWordState lower xs).2) =
      galoisHornerWeight (AdjoinRoot.root (modulus lower))
        (fun j => AdjoinRoot.of (modulus lower)
          (galoisCoeff (modulus lower) lower.length j)) xs.length := by
  induction xs with
  | nil => simp [galoisWordState, decode, bit, galoisEncode, galoisHornerWeight]
  | cons b bs ih =>
    have hbs : bs.length ≤ lower.length := by simp only [List.length_cons] at hxs; omega
    obtain ⟨hs, hw⟩ := ih hbs
    have hidx : lower.length - 1 - bs.length = lower.length - (bs.length + 1) := by omega
    have hlt : lower.length - (bs.length + 1) < lower.length := by
      simp only [List.length_cons] at hxs
      omega
    have hc : galoisCoeff (modulus lower) lower.length (bs.length + 1) =
        bit (lower.getD (lower.length - 1 - bs.length) false) := by
      rw [galoisCoeff, modulus, coeff_add, coeff_X_pow, decode_coeff, hidx]
      simp [Nat.ne_of_lt hlt]
    constructor
    · rw [galoisEncode_cons]
      simp only [galoisWordState, decode_add, map_add]
      rw [hs]
      cases b <;> simp [decode, hw, add_comm]
    · simp only [galoisWordState, decode_add, map_add, decode, bit,
        map_mul, AdjoinRoot.mk_X, map_zero, List.length_cons,
        galoisHornerWeight]
      rw [hw, hc]
      simp
      cases lower.getD (lower.length - 1 - bs.length) false <;> simp [bit]

/-- The word of `φ(x)`: the first component of `galoisWordState lower x`. -/
def galoisPhiWord (lower : List Bool) (x : Fin lower.length → Bool) : List Bool :=
  (galoisWordState lower (List.ofFn x)).1

theorem galoisPhiWord_reflect (lower : List Bool) (x : Fin lower.length → Bool) :
    AdjoinRoot.mk (modulus lower) (decode (galoisPhiWord lower x)) =
      galoisPhi (modulus lower) lower.length x := by
  rw [galoisPhiWord, (galoisWordState_reflect lower (List.ofFn x) (by simp)).1]
  simp [galoisPhi, galoisEncode]
  apply Fintype.sum_equiv (finCongr (List.length_ofFn (f := x)))
  intro i
  rfl

end BinaryPolynomial
end
end PCP.HarshaSudan
