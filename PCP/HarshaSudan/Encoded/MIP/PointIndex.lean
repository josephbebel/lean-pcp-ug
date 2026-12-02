import PCP.HarshaSudan.BitIndex

/-!
# Numbering the points of `𝔽^m` over a binary field

Given a bijection `fieldBits : (Fin E → Bool) ≃ 𝔽` between coefficient words and field elements,
`coefficientPointEquiv` numbers the points of `𝔽^m` by the base-`2^E` numeral whose digits are the
coefficient ranks of the coordinates, and `selectedPointEquiv` recasts the index to
`Fin (card 𝔽 ^ m)`.
-/

namespace PCP.HarshaSudan
section

/-- The bijection `𝔽^m ≃ Fin ((2^E)^m)` sending a point to the base-`2^E` numeral whose `i`-th digit
is the coefficient rank of coordinate `i`. -/
def coefficientPointEquiv {F : Type*} {E m : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F) :
    (Fin m → F) ≃ Fin ((2 ^ E) ^ m) where
  toFun y := finFunctionFinEquiv
    (fun i => boolFunIndex E (fieldBits.symm (y i)))
  invFun j i := fieldBits ((boolFunIndex E).symm
    ((finFunctionFinEquiv.symm j) i))
  left_inv y := by
    funext i
    simp
  right_inv j := by
    change finFunctionFinEquiv
      (fun i => boolFunIndex E
        (fieldBits.symm (fieldBits ((boolFunIndex E).symm
          ((finFunctionFinEquiv.symm j) i))))) = j
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- `coefficientPointEquiv` with index type `Fin (card 𝔽 ^ m)`, the form used for points of
`𝔽^m` in a GapPCS instance; `hcard : card 𝔽 = 2^E` identifies the two index types. -/
def selectedPointEquiv {F : Type*} [Fintype F] {E m : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F)
    (hcard : Fintype.card F = 2 ^ E) :
    (Fin m → F) ≃ Fin (Fintype.card F ^ m) :=
  (coefficientPointEquiv fieldBits).trans
    (finCongr (congrArg (· ^ m) hcard.symm))

theorem coefficientPointEquiv_symm_coordinate {F : Type*} {E m : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F)
    (j : Fin ((2 ^ E) ^ m)) (i : Fin m) :
    (coefficientPointEquiv fieldBits).symm j i =
      fieldBits ((boolFunIndex E).symm
        ((finFunctionFinEquiv.symm j) i)) := rfl

/-- Coordinate `i` of the point with index `j` has coefficient rank `⌊j / (2^E)^i⌋ mod 2^E`. -/
theorem selectedPointEquiv_digit {F : Type*} [Fintype F] {E m : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F)
    (hcard : Fintype.card F = 2 ^ E)
    (j : Fin (Fintype.card F ^ m)) (i : Fin m) :
    ((boolFunIndex E) (fieldBits.symm
      ((selectedPointEquiv fieldBits hcard).symm j i))).val =
      j.val / (2 ^ E) ^ i.val % (2 ^ E) := by
  simp only [selectedPointEquiv, Equiv.symm_trans_apply,
    coefficientPointEquiv_symm_coordinate, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  rfl


end
end PCP.HarshaSudan
