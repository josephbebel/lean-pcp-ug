import PCP.HarshaSudan.GapPCS.PolynomialEvolution
import PCP.HarshaSudan.BitIndex

/-! # The canonical order on the interpolation grid

`canonicalPrimeGridEnum` lists the grid `ι(H)` in the numeric order of the coefficient words of
the elements of `H`; `canonicalPrimeGridEnum_val` computes its entries. -/

namespace PCP.HarshaSudan
section


/-- The enumeration of the grid `ι(H) ⊆ F` in the numeric order of coefficient words: slot `l`
holds `ι (fieldBits w)`, where `w` is the `E`-bit word with index `l` under `boolFunIndex E`.  The
same order is used for the exponents in the zero-amplification rules and for the query points. -/
noncomputable def canonicalPrimeGridEnum {H F : Type*} [Field H] [Fintype H]
    [Field F] [Fintype F] [DecidableEq F] (ι : H →+* F) (E : ℕ)
    (fieldBits : (Fin E → Bool) ≃ H) (hcard : Fintype.card H = 2 ^ E) :
    Fin (gridOf ι).card ≃ gridOf ι :=
  (finCongr (card_gridOf ι)).trans
    ((finCongr hcard).trans
      (((boolFunIndex E).symm).trans
        (fieldBits.trans (gridEquiv ι))))

/-- The grid element at numeric slot `l` is exactly the embedded field element
whose coefficient word has that slot's binary rank. -/
theorem canonicalPrimeGridEnum_val {H F : Type*} [Field H] [Fintype H]
    [Field F] [Fintype F] [DecidableEq F] (ι : H →+* F) (E : ℕ)
    (fieldBits : (Fin E → Bool) ≃ H) (hcard : Fintype.card H = 2 ^ E)
    (l : Fin (gridOf ι).card) :
    ((canonicalPrimeGridEnum ι E fieldBits hcard l : gridOf ι) : F) =
      ι (fieldBits ((boolFunIndex E).symm
        ((finCongr hcard) ((finCongr (card_gridOf ι)) l)))) := by
  rfl

end
end PCP.HarshaSudan
