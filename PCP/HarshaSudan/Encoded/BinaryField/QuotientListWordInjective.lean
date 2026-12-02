import PCP.HarshaSudan.Encoded.BinaryField.QuotientCoeffEquiv

/-!
# Injectivity of coefficient words given as lists

The list form of `quotientWord_injective`: two coefficient words of length `E` that decode to the
same element of `AdjoinRoot p`, for `p` monic of degree `E`, are equal.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open Polynomial

/-- For `p` monic of degree `E`, two words of length `E` that decode to the same element of
`AdjoinRoot p` are equal. -/
theorem quotientListWord_injective (p : Polynomial (ZMod 2)) (E : ℕ)
    (hp : p.Monic) (hdegree : p.natDegree = E)
    (a b : List Bool) (ha : a.length = E) (hb : b.length = E)
    (h : AdjoinRoot.mk p (decode a) = AdjoinRoot.mk p (decode b)) : a = b := by
  let aa : Fin E → Bool := fun i => a.getD i.val false
  let bb : Fin E → Bool := fun i => b.getD i.val false
  have hrestore (w : List Bool) (hw : w.length = E) :
      List.ofFn (fun i : Fin E => w.getD i.val false) = w := by
    apply List.ext_getElem
    · simp [hw]
    · intro i hi hj
      simp [List.getD, List.getElem_ofFn, hj]
  have haa : List.ofFn aa = a := hrestore a ha
  have hbb : List.ofFn bb = b := hrestore b hb
  have hab : aa = bb := by
    apply quotientWord_injective p E hp hdegree
    change AdjoinRoot.mk p (decode (List.ofFn aa)) = AdjoinRoot.mk p (decode (List.ofFn bb))
    rw [haa, hbb]
    exact h
  rw [← haa, ← hbb, hab]
end BinaryPolynomial
end
end PCP.HarshaSudan
