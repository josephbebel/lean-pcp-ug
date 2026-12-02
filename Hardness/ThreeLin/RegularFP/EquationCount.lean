import Hardness.ThreeLin.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace Hardness.ThreeLin.RegFP

open UniqueGames.DKKMS Hardness.ThreeLin.RawThreeLin
open Cslib Turing.MultiTapeTM

theorem count_encNats (l : List ℕ) : (encNats l).count false = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [show encNats (a :: l) = RawThreeLin.encNat a ++ encNats l from rfl,
        List.count_append, ih]
      simp [RawThreeLin.encNat, List.count_replicate]
      omega

theorem length_toNats (J : RawThreeLin) : (toNats J).length = 4 * J.length := by
  induction J with
  | nil => rfl
  | cons e J ih =>
      rw [toNats, List.flatMap_cons, List.length_append, ← toNats, ih]
      simp [eqNats]
      ring

/-- Count complete four-token groups in the raw 3-Lin wire format. -/
def equationCount (w : List Bool) : ℕ := w.count false / 4

theorem equationCount_encode (J : RawThreeLin) : equationCount (encode J) = J.length := by
  rw [equationCount, encode, count_encNats, length_toNats]
  omega

theorem equationCount_computableInPolyTime :
    ComputableInPolyTime equationCount encBits encUnary :=
  (ComputableInPolyTime.unary_div_const 4).comp
    (ComputableInPolyTime.bitsCountWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const false))

end Hardness.ThreeLin.RegFP
