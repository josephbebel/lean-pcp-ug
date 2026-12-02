import Gaussian.BakryLedoux.Derivatives.EFourthDeriv
open Finset
namespace Gaussian

open BigOperators Real

variable {n : ℕ}

local notation "E" => GaussianSpaceEuc n

/-!
# Nested `eGrad` as higher coordinate derivatives

Definitional (`rfl`) identities turning nested `eGrad` expressions into the corresponding
`eHess`, `eThirdDeriv` and `eFourthDeriv` entries.
-/

lemma eGrad_eGrad_eq_eHess (f : E → ℝ) (x : E) (i j : Fin n) :
    eGrad (fun z => eGrad f z i) x j = eHess f x i j := by
  rfl

lemma eGrad_eGrad_eGrad_eq_eThirdDeriv (f : E → ℝ) (x : E) (i j k : Fin n) :
    eGrad (fun z => eGrad (fun w => eGrad f w i) z j) x k = eThirdDeriv f x i j k := by
  rfl

lemma eGrad_fourth_eq_eFourthDeriv (f : E → ℝ) (x : E) (i j k l : Fin n) :
    eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) x l =
      eFourthDeriv f x i j k l := by
  rfl

end Gaussian
