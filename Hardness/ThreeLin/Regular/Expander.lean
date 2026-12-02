import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic

namespace Hardness.ThreeLin.Regular

/-- The rotation and edge cut bound used when replacing variable occurrences by clouds. -/
structure ExpanderFamily where
  degree : ℕ
  degree_pos : 0 < degree
  rot (n : ℕ) : Fin n × Fin degree → Fin n × Fin degree
  rot_involutive (n : ℕ) : Function.Involutive (rot n)
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  lam_lt_one : lam < 1
  expansion (n : ℕ) (T : Finset (Fin n)) (hT : 2 * T.card ≤ n) :
    (1 - lam) * degree * T.card / 2 ≤
      ((Finset.univ.filter fun p : Fin n × Fin degree =>
        p.1 ∈ T ∧ (rot n p).1 ∈ Tᶜ).card : ℝ)

end Hardness.ThreeLin.Regular
