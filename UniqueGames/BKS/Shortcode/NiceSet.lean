import UniqueGames.BKS.Shortcode.Graph

/-!
# Nice sets in the degree-2 shortcode graph

Barak–Kothari–Steurer (BKS) call a matrix set `r`-nice when it is cut out by right constraints
`M qᵢ = tᵢ` and left constraints `rⱼᵀ M = sⱼ`, with at most `r` constraints in total. This file
defines these sets (`NiceSet`, with `NiceSet.complexity` the number of constraints) and the
density `decoderDensity` of an affine decoder inside one.
-/

noncomputable section

namespace UniqueGames.BKS


open scoped Matrix
open Boolean

variable (ell n : ℕ)

/-- A right affine matrix constraint `M q = t`. -/
abbrev RightConstraint := (Fin n → F2) × (Fin ell → F2)

/-- A left affine matrix constraint `rᵀ M = s`. -/
abbrev LeftConstraint := (Fin ell → F2) × (Fin n → F2)

/-- A nice set, presented by its lists of right constraints `M q = t` and left constraints
`rᵀ M = s`; the set itself is `NiceSet.Carrier`. -/
structure NiceSet where
  right : List (RightConstraint ell n)
  left : List (LeftConstraint ell n)

namespace NiceSet

variable {ell n : ℕ}

/-- Membership in the matrix set cut out by all stored affine constraints. -/
def Holds (T : NiceSet ell n) (M : Mat ell n) : Prop :=
  (∀ c ∈ T.right, (M *ᵥ (c.1)) = c.2) ∧
    (∀ c ∈ T.left, Matrix.vecMul c.1 M = c.2)

instance (T : NiceSet ell n) (M : Mat ell n) : Decidable (T.Holds M) :=
  Classical.propDecidable _

/-- The number of left and right constraints defining a nice set. -/
def complexity (T : NiceSet ell n) : ℕ :=
  T.right.length + T.left.length

/-- The matrices satisfying every constraint of `T`, the set on which BKS condition their
decoding probability. -/
abbrev Carrier (T : NiceSet ell n) := {M : Mat ell n // T.Holds M}

end NiceSet

open Boolean
open Classical in
/-- The fraction of matrices `M` in the nice set `T` on which `F` agrees with the affine
row-evaluation strategy `M ↦ M z + u` (`0` if `T` is empty). -/
def decoderDensity {ell n : ℕ} (T : NiceSet ell n) (F : Labeling ell n)
    (z : Fin n → F2) (u : Fin ell → F2) : ℝ :=
  Probability.avg fun M : T.Carrier => if F M.1 = affine z u M.1 then (1 : ℝ) else 0

end UniqueGames.BKS
