import UniqueGames.EldanMoshkovitz.Restriction
import Gaussian.Sphere.Haar

/-!
# Hypotheses of the Eldan–Moshkovitz concentration theorem

The two hypotheses used by the concentration theorem of Eldan–Moshkovitz, *Reduction From
Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), Theorem 1.8: `IsZeroHomogeneous`
describes the functions to which the theorem applies, and `IsUniformFrameLaw` describes the law
of a uniformly random orthonormal frame. They are stated in this small module so that both the
concentration statement and the construction of the frame law can import them.
-/

namespace UniqueGames.EldanMoshkovitz

open Matrix MeasureTheory

noncomputable section

variable {m n : ℕ}

/-! ## `0`-homogeneity -/

/-- `f` is `0`-homogeneous: constant along rays through the origin. -/
def IsZeroHomogeneous (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = f x

/-- Introduction rule for `IsZeroHomogeneous`: `f (c • x) = f x` for all `c > 0` and all `x`. The
half-space encodings of Definition 3.1, the case to which the paper applies Theorem 1.8, satisfy
this (`halfspaceEnc_smul`). -/
lemma isZeroHomogeneous_of_smul_eq {f : (Fin n → ℝ) → ℝ}
    (h : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = f x) : IsZeroHomogeneous f := h

/-! ## The law of a uniformly random `m`-frame -/

/-- `ν` is the law of a uniformly random orthonormal `m`-frame in `ℝⁿ`, so that its row space is a
uniformly random `m`-dimensional subspace. The definition lists three properties of the measure:
it is a probability measure, almost every `A` is a co-isometry (`A * Aᵀ = 1`), and `ν` is invariant
under right multiplication by orthogonal matrices. -/
structure IsUniformFrameLaw (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  coisometry : ∀ᵐ A ∂ν, IsCoIsometry A
  rightInvariant : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Q.transpose = 1 →
    ν.map (fun A => A * Q) = ν

end

end UniqueGames.EldanMoshkovitz
