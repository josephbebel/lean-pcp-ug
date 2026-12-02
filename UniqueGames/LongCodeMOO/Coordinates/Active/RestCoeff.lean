import UniqueGames.LongCodeMOO.Coordinates.Concrete.Local

/-!
# The rest coefficient of a character at the active coordinate

The complex coefficient `longCodePaperCoordinateRestCoeffC` of a character `β` at step `k` of the
replacement proof: every factor of the term of `β` in the hybrid polynomial except the factor of
the active coordinate `k`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The rest coefficient of the character `β` at step `k`: `(1 - γ)^{|β|} ĥ(β)` times the
Gaussian factors of the coordinates `j < k` and the discrete characters of the coordinates
`j > k`. The term of `β` in the hybrid polynomial is this times the factor of coordinate `k`. -/
def longCodePaperCoordinateRestCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (k : Fin R) (h : LongCodeRealFunc q R)
    (β : LongCodePoint q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) h β) *
    (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
      (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
    (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
      (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

end

end
end UniqueGames
