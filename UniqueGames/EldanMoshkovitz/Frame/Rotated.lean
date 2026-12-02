import UniqueGames.EldanMoshkovitz.HyperplaneNormal

/-!
# The Hermite tensor in a rotated orthonormal frame: equation (19)

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), §6.3,
chooses an orthonormal basis `e'_1, …, e'_{n-1}` of `θ̃^⊥` (with `e'_1 = √(1−θ₁²) e₁ − θ₁ e₂` and
`e'_i = e_{i+1}` for `i ≥ 2`) and asserts (19):

> There exists a function `J_I` and `α(I) ∈ [k]` such that
> `H^{(k)}(x)[e'_{i₁},…,e'_{i_k}] = H_{α(I)}(⟨x, e'_1⟩) · J_I(Proj_L x)`,
> where `L = span(e'_2, …, e'_{n-1})`.

This file proves it in the following form: evaluating the Hermite tensor on the columns of an
orthogonal matrix `Q` is the same as evaluating its entry at the rotated point `Qᵀ x`
(`hermiteTensorForm_rotatedBasis`), and the entry at a point is a product over coordinates of
univariate Hermite polynomials, so it splits off any single coordinate
(`hermiteTensorEntry_split`). Both `α(I)` and `J_I` are explicit:

* `α(I) = multIdx I l`, the multiplicity of the distinguished index `l` in the tuple `I`, with
  `α(I) ≤ k` (`multIdx_le`), as required by `sum_sq_defect_le_of_decomposition` in
  `UniqueGames.EldanMoshkovitz.PointwiseCombination`;
* `J_I(y) = ∏_{i ≠ l} He_{multIdx I i}(y_i)`, which depends only on the coordinates of `y` other
  than `l`, that is, only on `Proj_L y` (`hermiteTensorEntry_erase_congr`).

The proofs use the `O(n)`-equivariance of the Hermite tensor (`hermiteTensorForm_mulVec`, in
`UniqueGames.EldanMoshkovitz.HermiteTensor.Recursion`) and the fact that `hermiteTensorEntry` is
defined as `hermiteMulti (multIdx I)`, a product over coordinates. The paper asserts (19) without
proof; here `α(I)` and `J_I` are constructed.
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

open scoped BigOperators
open BigOperators Finset Matrix

noncomputable section

variable {k n : ℕ}

/-! ## Equivariance: evaluating on a rotated basis -/

/-- **The Hermite tensor evaluated on the columns of an orthogonal matrix.**
`H^{(k)}(x)[Q e_{i₁},…,Q e_{i_k}] = H^{(k)}(Qᵀ x)_{I}`.

This is the change of frame that §6.3 performs: reading the tensor in the orthonormal basis
`(Q e_i)` is the same as reading it in the standard basis at the rotated point. -/
theorem hermiteTensorForm_rotatedBasis {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (x : Fin n → ℝ) (I : Fin k → Fin n) :
    hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      = hermiteTensorEntry (Q.transpose *ᵥ x) I := by
  have hx : Q *ᵥ (Q.transpose *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  calc hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      = hermiteTensorForm (Q *ᵥ (Q.transpose *ᵥ x))
          (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)) := by rw [hx]
    _ = hermiteTensorForm (Q.transpose *ᵥ x) (fun j => Pi.single (I j) (1 : ℝ)) :=
        hermiteTensorForm_mulVec hQ _ k _
    _ = hermiteTensorEntry (Q.transpose *ᵥ x) I :=
        (hermiteTensorEntry_eq_hermiteTensorForm_single _ I).symm

/-! ## The multiplicity `α(I)` -/

/-- `α(I) = multIdx I l ≤ k`: the multiplicity of any coordinate in a `k`-tuple is at most `k`.
This is the paper's "`α(I) ∈ [k]`", the hypothesis `hα` of
`UniqueGames.EldanMoshkovitz.sum_sq_defect_le_of_decomposition`. -/
lemma multIdx_le (I : Fin k → Fin n) (l : Fin n) : multIdx I l ≤ k := by
  classical
  have hsum : ∑ i, multIdx (n := n) I i = k := multiDegree_multIdx I
  calc multIdx (n := n) I l ≤ ∑ i, multIdx (n := n) I i :=
        Finset.single_le_sum (f := fun i => multIdx (n := n) I i)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ l)
    _ = k := hsum

/-! ## The factorisation (19) -/

/-- **The paper's (19).**  The Hermite tensor entry splits as the univariate Hermite polynomial
`He_{α(I)}` in the `l`-th coordinate times a factor that does not involve the `l`-th coordinate:

`H^{(k)}(y)_I = He_{multIdx I l}(y_l) · ∏_{i ≠ l} He_{multIdx I i}(y_i)`. -/
theorem hermiteTensorEntry_split (y : Fin n → ℝ) (I : Fin k → Fin n) (l : Fin n) :
    hermiteTensorEntry y I
      = Polynomial.aeval (y l) (Polynomial.hermite (multIdx (n := n) I l))
        * ∏ i ∈ Finset.univ.erase l,
            Polynomial.aeval (y i) (Polynomial.hermite (multIdx (n := n) I i)) := by
  classical
  show hermiteMulti (n := n) (multIdx I) y = _
  rw [hermiteMulti]
  exact (Finset.mul_prod_erase Finset.univ
    (fun i => Polynomial.aeval (y i) (Polynomial.hermite (multIdx (n := n) I i)))
    (Finset.mem_univ l)).symm

/-- **The paper's `J_I` depends only on `Proj_L`.** The second factor of `hermiteTensorEntry_split`
is unchanged when the `l`-th coordinate is altered, so it is a function of `Proj_{e_l^⊥} y`
alone. -/
theorem hermiteTensorEntry_erase_congr (I : Fin k → Fin n) (l : Fin n) {y y' : Fin n → ℝ}
    (h : ∀ i, i ≠ l → y i = y' i) :
    ∏ i ∈ Finset.univ.erase l,
        Polynomial.aeval (y i) (Polynomial.hermite (multIdx (n := n) I i))
      = ∏ i ∈ Finset.univ.erase l,
          Polynomial.aeval (y' i) (Polynomial.hermite (multIdx (n := n) I i)) := by
  classical
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [h i (Finset.ne_of_mem_erase hi)]

/-- The combined statement, in the shape §6.3 uses it: after the change of frame `Q`, the tensor
entry on the rotated basis is `He_{α(I)}(⟨x, Q e_l⟩)` times a factor depending only on the other
rotated coordinates.  Here `(Qᵀ x) i = ⟨Q e_i, x⟩`. -/
theorem hermiteTensorForm_rotatedBasis_split {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (x : Fin n → ℝ) (I : Fin k → Fin n) (l : Fin n) :
    hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      = Polynomial.aeval ((Q.transpose *ᵥ x) l)
            (Polynomial.hermite (multIdx (n := n) I l))
        * ∏ i ∈ Finset.univ.erase l,
            Polynomial.aeval ((Q.transpose *ᵥ x) i)
              (Polynomial.hermite (multIdx (n := n) I i)) := by
  rw [hermiteTensorForm_rotatedBasis hQ x I, hermiteTensorEntry_split]

end

end UniqueGames.EldanMoshkovitz
