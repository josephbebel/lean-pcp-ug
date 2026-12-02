import Slice.YoungBasis.Basic
import Slice.YoungBasis.Involution.Basic
import Boolean.Polynomial.Permute
open Finset

namespace Slice
open Boolean

open BigOperators

/-!
# Permutation-sign cancellation

If a permutation `σ` of the coordinates negates `χ_{A,B}` and fixes `χ_{A',B'}`, then the
restrictions of the two polynomials to the slice are orthogonal
(`sliceInner_restrictSlice_chiAB_eq_zero_of_perm_sign`): the product changes sign under the
action of `σ` on the slice, which preserves the uniform measure. The file also records how
`restrictSlice` interacts with this action (`restrictSlice_permOnSlice_eq_permute_inv`).
-/

section PermuteSign

variable {n r : ℕ} [DecidableEq (Fin n)]

lemma permute_neg {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n) :
    MultilinearPoly.permute σ (-p) = - MultilinearPoly.permute σ p := by
  classical
  ext S
  simp [MultilinearPoly.coeff_permute]

/-- The restriction of `p` evaluated at `permOnSlice σ S` equals the restriction of `p` permuted by
`σ⁻¹` evaluated at `S`. -/
lemma restrictSlice_permOnSlice_eq_permute_inv
    (p : MultilinearPoly n) (σ : Equiv.Perm (Fin n)) (S : Slice n r) :
    restrictSlice (n := n) (r := r) p (permOnSlice (n := n) (r := r) σ S) =
      restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ p) S := by
  -- `restrictSlice_permute` is stated with `permOnSlice σ⁻¹`, so use `σ⁻¹`.
  have h :=
    congrArg (fun f => f S)
      (restrictSlice_permute (n := n) (r := r) (σ := σ⁻¹) (p := p))
  simpa [permAct] using h.symm

omit [DecidableEq (Fin n)] in
lemma permute_inv_eq_of_perm_eq_neg
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n)
    (hσ : MultilinearPoly.permute σ p = - p) :
    MultilinearPoly.permute σ⁻¹ p = - p := by
  classical
  have h :=
    congrArg (MultilinearPoly.permute σ⁻¹) hσ
  have hleft :
      MultilinearPoly.permute σ⁻¹ (MultilinearPoly.permute σ p) = p := by
    simpa using (MultilinearPoly.permute_inv (σ := σ) (p := p))
  have hright :
      MultilinearPoly.permute σ⁻¹ (-p) = - MultilinearPoly.permute σ⁻¹ p := by
    simpa using (permute_neg (σ := σ⁻¹) (p := p))
  have h' : p = - MultilinearPoly.permute σ⁻¹ p := by
    simpa [hleft, hright] using h
  have h'' : -p = MultilinearPoly.permute σ⁻¹ p := by
    simpa using congrArg Neg.neg h'
  simpa [eq_comm] using h''

omit [DecidableEq (Fin n)] in
lemma permute_inv_eq_of_perm_eq_self
    (σ : Equiv.Perm (Fin n)) (p : MultilinearPoly n)
    (hσ : MultilinearPoly.permute σ p = p) :
    MultilinearPoly.permute σ⁻¹ p = p := by
  classical
  have h :=
    congrArg (MultilinearPoly.permute σ⁻¹) hσ
  have hleft :
      MultilinearPoly.permute σ⁻¹ (MultilinearPoly.permute σ p) = p := by
    simpa using (MultilinearPoly.permute_inv (σ := σ) (p := p))
  simpa [hleft] using h.symm

/-- If `σ` negates `χ_{A,B}` and fixes `χ_{A',B'}`, their restrictions to the slice are
orthogonal. -/
lemma sliceInner_restrictSlice_chiAB_eq_zero_of_perm_sign
    {A B A' B' : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n))
    (hσ : MultilinearPoly.permute σ (YoungBasis.chiAB (n := n) A B) =
      - YoungBasis.chiAB (n := n) A B)
    (hσ' : MultilinearPoly.permute σ (YoungBasis.chiAB (n := n) A' B') =
      YoungBasis.chiAB (n := n) A' B') :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B')) = 0 := by
  classical
  -- Use the exchangeable-weight involution lemma with weight 1.
  let w : Slice n r → ℝ := fun _ => (1 : ℝ)
  have hw : ExchangeableWeight (n := n) (r := r) w := by
    intro σ' S
    simp [w]
  -- Build the antisymmetry under `permOnSlice σ`.
  let f : Slice n r → ℝ := fun S =>
    restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S *
      restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B') S
  have hperm :
      MultilinearPoly.permute σ⁻¹ (YoungBasis.chiAB (n := n) A B) =
        - YoungBasis.chiAB (n := n) A B :=
    permute_inv_eq_of_perm_eq_neg (n := n) (σ := σ) (p := YoungBasis.chiAB (n := n) A B) hσ
  have hperm' :
      MultilinearPoly.permute σ⁻¹ (YoungBasis.chiAB (n := n) A' B') =
        YoungBasis.chiAB (n := n) A' B' :=
    permute_inv_eq_of_perm_eq_self (n := n) (σ := σ) (p := YoungBasis.chiAB (n := n) A' B') hσ'
  have hanti : ∀ S, f (permOnSlice (n := n) (r := r) σ S) = - f S := by
    intro S
    have hA :
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B)
            (permOnSlice (n := n) (r := r) σ S) =
          restrictSlice (n := n) (r := r)
            (MultilinearPoly.permute σ⁻¹ (YoungBasis.chiAB (n := n) A B)) S := by
      exact restrictSlice_permOnSlice_eq_permute_inv (n := n) (r := r)
        (p := YoungBasis.chiAB (n := n) A B) (σ := σ) (S := S)
    have hA' :
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B')
            (permOnSlice (n := n) (r := r) σ S) =
          restrictSlice (n := n) (r := r)
            (MultilinearPoly.permute σ⁻¹ (YoungBasis.chiAB (n := n) A' B')) S := by
      exact restrictSlice_permOnSlice_eq_permute_inv (n := n) (r := r)
        (p := YoungBasis.chiAB (n := n) A' B') (σ := σ) (S := S)
    -- Substitute permuted polynomials and use the sign/identity.
    simp [f, hA, hA', hperm, hperm', mul_comm]
  have hsum :
      (∑ S, w S * f S) = 0 :=
    sum_weighted_eq_zero_of_perm_antisymm (n := n) (r := r)
      (w := w) (f := f) hw σ hanti
  simpa [YoungBasis.sliceInner, w, f, mul_comm, mul_left_comm, mul_assoc] using hsum

end PermuteSign

end Slice
